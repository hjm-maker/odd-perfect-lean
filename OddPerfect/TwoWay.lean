import OddPerfect.Divisors
import OddPerfect.Radical

/-! Section 8. The exceptional square rows have a base dividing S_q / 2.
We count their q-adic contributions exactly, without double counting. -/
namespace OPN

def halfPower (r : Row) := r.p^(r.a / 2)
def inside8 (s : Nat) (r : Row) := if r.a=2 ∧ r.p ∣ s then sumRow r else 1
def outside8 (s : Nat) (r : Row) := if r.a=2 ∧ r.p ∣ s then 1 else sumRow r
noncomputable def B8 (q s : Nat) : List Row → Nat
  | [] => 0
  | r::l => (if r.a=2 ∧ r.p ∣ s then vp q (sumRow r) else 0) + B8 q s l

theorem inside8_exact {q : Nat} (hp : Prime q) (s : Nat) (l : List Row) :
    Exact q (B8 q s l) (prod (inside8 s) l) := by
  have z : Exact q 0 1 := by
    rw [Exact,Nat.pow_zero,show 0+1=1 by decide,Nat.pow_one]
    exact ⟨Nat.dvd_refl _,fun d => (Nat.ne_of_gt hp.1) (Nat.eq_one_of_dvd_one d)⟩
  induction l with
  | nil => exact z
  | cons x l ih =>
    rw [B8, prod, inside8]
    apply Exact.mul hp _ ih
    split
    · exact vp_spec hp (geo_pos _ _)
    · exact z

theorem B8_zero {q : Nat} (h : q%3=2) (s : Nat) (l : List Row) (hp : Prime q) :
    B8 q s l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [B8,ih,Nat.add_zero]
    split
    · next e =>
      apply exact_unique (vp_spec hp (geo_pos _ _))
      refine ⟨Nat.one_dvd _,?_⟩
      change ¬q^(0+1) ∣ geo x.p x.a
      rw [show 0+1=1 by decide,Nat.pow_one,e.1,geo_two]
      exact fun d => F_divisor_mod_three q _ d h
    · rfl

private theorem split8 (s : Nat) (l : List Row) :
    S l = prod (inside8 s) l * prod (outside8 s) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change sumRow x*S l = inside8 s x*prod _ l*(outside8 s x*prod _ l)
    rw [ih,inside8,outside8]
    split <;> simp only [Nat.one_mul] <;> ac_rfl

theorem ordinary_square {l : List Row} (ev : ∀ x ∈ l, x.a%2=0) :
    N l = (prod halfPower l)^2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x.p^x.a*N l = (x.p^(x.a/2)*prod halfPower l)^2
    have := ev _ List.mem_cons_self
    rw [Nat.mul_pow,←Nat.pow_mul, show x.a/2*2 = x.a by omega,
      ih (fun r hr => ev r (List.mem_cons_of_mem _ hr))]

private theorem support8 {l : List Row} (g : Good l) (ev : ∀ x ∈ l, x.a%2=0)
    (s : Nat) : prod (supportOf s) l ∣ prod halfPower l ∧
    prod (supportOf s) l ^ 4 ≤ N l * prod (inside8 s) l := by
  induction l with
  | nil => exact ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  | cons x l ih =>
    obtain ⟨hd,hb⟩ := ih g.tail (fun r hr => ev _ (List.mem_cons_of_mem _ hr))
    have a := g.head.2.2.2
    have e := ev _ List.mem_cons_self
    have xp : 0 < x.p := by have := g.head.2.1; omega
    have v : supportOf s x ^ 4 ≤ value x * inside8 s x := by
      unfold supportOf value inside8
      by_cases d : x.p ∣ s
      · rw [if_pos d]
        by_cases a2 : x.a=2
        · rw [if_pos ⟨a2,d⟩,sumRow,a2,show x.p^4=x.p^2*x.p^2 by grind]
          exact Nat.mul_le_mul_left _ (geo_low _ _)
        rw [if_neg (fun m => a2 m.1),Nat.mul_one]
        exact Nat.pow_le_pow_right xp (by omega)
      · rw [if_neg d,if_neg (fun m => d m.2),Nat.mul_one,Nat.one_pow]
        exact Nat.pow_pos xp
    constructor
    · apply Nat.mul_dvd_mul _ hd
      unfold supportOf halfPower
      split
      · simpa using Nat.pow_dvd_pow x.p (show 1 ≤ x.a/2 by omega)
      · exact Nat.one_dvd _
    · change (supportOf s x * prod _ l)^4 ≤ value x*N l*(inside8 s x*prod _ l)
      rw [Nat.mul_pow]
      exact Nat.le_trans (Nat.mul_le_mul v hb) (Nat.le_of_eq (by ac_rfl))

private theorem outside8_dvd {q e b u v : Nat} (hq : Prime q) (ex : Exact q b u)
    (d : q^e ∣ u*v) : q^(e-b) ∣ v := by
  by_cases be : b ≤ e
  · obtain ⟨⟨t,eq⟩,nd⟩ := ex
    have nt : ¬q ∣ t := fun dt => nd (by rw [eq,Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ dt)
    rw [show q^e = q^b*q^(e-b) by rw [←Nat.pow_add,Nat.add_sub_of_le be],eq,Nat.mul_assoc] at d
    exact cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hq nt))
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.lt_trans (by decide) hq.1)) d)
  rw [show e-b=0 by omega,Nat.pow_zero]
  exact Nat.one_dvd _

/-- Theorem 8.1, the general estimate in fourth powers, including the
vanishing assertion. The special refinements for e=5 and e=9 are separate. -/
theorem theorem81_general {q e : Nat} {l : List Row}
    (h : Perfect (⟨q,e⟩::l)) (ho : e%2=1) :
    let s := geo q e/2
    let U := rad s
    let M := prod halfPower l
    let B := B8 q s l
    N l = M^2 ∧ U ∣ M ∧ q^(e-B)*U^4 ≤ 2*M^4 ∧ (q%3=2 → B=0) := by
  let s := geo q e/2
  have hp : Prime q := h.good.head.1
  have qp := Nat.lt_trans (by decide : 0 < 1) hp.1
  have ev := other_even h ho
  have even : 2 ∣ geo q e := (even_row h.good.head).mpr ho
  have gs : geo q e = 2*s := (Nat.mul_div_cancel' even).symm
  have sp : 0 < s := by have := geo_pos q e; omega
  have bal : geo q e*S l = 2*(q^e*N l) := h.balance
  have supply : q^e ∣ S l := by
    apply cancel_left (geo_coprime q e)
    rw [bal]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have sd : s ∣ N l := by
    obtain ⟨d,hd⟩ := supply
    refine ⟨d,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos qp (n:=e))) ?_⟩
    calc
      _ = geo q e*S l := by rw [bal];ac_rfl
      _ = _ := by rw [gs,hd];ac_rfl
  have rad_eq := rad_of_divisor h.good.tail (List.nodup_cons.mp h.distinct).2 sp sd
  obtain ⟨um,a⟩ := support8 h.good.tail ev s
  rw [←rad_eq] at um a
  have em := ordinary_square ev
  refine ⟨em,um,?_,fun r => B8_zero r s l hp⟩
  have p := Nat.lt_of_lt_of_le (N_pos h.good.tail) (prod_low l)
  rw [split8 s l] at supply p
  have d := outside8_dvd hp (inside8_exact hp s l) supply
  have b := Nat.le_of_dvd (pos_factor (by rw [Nat.mul_comm];exact p)) d
  have r : S l ≤ 2*N l := subset_ratio (l:=[⟨q,e⟩]) h
  calc
    q^(e-B8 q s l)*rad s^4 ≤ prod (outside8 s) l * (N l * prod (inside8 s) l) :=
      Nat.mul_le_mul b a
    _ = S l*N l := by rw [split8 s l];ac_rfl
    _ ≤ 2*N l*N l := Nat.mul_le_mul_right _ r
    _ = _ := by rw [em];grind

end OPN
