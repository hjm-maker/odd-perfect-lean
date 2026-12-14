import OddPerfect.Basic
/-! The prime factorization formulation of Section 1.1. A row (p,a)
has value p^a and sum 1 + p + ... + p^a. -/
namespace OPN

def geo (x : Nat) : Nat → Nat
  | 0 => 1
  | c+1 => 1 + x * geo x c

theorem geo_id {x : Nat} (hx : 1 ≤ x) (c : Nat) :
    (x-1)*geo x c + 1 = x * x^c := by
  induction c with
  | zero => simp [geo]; omega
  | succ c ih =>
    rw [geo, Nat.pow_succ]
    calc
      _ = (x-1)+1+x*((x-1)*geo x c) := by grind
      _ = x*((x-1)*geo x c+1) := by rw [Nat.sub_add_cancel hx, Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ = _ := by rw [ih]; ac_rfl

theorem geo_pos (x c : Nat) : 0 < geo x c := by cases c <;> simp [geo] <;> omega
theorem geo_low (x c : Nat) : x^c ≤ geo x c := by
  induction c with
  | zero => simp [geo]
  | succ c ih =>
    rw [geo, Nat.pow_succ,Nat.mul_comm (x^c)]
    have := Nat.mul_le_mul_left x ih
    omega

theorem geo_gt {x c : Nat} (hc : 0 < c) : x^c < geo x c := by
  cases c with
  | zero => omega
  | succ c =>
    rw [geo,Nat.pow_succ,Nat.mul_comm (x^c)]
    have := Nat.mul_le_mul_left x (geo_low x c)
    omega

theorem geo_upper {x : Nat} (hx : 2 ≤ x) (c : Nat) : geo x c < 2*x^c := by
  have t := geo_id (by omega : 1 ≤ x) c
  apply Nat.lt_of_mul_lt_mul_left (a:=x-1)
  have a := Nat.mul_le_mul_right (x^c) (show x ≤ (x-1)*2 by omega)
  rw [← Nat.mul_assoc]
  omega

theorem geo_coprime (x c : Nat) : Nat.gcd (x^c) (geo x c) = 1 := by
  apply Nat.gcd_pow_left_of_gcd_eq_one
  cases c <;> simp [geo]

theorem geo_mod {x m : Nat} (_hm : 1 < m) (hx : x%m = 1) (c : Nat) :
    geo x c % m = (c+1)%m := by
  induction c with
  | zero => simp [geo]
  | succ c ih =>
    rw [geo,Nat.add_mod,Nat.mul_mod,hx,Nat.one_mul,Nat.mod_mod,ih,← Nat.add_mod]
    congr 1
    omega

theorem geo_pair (x c : Nat) : geo x (2*c+1) = (1+x)*geo (x^2) c := by
  induction c with
  | zero => simp [geo]
  | succ c ih =>
    rw [show 2*(c+1)+1 = (2*c+1)+1+1 by omega,geo,geo,ih,geo]
    grind

structure Row where
  p : Nat
  a : Nat
deriving DecidableEq, Repr

def Row.ok (r : Row) := Prime r.p ∧ 3 ≤ r.p ∧ r.p%2=1 ∧ 1 ≤ r.a
def value (r : Row) := r.p ^ r.a
def sumRow (r : Row) := geo r.p r.a

def prod (f : Row → Nat) : List Row → Nat
  | [] => 1
  | r::l => f r * prod f l

abbrev N := prod value
abbrev S := prod sumRow
abbrev P := prod Row.p

def Good (l : List Row) := ∀ r ∈ l, r.ok

/-- The multiplicative divisor-sum definition on a list of distinct prime powers. -/
structure Perfect (l : List Row) : Prop where
  good : Good l
  distinct : (l.map Row.p).Nodup
  balance : S l = 2*N l

theorem Good.tail {r l} (h : Good (r::l)) : Good l :=
  fun x hx => h x (List.mem_cons_of_mem r hx)

theorem Good.head {r l} (h : Good (r::l)) : r.ok := h _ List.mem_cons_self

theorem prod_perm (f) {l t : List Row} (h : l.Perm t) : prod f l = prod f t := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prod, ih]
  | swap => simp only [prod]; ac_rfl
  | trans _ _ i j => exact i.trans j

theorem Perfect.perm {l t : List Row} (h : Perfect l) (e : l.Perm t) : Perfect t :=
  ⟨fun r hr => h.good r (e.mem_iff.mpr hr), (e.map Row.p).nodup_iff.mp h.distinct,
   by unfold S N; rw [← prod_perm sumRow e, ← prod_perm value e]; exact h.balance⟩

theorem prod_low (l : List Row) : N l ≤ S l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons r l ih => exact Nat.mul_le_mul (geo_low _ _) ih

theorem N_pos {l : List Row} (h : Good l) : 0 < N l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons r l ih =>
    have := h.head.2.1
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < r.p)) (ih h.tail)

theorem prod_gt {l : List Row} (h : Good l) (hne : l ≠ []) : N l < S l := by
  cases l with
  | nil => contradiction
  | cons r t =>
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (geo_gt (x:=r.p) h.head.2.2.2) (N_pos h.tail)) (Nat.mul_le_mul_left _ (prod_low t))

theorem prod_append (f : Row → Nat) (a b : List Row) :
    prod f (a ++ b) = prod f a * prod f b := by
  induction a with
  | nil => simp [prod]
  | cons x a ih => simp only [List.cons_append,prod,ih,Nat.mul_assoc]

theorem prod_dvd {l : List Row} {r} (f : Row → Nat) (h : r ∈ l) : f r ∣ prod f l := by
  rw [prod_perm f (List.perm_cons_erase h), prod]
  exact Nat.dvd_mul_right _ _

theorem row_supplier {l : List Row} {p : Nat} (hp : Prime p) (h : p ∣ S l) :
    ∃ r ∈ l, p ∣ sumRow r := by
  induction l with
  | nil => have := Nat.eq_one_of_dvd_one h; have := hp.1; omega
  | cons r l ih =>
    rcases hp.split (a:=sumRow r) (b:=S l) h with t|t
    · exact ⟨r,List.mem_cons_self,t⟩
    obtain ⟨x,hx,hd⟩ := ih t
    exact ⟨x,List.mem_cons_of_mem _ hx,hd⟩

theorem N_odd {l : List Row} (h : Good l) : N l % 2 = 1 := by
  induction l with
  | nil => rfl
  | cons r t ih =>
    change (r.p^r.a * N t) % 2 = 1
    rw [Nat.mul_mod, Nat.pow_mod,h.head.2.2.1,Nat.one_pow,ih h.tail]

theorem even_row {r : Row} (h : r.ok) : 2 ∣ sumRow r ↔ r.a%2=1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold sumRow
  rw [geo_mod (by decide) h.2.2.1]
  omega

theorem no_four {l} (h : Perfect l) : ¬ 4 ∣ S l := by
  rw [h.balance]
  have := N_odd h.good
  omega

theorem other_even {r l} (h : Perfect (r::l)) (hr : r.a%2=1) :
    ∀ x ∈ l, x.a%2=0 := by
  intro x hx
  have t := (even_row h.good.head).mpr hr
  have hxok := h.good.tail x hx
  by_cases he : x.a%2=1
  · have v := Nat.dvd_trans ((even_row hxok).mpr he) (prod_dvd sumRow hx)
    exact False.elim (no_four h (Nat.mul_dvd_mul t v))
  omega

/-- Euler's distinguished component, §1.1. -/
theorem euler {l} (h : Perfect l) :
    ∃ r ∈ l, r.p%4=1 ∧ r.a%4=1 ∧ ∀ x ∈ l, x ≠ r → x.a%2=0 := by
  have h2 : Prime 2 := by
    refine ⟨by decide,fun a ha => ?_⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) ha
    have : a ≠ 0 := by intro t; subst a; simp at ha
    omega
  obtain ⟨r,hr,t⟩ := row_supplier h2 (l:=l) (by rw [h.balance]; exact Nat.dvd_mul_right _ _)
  have ok := h.good r hr
  have ha := (even_row ok).mp t
  have no4 : ¬4 ∣ sumRow r := fun ht => no_four h (Nat.dvd_trans ht (prod_dvd _ hr))
  have hp : r.p%4 = 1 := by
    by_cases e : r.p%4 = 3
    · have div : 4 ∣ 1+r.p := by omega
      apply False.elim
      apply no4
      change 4 ∣ geo r.p r.a
      rw [show r.a = 2*(r.a/2)+1 by omega,geo_pair]
      exact Nat.dvd_mul_right_of_dvd div _
    have := ok.2.2.1
    omega
  have a4 : r.a%4 = 1 := by
    unfold sumRow at no4
    rw [Nat.dvd_iff_mod_eq_zero,geo_mod (by decide) hp] at no4
    omega
  refine ⟨r,hr,hp,a4,?_⟩
  intro x hx ne
  have e := List.perm_cons_erase hr
  exact other_even (h.perm e) ha _ ((List.mem_cons.mp (e.mem_iff.mp hx)).resolve_left ne)

/-- §1.2. I is defined by the gcd, and O is constructed, including its integrality. -/
theorem cut {a b : List Row} (h : Perfect (a++b)) (ha : a ≠ []) (hb : b ≠ []) :
    let I := Nat.gcd (S b) (N a)
    1 < I ∧ ∃ O, S a * I = N a * O ∧ I < O ∧ O < 2*I := by
  have ga : Good a := fun x hx => h.good _ (List.mem_append_left _ hx)
  have gb : Good b := fun x hx => h.good _ (List.mem_append_right _ hx)
  have bal : S a*S b = 2*(N a*N b) := by
    simpa only [S,N,prod_append] using h.balance
  let I := Nat.gcd (S b) (N a)
  have ip : 0 < I := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (Nat.ne_of_gt (N_pos ga)))
  have div : N a ∣ S a * I := by
    unfold I
    rw [Nat.gcd_comm, Nat.dvd_mul_gcd_iff_dvd_mul,bal]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  obtain ⟨O,eo⟩ := div
  have lo : I < O := Nat.lt_of_mul_lt_mul_left (a:=N a)
    (by rw [←eo]; exact Nat.mul_lt_mul_of_pos_right (prod_gt ga ha) ip)
  have lt : S a < 2*N a := Nat.lt_of_mul_lt_mul_right (a:=S b) (by
    rw [bal,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (prod_gt gb hb) (N_pos ga)) (by decide))
  have hi : O < 2*I := Nat.lt_of_mul_lt_mul_left (a:=N a) (by
    rw [←eo,←Nat.mul_assoc,Nat.mul_comm (N a) 2];exact Nat.mul_lt_mul_of_pos_right lt ip)
  exact ⟨show 1 < I by omega, O,eo,lo,hi⟩

/-- The divisibility version of the first assertion of Theorem 9.1. -/
def g3 : List Row → Nat
  | [] => 0
  | r::l => (if r.a=2 ∧ r.p%3=1 then 1 else 0) + g3 l

theorem g3_bound {l : List Row} (h : Perfect l) : 3^g3 l ∣ N l := by
  have t : ∀ t : List Row, 3^g3 t ∣ S t := by
    intro u
    induction u with
    | nil => exact Nat.dvd_refl _
    | cons r u ih =>
      rw [g3, Nat.pow_add]
      refine Nat.mul_dvd_mul ?_ ih
      split
      · next ha =>
        change 3 ∣ geo r.p r.a
        rw [Nat.dvd_iff_mod_eq_zero, geo_mod (by decide) ha.2, ha.1]
      · exact Nat.one_dvd _
  have d := t l
  rw [h.balance, ←Nat.dvd_gcd_mul_iff_dvd_mul,
    Nat.gcd_pow_left_of_gcd_eq_one (show Nat.gcd 3 2 = 1 by decide), Nat.one_mul] at d
  exact d

end OPN
