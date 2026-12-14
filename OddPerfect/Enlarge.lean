import OddPerfect.Radical
import OddPerfect.Divisors

/-! Step 0 of Table 6.1. We track the product of all remaining row
ratios, so there is no exponential loss in the number of enlargements. -/
namespace OPN

def excess (r : Row) := r.p^(r.a-1)
def Lower (z : Nat) (l : List Row) := ∀ r ∈ l, z ≤ r.p

theorem incoming_row {a b : List Row} (h : Perfect (a++b)) (ha : a ≠ []) (hb : b ≠ []) :
    ∃ x ∈ b, ∃ r ∈ a, r.p ∣ sumRow x := by
  obtain ⟨ig,_⟩ := cut h ha hb
  obtain ⟨p,hp,hg⟩ := exists_prime _ ig
  have ga : Good a := fun r hr => h.good _ (List.mem_append_left _ hr)
  obtain ⟨x,hx,xd⟩ := row_supplier hp (Nat.dvd_trans hg (Nat.gcd_dvd_left _ _))
  have ma := (prime_in_rows hp ga).mp (Nat.dvd_trans hg (Nat.gcd_dvd_right _ _))
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp ma
  exact ⟨x,hx,r,hr,eq.symm ▸ xd⟩

private theorem move_row {z : Nat} {x : Row} (ok : x.ok) (sz : z ≤ sumRow x) :
    z*value x ≤ min z x.p * (sumRow x*excess x) := by
  have xp : 0 < x.p := by have := ok.2.1;omega
  have eq : value x = x.p*excess x := by
    have a := ok.2.2.2
    unfold value excess
    rw [Nat.mul_comm,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel a]
  have xs : x.p ≤ sumRow x := Nat.le_trans
    (by simpa using Nat.pow_le_pow_right xp ok.2.2.2 : x.p ≤ x.p^x.a) (geo_low _ _)
  rw [eq]
  by_cases d : z ≤ x.p
  · rw [Nat.min_eq_left d]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ xs)
  rw [Nat.min_eq_right (by omega),Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sz)

private theorem transfer {a b : List Row} {z : Nat}
    (h : Perfect (a++b)) (ha : a ≠ []) (lo : Lower z a) (d : 3 ∣ N (a++b)) :
    z*N b ≤ 3*(S b*prod excess b) := by
  induction b using (measure (fun t : List Row => t.length)).wf.induction generalizing a z with
  | h b ih =>
    by_cases be : b = []
    · subst b
      rw [List.append_nil] at h d
      have p3 : Prime 3 := (primeTest_spec 3).mp (by decide)
      obtain ⟨r,hr,er⟩ := List.mem_map.mp ((prime_in_rows p3 h.good).mp d)
      simpa [N,S,prod,er] using lo _ hr
    obtain ⟨x,hx,r,hr,rd⟩ := incoming_row h ha be
    let c := b.erase x
    have pb : b.Perm (x::c) := List.perm_cons_erase hx
    have pa : (a++b).Perm ((x::a)++c) :=
      (pb.append_left a).trans List.perm_middle
    have l : Lower (min z x.p) (x::a) := by
      intro t ht
      rcases List.mem_cons.mp ht with e|m
      · subst t; exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (lo _ m)
    have dc : 3 ∣ N ((x::a)++c) := by unfold N;rw [←prod_perm value pa];exact d
    have len : c.length < b.length := by have := pb.length_eq; simp at this; omega
    have t := ih c len (h.perm pa) (by simp) l dc
    have v := move_row (h.good x (List.mem_append_right _ hx))
      (Nat.le_trans (lo _ hr) (Nat.le_of_dvd (geo_pos _ _) rd))
    unfold N S
    rw [prod_perm value pb,prod_perm sumRow pb,prod_perm excess pb]
    change z*(value x*N c) ≤ 3*(sumRow x*S c*(excess x*prod excess c))
    calc
      _ = z*value x*N c := (Nat.mul_assoc _ _ _).symm
      _ ≤ min z x.p * (sumRow x*excess x)*N c := Nat.mul_le_mul_right _ v
      _ = (sumRow x*excess x)*(min z x.p*N c) := by ac_rfl
      _ ≤ (sumRow x*excess x)*(3*(S c*prod excess c)) := Nat.mul_le_mul_left _ t
      _ = _ := by ac_rfl

theorem excess_bound {b : List Row} (g : Good b) (th : Thick b) :
    (prod excess b)^4 ≤ W b := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have a := th x List.mem_cons_self
    have xp := g.head.2.1
    change (x.p^(x.a-1) * prod excess t)^4 ≤ x.p^(13*x.a-22)*W t
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (ih g.tail (fun y hy => th _ (List.mem_cons_of_mem _ hy)))

/-- Table 6.1, first line. The actual constant 6^4 is smaller than 2^12
in the squared-weight convention used here. -/
theorem lemma62_step0 {a b : List Row} {z : Nat} (h : Perfect (a++b))
    (ha : a ≠ []) (lo : Lower z a) (d : 3 ∣ N (a++b)) (th : Thick b) :
    z^4 ≤ 2^12 * W b := by
  have g : Good b := fun r hr => h.good _ (List.mem_append_right _ hr)
  have bnd : z ≤ 6*prod excess b := by
    apply Nat.le_of_mul_le_mul_right _ (N_pos g)
    calc
      _ ≤ 3*(S b*prod excess b) := transfer h ha lo d
      _ ≤ 3*(2*N b*prod excess b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (subset_ratio h))
      _ = _ := by rw [show 6=3*2 by decide];ac_rfl
  exact Nat.le_trans (Nat.pow_le_pow_left bnd 4)
    (by rw [Nat.mul_pow];exact Nat.mul_le_mul (by decide) (excess_bound g th))

end OPN
