import OddPerfect.Reduction

namespace OPN

set_option exponentiation.threshold 120000

/-- Thm 6.1, second assertion. The lower bound [OR] and first assertion
are explicit inputs. Exponents 500 and 11 give a shared power of 11000. -/
theorem bound593 {R n : Nat} (big : 10^1500 < n)
    (h : R^22 ≤ 2^220*n^13) : R^1000 < n^593 := by
  have np : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have c : 2^110000 < n^23 := by
    calc
      _ = (2^220)^500 := Nat.pow_mul 2 220 500
      _ < (10^69)^500 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (10^1500)^23 := by rfl
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt big) _
  apply pow_compare_lt (n:=11)
  calc
    _ = (R^22)^500 := by rw [←Nat.pow_mul,←Nat.pow_mul]
    _ ≤ (2^220*n^13)^500 := Nat.pow_le_pow_left h 500
    _ = 2^110000*n^6500 := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    _ < n^23*n^6500 := Nat.mul_lt_mul_of_pos_right c (Nat.pow_pos np)
    _ = _ := by rw [←Nat.pow_add,←Nat.pow_mul]

theorem exponent_gap {n k : Nat} (big : 10^1500 < n)
    (count : 16^(k-2) ≤ n) : 2^(4400+11*max 40 k) < n^4 := by
  by_cases small : k ≤ 1000
  · calc
      _ ≤ 2^15400 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^77)^200 := Nat.pow_mul 2 77 200
      _ < (10^30)^200 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = (10^1500)^4 := by rfl
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt big) _
  · calc
      _ < 2^(4*(k-2)*4) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = (16^(k-2))^4 := by rw [Nat.pow_mul, Nat.pow_mul 2 4]
      _ ≤ _ := Nat.pow_le_pow_left count _

private theorem many_rows {l : List Row} (h : Good l) (a : Thick l)
    (nd : (l.map Row.p).Nodup) :
    (if 3 ∈ l.map Row.p then 16^(l.length-1) else 16^l.length) ≤ N l := by
  induction l with
  | nil => simp [N,prod]
  | cons x l ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have t := ih h.tail (fun r hr => a _ (List.mem_cons_of_mem _ hr)) nd
    have xp : 3 ≤ x.p := h.head.2.1
    have xo := h.head.2.2.1
    have xa := a x List.mem_cons_self
    change _ ≤ x.p^x.a*N l
    by_cases x3 : x.p = 3
    · rw [x3] at nx
      simp [nx] at t
      simp only [List.map_cons,List.mem_cons,x3,true_or,if_true,List.length_cons,Nat.add_sub_cancel]
      exact Nat.le_trans t (by simpa using Nat.mul_le_mul_right (N l) (Nat.pow_pos (by decide : 0 < 3) (n:=x.a)))
    have hv : 16 ≤ x.p^x.a := Nat.le_trans
      (Nat.pow_le_pow_left (by omega : 4 ≤ x.p) 2)
      (Nat.pow_le_pow_right (by omega) xa)
    have n3 : 3 ≠ x.p := Ne.symm x3
    simp only [List.map_cons,List.mem_cons,n3,false_or,List.length_cons,Nat.add_sub_cancel]
    by_cases m : 3 ∈ l.map Row.p
    · rw [if_pos m] at t ⊢
      have lp : 0 < l.length := by cases l <;> simp_all
      have b := Nat.mul_le_mul hv t
      rwa [Nat.mul_comm 16,←Nat.pow_succ,show (l.length-1).succ = l.length by omega] at b
    · rw [if_neg m] at t ⊢
      rw [Nat.pow_succ,Nat.mul_comm (16^l.length)]
      exact Nat.mul_le_mul hv t

theorem count_lower {l} (h : Perfect l) : 16^(l.length-2) ≤ N l := by
  obtain ⟨r,hr,_,ra,_⟩ := euler h
  let t := l.erase r
  have e : l.Perm (r::t) := List.perm_cons_erase hr
  have ht := h.perm e
  have th : Thick t := by
    intro x hx
    have := other_even ht (by omega) _ hx
    have := (ht.good.tail x hx).2.2.2
    omega
  have b := many_rows ht.good.tail th (List.nodup_cons.mp ht.distinct).2
  have el : l.length = t.length + 1 := e.length_eq
  have vt := Nat.pow_pos (by have := ht.good.head.2.1; omega : 0 < r.p) (n:=r.a)
  calc
    _ ≤ 16^(t.length-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N t := by
      split at b
      · exact b
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) b
    _ ≤ r.p^r.a*N t := by simpa using Nat.mul_le_mul_right (N t) vt
    _ = _ := (prod_perm value e).symm

/-- Corollary 7.1 after raising the first inequality to the 40th power.
For the second comparison, 2^(2k) = 4^k bounds log₂ N by [N03]. -/
theorem three_fifths {l} (h : Perfect l) (big : 10^1500 < N l) (rad : RadicalBound l) :
    2^(max 40 l.length) * P l^40 < N l^24 ∧ 4^l.length * P l^80 < N l^48 := by
  have g := exponent_gap big (count_lower h)
  have a : 2^(max 40 l.length) * P l^40 < N l^24 := by
    apply pow_compare_lt (n:=11)
    let m := max 40 l.length
    calc
      _ = 2^(11*m)*(P l^22)^20 := by
        rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm _ 11]
      _ ≤ 2^(11*m)*(2^220*N l^13)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rad 20)
      _ = 2^(4400+11*m)*N l^260 := by
        rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm]
      _ < N l^4*N l^260 := Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (N_pos h.good))
      _ = _ := by rw [←Nat.pow_add,←Nat.pow_mul]
  refine ⟨a,?_⟩
  have b := Nat.pow_lt_pow_left a (n:=2) (by decide)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at b
  rw [show 4 = 2^2 by decide,←Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) b

/-- Consolidated numerical consequences with the published size bound explicit. -/
theorem consequences {l} (h : Perfect l) (big : 10^1500 < N l) :
    RadicalBound l ∧ P l^1000 < N l^593 ∧ 2^(max 40 l.length)*P l^40 < N l^24 ∧
      4^l.length * P l^80 < N l^48 := by
  have r := radical_reduction h
  exact ⟨r,bound593 big r,three_fifths h big r⟩

end OPN
