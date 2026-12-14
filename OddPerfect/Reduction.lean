import OddPerfect.CaseI
import OddPerfect.CaseII
import OddPerfect.Pair

namespace OPN

set_option exponentiation.threshold 5000

theorem square_frame {q p : Nat} {u} (h : Perfect (⟨q,1⟩::⟨p,2⟩::u))
    (d : 3 ∣ N (⟨q,1⟩::⟨p,2⟩::u)) :
    Frame [⟨q,1⟩,⟨p,2⟩] u (min q p) := by
  refine ⟨h,?_,d,?_,fun r m => other_even h rfl _ (List.mem_cons_of_mem _ m)⟩
  · exact Nat.dvd_mul_right_of_dvd ((even_row h.good.head).mpr rfl) _
  · intro r m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact Nat.min_le_left _ _
    exact Nat.min_le_right _ _

/-- Covers the two short branches of §6.3 and a wider range by using step 1. -/
theorem moderate_ratio {q p : Nat} {u} (h : Frame [⟨q,1⟩,⟨p,2⟩] u (min q p))
    (small : q ≤ 2^20*p) : q^9 ≤ 2^220*(p^4*W u) := by
  have pp : 0 < p := by have := h.perfect.good.tail.head.2.1;change 3 ≤ p at this;omega
  let z := min q p
  have m : q ≤ 2^20*z := by unfold z;omega
  have e := growth1 h (by simp)
  apply pow_compare (n:=2) (by decide)
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  calc
    _ ≤ (2^20*z)^18 := Nat.pow_le_pow_left m 18
    _ = 2^360*(z^6*z^12) := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_add]
    _ ≤ 2^360*(p^8*(2^80*W u^2)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (Nat.min_le_right _ _) 6)
        (Nat.pow_le_pow_right pp (by decide))) e)
    _ = _ := by rw [Nat.mul_left_comm (p^8),←Nat.mul_assoc]

/-- The square-supplier branch of Theorem 6.1. The cases cover every
allocation of the two copies of p permitted by the balance identity. -/
theorem square_radical {p q A : Nat} {u : List Row}
    (h : Perfect (⟨q,1⟩::⟨p,2⟩::u)) (ql : 2^24 < q) (ha : F p = A*q) :
    RadicalBound (⟨q,1⟩::⟨p,2⟩::u) := by
  have hp : Prime p := h.good.tail.head.1
  have p3 : 3 ≤ p := h.good.tail.head.2.1
  have po : p%2=1 := h.good.tail.head.2.2.1
  have qo : q%2=1 := h.good.head.2.2.1
  have nq := no_direct_return p3 po qo ha
  have ap := pos_factor (ha ▸ F_pos p : 0 < A*q)
  have pl : 2^10 < p := by
    have b := F_upper (by omega : 2 ≤ p)
    have le := Nat.le_of_dvd (F_pos p) (show q ∣ F p by rw [ha]; exact Nat.dvd_mul_left _ _)
    apply pow_compare_lt (n:=2)
    omega
  have ps : p^2 ∣ S u := by
    have b := h.balance
    change geo q 1*(geo p 2*S u) = 2*(q^1*(p^2*N u)) at b
    rw [show geo q 1 = q+1 by simp [geo,Nat.add_comm]] at b
    apply cancel_left (geo_coprime p 2)
    apply cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hp nq))
    rw [b]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _
  apply weight_suffices h
  change q^9 ≤ 2^220*(p^4*W u)
  by_cases ex : ∃ x ∈ u, x.a=2 ∧ p ∣ F x.p
  · obtain ⟨x,hx,xa,df⟩ := ex
    have p1 := prime_F_residue hp (by omega) df
    have da : 3 ∣ A := by
      have d := Nat.dvd_of_mod_eq_zero ((F_mod_three p).mpr p1)
      rw [ha,Nat.mul_comm] at d
      have cp : Nat.gcd q 3 = 1 :=
        prime_coprime h.good.head.1 (Nat.not_dvd_of_pos_of_lt (by decide) (by change 3 < q; omega))
      rw [Nat.gcd_comm] at cp
      exact cancel_left cp d
    have d3 : 3 ∣ S (⟨q,1⟩::⟨p,2⟩::u) := by
      change 3 ∣ geo q 1*(geo p 2*S u)
      rw [geo_two,ha]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd da _) _) _
    rw [h.balance,←Nat.dvd_gcd_mul_iff_dvd_mul,show Nat.gcd 3 2=1 by decide,Nat.one_mul] at d3
    have f := square_frame h d3
    by_cases small : q ≤ 2^20*p
    · exact moderate_ratio f small
    have low : 2^19*A < p := by
      have v := Nat.mul_lt_mul_of_pos_left (show 2^20*p < q by omega) ap
      rw [←ha] at v
      have t := Nat.lt_of_lt_of_le v (F_upper (by omega : 2 ≤ p))
      rw [Nat.pow_two,←Nat.mul_assoc,←Nat.mul_assoc] at t
      have := Nat.lt_of_mul_lt_mul_right t
      rw [Nat.mul_comm A] at this
      omega
    apply reduced_weight (by omega) ha
    obtain ⟨x,c⟩ := x
    change c=2 at xa
    subst c
    change p ∣ F x at df
    let v := u.erase (⟨x,2⟩ : Row)
    have pe : u.Perm (⟨x,2⟩::v) := List.perm_cons_erase hx
    have fr := f.perm pe
    rw [Nat.min_eq_right (by omega : p ≤ q)] at fr
    by_cases both : p^2 ∣ F x
    · rw [show W u = W (⟨x,2⟩::v) from prod_perm _ pe]
      exact caseI fr ha (by omega) both
    have more : p ∣ S v := by
      obtain ⟨b,hb⟩ := df
      have nd : ¬p ∣ b := fun d => both (by rw [hb,Nat.pow_two];exact Nat.mul_dvd_mul_left _ d)
      rw [show S u = geo x 2*S v from prod_perm _ pe,geo_two,hb,Nat.pow_two,Nat.mul_assoc] at ps
      exact (hp.split (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) ps)).resolve_left nd
    obtain ⟨y,my,dy⟩ := row_supplier hp more
    have py := List.perm_cons_erase my
    have ft := fr.perm (py.cons _)
    have ev := ft.move.ordinary _ List.mem_cons_self
    have ay := ft.good.tail.head.2.2.2
    by_cases hy : y.a=2
    · obtain ⟨y,c⟩ := y
      change c=2 at hy
      subst c
      rw [sumRow,geo_two] at dy
      have ne : x ≠ y := ft.distinct
      rw [show W u = W (⟨x,2⟩::⟨y,2⟩::_) from prod_perm _ (pe.trans (py.cons _))]
      by_cases xy : x < y
      · exact caseIII ft ha low xy df dy
      rw [show W (⟨x,2⟩::⟨y,2⟩::v.erase ⟨y,2⟩) = W (⟨y,2⟩::⟨x,2⟩::v.erase ⟨y,2⟩)
        from prod_perm _ (List.Perm.swap _ _ _)]
      exact caseIII (ft.perm (List.Perm.swap _ _ _)) ha low (by omega) dy df
    rw [show W u = W (⟨x,2⟩::y::v.erase y) from prod_perm _ (pe.trans (py.cons _))]
    exact caseII ft ha df dy (by omega)
  · exact reduced_weight (by omega) ha (no_square_supplier h ps ap ex)

theorem small_special {q : Nat} {t} (h : Perfect (⟨q,1⟩::t)) (small : q ≤ 2^24) :
    RadicalBound (⟨q,1⟩::t) := by
  apply weight_suffices h
  have w := W_pos h.good.tail
  calc
    _ ≤ (2^24)^9 := Nat.pow_le_pow_left small 9
    _ ≤ 2^220 := by decide
    _ ≤ _ := by simpa using Nat.mul_le_mul_left (2^220) w

/-- Theorem 6.1, first bound for an arbitrary prime factorization. -/
theorem radical_reduction {l} (h : Perfect l) : RadicalBound l := by
  obtain ⟨⟨q,e⟩,hm,_,e4,_⟩ := euler h
  change e%4=1 at e4
  let t := l.erase (⟨q,e⟩ : Row)
  have perm : l.Perm (⟨q,e⟩::t) := List.perm_cons_erase hm
  have h1 := h.perm perm
  suffices s : RadicalBound (⟨q,e⟩::t) by
    unfold RadicalBound P N
    rw [prod_perm Row.p perm,prod_perm value perm]
    exact s
  by_cases el : 5 ≤ e
  · exact large_euler h1 el (by omega)
  have e1 : e = 1 := by omega
  subst e
  by_cases ql : q ≤ 2^24
  · exact small_special h1 ql
  have qp : Prime q := h1.good.head.1
  have d : q ∣ S t := by
    have w := h1.balance
    change geo q 1*S t = 2*(q^1*N t) at w
    apply cancel_left (a:=q) (b:=geo q 1) (by simpa using geo_coprime q 1)
    rw [w,Nat.pow_one]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  obtain ⟨⟨p,a⟩,m,hd⟩ := row_supplier qp d
  let u := t.erase (⟨p,a⟩ : Row)
  have pt : t.Perm (⟨p,a⟩::u) := List.perm_cons_erase m
  have h2 := h1.perm (pt.cons (⟨q,1⟩ : Row))
  have ea : a%2=0 := other_even h1 rfl _ m
  have ap : 1 ≤ a := (h1.good.tail _ m).2.2.2
  suffices s : RadicalBound (⟨q,1⟩::⟨p,a⟩::u) by
    unfold RadicalBound P N
    rw [prod_perm Row.p (pt.cons _),prod_perm value (pt.cons _)]
    exact s
  by_cases hi : 4 ≤ a
  · exact high_supplier h2 hi hd
  have a2 : a=2 := by omega
  subst a
  change q ∣ geo p 2 at hd
  rw [geo_two] at hd
  obtain ⟨A,ha⟩ := hd
  rw [Nat.mul_comm] at ha
  exact square_radical h2 (by omega) ha

end OPN
