import OddPerfect.General
import OddPerfect.Corollaries
import OddPerfect.CaseIII
import OddPerfect.TwoWay

/-! Public statements over natural numbers. OddPerfect is defined using the
literal sum of divisors, and rad using the product of distinct prime divisors.
The explicit argument big records the external size estimate [OR]. -/
namespace OPN

set_option exponentiation.threshold 120000

/-- Theorem 5.1 with the rational exponent cleared. -/
theorem theorem51_general {n p a : Nat} (hn : OddPerfect n) (hp : Prime p)
    (ha : 0 < a) (d : Exact p a n) :
    let m := a*(a+1)+1
    (p^a)^(2*m+1) < (16*n)^m := by
  obtain ⟨l,h,rfl⟩ := hn.rows
  exact fixed_exponent h (exact_in_rows h hp ha d)

theorem theorem51_linear {n p : Nat} (hn : OddPerfect n) (hp : Prime p)
    (d : Exact p 1 n) : p^3 ≤ 16*n := by
  obtain ⟨l,h,rfl⟩ := hn.rows
  exact linear_component h (exact_in_rows h hp (by decide) d)

theorem theorem51_square {n p : Nat} (hn : OddPerfect n) (hp : Prime p)
    (d : Exact p 2 n) : p^5 < 64*n := by
  obtain ⟨l,h,rfl⟩ := hn.rows
  exact square_component h (exact_in_rows h hp (by decide) d)

theorem theorem51_non_linear {n p a : Nat} (hn : OddPerfect n) (hp : Prime p)
    (ha : 2 ≤ a) (d : Exact p a n) : p^5 < 64*n := by
  by_cases a2 : a=2
  · subst a; exact theorem51_square hn hp d
  have pp : 0 < p := Nat.lt_trans (by decide) hp.1
  let m := a*(a+1)+1
  have b : (p^a)^2 < 16*n := by
    apply pow_compare_lt (n:=m)
    rw [←Nat.pow_mul]
    exact Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (Nat.pow_pos pp) (show 2*m ≤ 2*m+1 by omega))
      (theorem51_general hn hp (by omega) d)
  rw [←Nat.pow_mul] at b
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right pp (show 5 ≤ a*2 by omega)) (by omega)

/-- Theorem 6.1, first bound. All powers are natural numbers. -/
theorem theorem61 {n : Nat} (hn : OddPerfect n) :
    rad n^22 ≤ 2^220*n^13 := by
  obtain ⟨l,h,rfl⟩ := hn.rows
  rw [rad_as_product h.good h.distinct]
  exact radical_reduction h

theorem theorem61_593 {n : Nat} (hn : OddPerfect n)
    (big : 10^1500 < n) : rad n^1000 < n^593 :=
  bound593 big (theorem61 hn)

/-- Corollary 7.1 in integers. The middle assertion encodes
log₂ n < 2^(80 b), b = max(1,k/40). The last assertion is equivalent
to (rad n)^80 * log₂ n < n^48, by applying log₂ to both sides. -/
theorem corollary71 {n : Nat} (hn : OddPerfect n) (big : 10^1500 < n)
    (upper : n < 2^(4^(primeList n).length)) :
    let k := (primeList n).length
    2^(max 40 k)*rad n^40 < n^24 ∧ n < 2^(2^(2*max 40 k)) ∧
      n^(rad n^80) < 2^(n^48) := by
  obtain ⟨l,h,rfl⟩ := hn.rows
  have kl := (primeList_perm h.good h.distinct).length_eq
  rw [List.length_map] at kl
  rw [kl] at upper
  dsimp only
  rw [kl,rad_as_product h.good h.distinct]
  obtain ⟨a,b⟩ := three_fifths h big (radical_reduction h)
  refine ⟨a,?_,?_⟩
  · apply Nat.lt_of_lt_of_le upper
    apply Nat.pow_le_pow_right (by decide)
    rw [show 4=2^2 by decide,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt upper) _)
    rw [←Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) b

/-- The initial, non-asymptotic assertion of Theorem 9.1. -/
theorem theorem91_g3 {l : List Row} (h : Perfect l) : g3 l ≤ vp 3 (N l) := by
  have h3 : Prime 3 := (primeTest_spec 3).mp (by decide)
  have v := vp_spec h3 (N_pos h.good)
  apply Nat.le_of_not_lt
  intro a
  exact v.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ a) (g3_bound h))

-- Concrete checks safeguard the meaning of the executable definitions.
example : sigma 28 = 56 := by decide
example : sigma 45 = 78 := by decide
example : rad 45 = 15 := by decide
example : rad 1 = 1 := by decide

end OPN
