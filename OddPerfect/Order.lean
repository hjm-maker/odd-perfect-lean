import OddPerfect.Component

namespace OPN

private theorem one_mod_of_mul {z : Nat} (hz : 1 < z) (v : Nat) :
    (z*v+1)%z = 1 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

private theorem mod_min {x k z : Nat} (hx : 1 < x) (hk : 0 < k)
    (h : x^k % z = 1) : z < x^k := by
  have xl : 1 < x^k := Nat.one_lt_pow (by omega : k ≠ 0) hx
  by_cases b : x^k < z
  · rw [Nat.mod_eq_of_lt b] at h
    omega
  by_cases e : x^k = z
  · rw [e,Nat.mod_self] at h
    omega
  omega

/-- If x^j is at most z² and is 1 modulo z, then j is the order of x
modulo z. Two complementary positive exponents cannot both return 1. -/
theorem short_order {x j z n : Nat} (hx : 1 < x) (hz : 1 < z) (jp : 0 < j)
    (low : x^j ≤ z^2) (a : x^j % z = 1) (b : x^n % z = 1) : j ∣ n := by
  let r := n%j
  have rj : r < j := Nat.mod_lt _ jp
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro bad
  have rp : 0 < r := Nat.pos_of_ne_zero bad
  have er : x^r % z = 1 := by
    rw [show n = r + j*(n/j) from (Nat.mod_add_div n j).symm, Nat.pow_add,
      Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (x^j), a, Nat.one_pow,Nat.mod_eq_of_lt hz,
      Nat.mul_one,Nat.mod_mod] at b
    exact b
  have es : x^(j-r) % z = 1 := by
    have e : x^j = x^r*x^(j-r) := by rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt rj)]
    rw [e,Nat.mul_mod,er,Nat.one_mul,Nat.mod_mod] at a
    exact a
  have g : z^2 < x^j := by
    rw [Nat.pow_two,show x^j = x^r*x^(j-r) by rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt rj)]]
    exact Nat.mul_lt_mul_of_lt_of_lt (mod_min hx rp er) (mod_min hx (by omega) es)
  omega

/-- A prime cofactor rules out the exceptional equality in the local
estimate for square components. No perfect-power classification is needed. -/
theorem no_power_in_prime_row {x j w p n : Nat} (hx : 1 < x) (hp : Prime p)
    (hw : 1 < w) (jp : 0 < j) (jn : j < n)
    (e : (w+1)*p+1 = x^n) : F w ≠ x^j := by
  intro eq
  have f : x^j = (w+1)*w+1 := by rw [←eq];unfold F; grind
  have low : x^j ≤ (w+1)^2 := by
    rw [f,show (w+1)^2 = (w+1)*w+1+w by grind]; omega
  have jn' := short_order (n:=n) hx (by omega : 1 < w+1) jp low
    (by rw [f];exact one_mod_of_mul (by omega) _)
    (by rw [←e];exact one_mod_of_mul (by omega) _)
  have t : 1 < (w+1)*w := by
    have := Nat.mul_le_mul (show 2 ≤ w+1 by omega) (show 2 ≤ w by omega)
    omega
  obtain ⟨k,ek⟩ := jn'
  have con : (w+1)*w ∣ (w+1)*p := by
    have u : x^n % ((w+1)*w) = 1 := by
      rw [ek,Nat.pow_mul,Nat.pow_mod,f, Nat.add_comm,Nat.add_mod_right,
        Nat.mod_eq_of_lt t, Nat.one_pow,Nat.mod_eq_of_lt t]
    rw [←e] at u
    have uu := Nat.mod_add_div ((w+1)*p+1) ((w+1)*w)
    rw [u] at uu
    exact ⟨((w+1)*p+1)/((w+1)*w),by omega⟩
  have dv := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < w+1) con
  have wp : w = p := (hp.2 _ dv).resolve_left (by omega)
  have g := Nat.pow_lt_pow_right hx jn
  rw [f,←e,wp] at g
  omega

end OPN
