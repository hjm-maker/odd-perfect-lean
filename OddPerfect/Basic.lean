import Std

/-! Natural-number conventions. A prime is an integer > 1 having no
positive divisors other than 1 and itself. We need no external library. -/
namespace OPN

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def F (x : Nat) := x^2 + x + 1

theorem Prime.split {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · have t := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    rw [h1, Nat.one_mul] at t
    exact .inr t
  · exact .inl (Nat.gcd_eq_left_iff_dvd.mp h2)

theorem Prime.power_divisor {p g c : Nat} (hp : Prime p) (h : g ∣ p^c) :
    ∃ b, g = p^b := by
  induction c generalizing g with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ c ih =>
    rw [Nat.pow_succ] at h
    rcases h with ⟨k,hk⟩
    have hh : p ∣ g*k := hk ▸ Nat.dvd_mul_left p (p^c)
    rcases hp.split hh with ⟨t,ht⟩ | ⟨t,ht⟩
    · have div : t ∣ p^c := by
        refine ⟨k, Nat.eq_of_mul_eq_mul_right (by have := hp.1; omega : 0 < p) ?_⟩
        rw [hk, ht]
        ac_rfl
      obtain ⟨b,hb⟩ := ih div
      exact ⟨b+1, by rw [ht,hb,Nat.pow_succ,Nat.mul_comm]⟩
    · have div : g ∣ p^c := by
        refine ⟨t, Nat.eq_of_mul_eq_mul_right (by have := hp.1; omega : 0 < p) ?_⟩
        rw [hk, ht]
        ac_rfl
      exact ih div

theorem pos_factor {a b : Nat} (h : 0 < a*b) : 0 < a := by
  cases a <;> simp_all

theorem dvd_cut {k a b : Nat} (h : k ∣ a+b) (h' : k ∣ a) : k ∣ b :=
  (Nat.dvd_add_iff_right h').mpr h

theorem pow_compare {u v n : Nat} (hn : n ≠ 0) (h : u^n ≤ v^n) : u ≤ v := by
  exact Nat.le_of_not_lt fun ht => (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_left ht hn)

theorem pow_compare_lt {u v n : Nat} (h : u^n < v^n) : u < v :=
  Nat.lt_of_not_ge fun ht => (Nat.not_le_of_lt h) (Nat.pow_le_pow_left ht n)

theorem F_pos (x : Nat) : 0 < F x := by unfold F; omega

theorem F_upper {x : Nat} (hx : 2 ≤ x) : F x ≤ 2*x^2 := by
  have t : 2*x ≤ x^2 := by simpa [Nat.pow_succ] using Nat.mul_le_mul_right x hx
  unfold F
  omega

theorem F_mod (x d : Nat) : F x % d = F (x % d) % d := by
  unfold F
  simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]

theorem nine_not_dvd_F (x : Nat) : ¬ 9 ∣ F x := by
  intro h
  have t := Nat.mod_eq_zero_of_dvd h
  rw [F_mod] at t
  have c : ∀ a : Fin 9, F a.val % 9 ≠ 0 := by decide
  exact c ⟨x%9, by omega⟩ t

theorem F_mod_three (x : Nat) : F x % 3 = 0 ↔ x % 3 = 1 := by
  rw [F_mod]
  have t : ∀ a : Fin 3, F a.val % 3 = 0 ↔ a.val = 1 := by decide
  exact t ⟨x%3, by omega⟩

/-- Elementary descent. No divisor of F(x) is 2 modulo 3. -/
theorem F_divisor_mod_three (d : Nat) : ∀ x, d ∣ F x → d % 3 ≠ 2 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x hd h2
    have dpos : 0 < d := by omega
    have r : d ∣ F (x % d) := Nat.dvd_of_mod_eq_zero ((F_mod x d).symm.trans
      (Nat.mod_eq_zero_of_dvd hd))
    have lt : F (x%d) < d*d := by
      have a := Nat.mod_lt x dpos
      have b := Nat.mul_le_mul (show x%d + 1 ≤ d from a) (show x%d + 1 ≤ d from a)
      have c := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
      have e : (x%d+1)*(x%d+1) = (x%d)^2 + 2*(x%d)+1 := by grind
      unfold F
      by_cases f : x%d = 0
      · simp [f]; omega
      · omega
    obtain ⟨k,hk⟩ := r
    have kl : k < d := Nat.lt_of_mul_lt_mul_left (hk ▸ lt)
    have k2 := ih k kl (x%d) (by rw [hk]; exact Nat.dvd_mul_left _ _)
    have a : F (x%d)%3 = 0 ∨ F (x%d)%3 = 1 := by
      rw [F_mod]
      have t : ∀ a : Fin 3, F a.val % 3 = 0 ∨ F a.val % 3 = 1 := by decide
      exact t ⟨_, by omega⟩
    have mod9 : F (x%d)%3 = 0 → F (x%d)%9 = 3 := by
      intro h
      have hx := (F_mod_three _).mp h
      rw [F_mod]
      have t : ∀ a : Fin 9, a.val % 3 = 1 → F a.val % 9 = 3 := by decide
      exact t ⟨x%d%9, by omega⟩ (by simp; omega)
    rw [hk, Nat.mul_mod, h2] at a
    have k3 : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨w,hw⟩ := k3
    have fe : F (x%d) = 3*(d*w) := by rw [hk,hw]; ac_rfl
    have f9 := mod9 (Nat.mod_eq_zero_of_dvd (show 3 ∣ F (x%d) from ⟨_,fe⟩))
    rw [fe] at f9
    have a1 : d*w%3 = 1 := by omega
    rw [Nat.mul_mod,h2] at a1
    exact ih w (by omega) (x%d) (by rw [fe]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left w d) 3) (by omega)

theorem prime_F_residue {p x : Nat} (hp : Prime p) (hp3 : 3 < p) (hd : p ∣ F x) :
    p % 3 = 1 := by
  have a := F_divisor_mod_three p x hd
  have b : p % 3 ≠ 0 := by
    intro t
    have := hp.2 3 (Nat.dvd_of_mod_eq_zero t)
    omega
  omega

end OPN
