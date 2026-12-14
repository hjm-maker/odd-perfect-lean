import OddPerfect.Order

namespace OPN

theorem F_square_dvd (p : Nat) : F p ∣ F (p^2) := by
  have a : p ≤ p^2+1 := by
    cases p with
    | zero => omega
    | succ p =>
      have t : (p+1)^2 = p^2+2*p+1 := by grind
      omega
  refine ⟨p^2+1-p,?_⟩
  apply Nat.add_right_cancel (m:=F p*p)
  rw [← Nat.mul_add, Nat.sub_add_cancel a]
  unfold F
  grind

private theorem cofactor_large {x j k w : Nat} (hx : 3 ≤ x)
    (hw : x-1 ∣ w+1) (hk : F w = x^j*k) (hne : F w ≠ x^j) : x ≤ k := by
  have h1 : 1 < x-1 := by omega
  have e : x%(x-1) = 1 := by
    calc
      _ = (1+(x-1))%(x-1) := by rw [show 1+(x-1)=x by omega]
      _ = 1 := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt h1]
  have a : F w % (x-1) = 1 := by
    obtain ⟨b,hb⟩ := hw
    rw [show F w = 1+(w+1)*w by unfold F; grind, hb, Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1]
  rw [hk,Nat.mul_mod,Nat.pow_mod,e,Nat.one_pow,Nat.mod_eq_of_lt h1,
    Nat.one_mul,Nat.mod_mod] at a
  have k1 : k ≠ 1 := by intro t; rw [t,Nat.mul_one] at hk; contradiction
  by_cases t : k < x-1
  · rw [Nat.mod_eq_of_lt t] at a; contradiction
  have kn : k ≠ x-1 := by intro t1; rw [t1,Nat.mod_self] at a; omega
  omega

/-- Local estimate (5.2) for a prime t supplied by the row (x,c). -/
theorem square_local {x c t d : Nat}
    (ht : Prime t) (hx : Prime x) (hx3 : 3 ≤ x)
    (hs : geo x c = t*d) : Nat.gcd (x^c) (F t) ≤ x*d^2 := by
  have dp := pos_factor (a:=d) (b:=t) (by rw [Nat.mul_comm,←hs]; exact geo_pos _ _)
  obtain ⟨j,hj⟩ := hx.power_divisor (Nat.gcd_dvd_left (x^c) (F t))
  rw [hj]
  by_cases small : j ≤ 1
  · calc
      _ ≤ x^1 := Nat.pow_le_pow_right (by omega) small
      _ ≤ _ := by rw [Nat.pow_one]; simpa using Nat.mul_le_mul_left x (Nat.pow_le_pow_left dp 2)
  have g1 : x^j ∣ x^c := hj ▸ Nat.gcd_dvd_left (x^c) (F t)
  have g2 : x^j ∣ F t := hj ▸ Nat.gcd_dvd_right (x^c) (F t)
  have x3 : x ≠ 3 := by
    intro e; subst x
    exact nine_not_dvd_F t (Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 2 ≤ j by omega)) g2)
  have l := Nat.mul_le_mul (show 3 ≤ x-1 by omega) dp
  let w := (x-1)*d-1
  have wz : w+1 = (x-1)*d := by unfold w; omega
  have wp : 1 < w := by omega
  have gd : x^j ∣ (w+1)*t+1 := by
    have a := geo_id (show 1 ≤ x by omega) c
    rw [hs] at a
    rw [wz,show (x-1)*d*t = (x-1)*(t*d) by ac_rfl,a]
    exact Nat.dvd_mul_left_of_dvd g1 _
  have fw : x^j ∣ F w := by
    have b := Nat.dvd_mul_left_of_dvd g2 ((w+1)^2)
    have eq : (w+1)^2*F t = ((w+1)*t+1)*((w+1)*t+w) + F w := by
      unfold F; grind
    rw [eq] at b
    exact dvd_cut b (Nat.dvd_mul_right_of_dvd gd _)
  obtain ⟨k,hk⟩ := fw
  have jn : j < c+1 := by
    have := (Nat.pow_dvd_pow_iff_le_right hx.1).mp g1
    omega
  have e : (w+1)*t+1 = x^(c+1) := by
    rw [wz,Nat.pow_succ,Nat.mul_comm (x^c),← geo_id (by omega : 1 ≤ x),hs]
    rw [show (x-1)*d*t = (x-1)*(t*d) by ac_rfl]
  have kl := cofactor_large hx3 (j:=j) (show x-1 ∣ w+1 from ⟨d,wz⟩) hk
    (no_power_in_prime_row hx.1 ht wp (by omega) jn e)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
  calc
    x^j*x ≤ x^j*k := Nat.mul_le_mul_left _ kl
    _ = F w := hk.symm
    _ ≤ (w+1)^2 := by
      have t1 : (w+1)^2 = F w+w := by unfold F; grind
      omega
    _ ≤ (x*d)^2 := Nat.pow_le_pow_left (wz ▸ Nat.mul_le_mul_right d (Nat.sub_le x 1)) 2
    _ = _ := by grind

theorem cancel_left {a b c : Nat} (g : Nat.gcd a b = 1) (h : a ∣ b*c) : a ∣ c := by
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul,g,Nat.one_mul] at h
  exact h

theorem prime_coprime {p n : Nat} (hp : Prime p) (h : ¬ p ∣ n) : Nat.gcd p n = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with t|t
  · exact t
  · exact False.elim (h (Nat.gcd_eq_left_iff_dvd.mp t))

theorem geo_cancel {x c t d L : Nat} (hs : geo x c = t*d) (h : x^c ∣ d*L) :
    x^c ∣ L := by
  have f : Nat.gcd (x^c) d = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a h1 h2
    have b := Nat.dvd_gcd h1 (show a ∣ geo x c by rw [hs]; exact Nat.dvd_mul_left_of_dvd h2 _)
    rw [geo_coprime] at b
    exact Nat.eq_one_of_dvd_one b
  exact cancel_left f h

end OPN
