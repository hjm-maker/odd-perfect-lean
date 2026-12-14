import OddPerfect.SquareLocal

namespace OPN

/-- The nearest integer below I times the row ratio, when I = r^b. -/
private theorem bracket {r c I : Nat} (hr : Prime r) (hr3 : 3 ≤ r) (hd : I ∣ r^c) :
    ∃ Z, Z*r^c ≤ I*geo r c ∧ 2*(I*geo r c) < (2*Z+1)*r^c ∧
      2*(I*geo r c) ≤ 3*I*r^c := by
  obtain ⟨b,hb⟩ := hr.power_divisor hd
  have rp : 0 < r := by omega
  have ip : 0 < I := by rw [hb]; exact Nat.pow_pos rp
  have ir := Nat.le_of_dvd (Nat.pow_pos rp) hd
  have gap : (r-1)*(I*geo r c)+I = (r-1)*(geo r b*r^c)+r^c := by
    calc
      _ = ((r-1)*geo r c + 1)*I := by grind
      _ = ((r-1)*geo r b + 1)*r^c := by rw [geo_id rp,geo_id rp,hb]; ac_rfl
      _ = _ := by grind
  have lo : geo r b*r^c ≤ I*geo r c := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < r-1)
  refine ⟨geo r b, lo, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=r-1)
    have l1 : (r-1)*(2*(I*geo r c)) = 2*((r-1)*(I*geo r c)) := by ac_rfl
    have l2 : (r-1)*((2*geo r b+1)*r^c) = 2*((r-1)*(geo r b*r^c))+(r-1)*r^c := by grind
    have := Nat.mul_le_mul_right (r^c) (show 2 ≤ r-1 by omega)
    omega
  · have t : 2*geo r c ≤ 3*r^c := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r-1)
      have a := geo_id rp c
      have k := Nat.mul_le_mul_right (r^c) (show 2*r ≤ (r-1)*3 by omega)
      rw [Nat.mul_assoc 2, Nat.mul_assoc (r-1)] at k
      rw [Nat.mul_left_comm (r-1) 2]
      omega
    rw [Nat.mul_left_comm 2 I, Nat.mul_comm 3 I,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ t

private theorem narrow {I H K R A O Z : Nat} (ip : 0 < I) (kp : 0 < K) (rp : 0 < R)
    (lo : Z*R ≤ A) (hi : 2*A < (2*Z+1)*R) (sz : 2*A ≤ 3*I*R)
    (eq : A*H = O*R*K) (hl : K < H) (ap : 0 < A)
    (bound : (16*I)^2*H ≤ (16*I+1)^2*K) : False := by
  have zlt : Z < O := by
    apply Nat.lt_of_mul_lt_mul_right (a:=R)
    apply Nat.lt_of_mul_lt_mul_right (a:=K)
    rw [←eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ lo) (Nat.mul_lt_mul_of_pos_left hl ap)
  have h1 : 2*A+R ≤ 2*O*R := by
    have a := Nat.mul_le_mul_right R (show 2*Z+2 ≤ 2*O by omega)
    rw [Nat.add_mul (2*Z) 2] at a
    rw [Nat.add_mul (2*Z) 1, Nat.one_mul] at hi
    omega
  have h2 : O*R*(256*I^2) ≤ A*(256*I^2+33*I) := by
    apply Nat.le_of_mul_le_mul_right _ kp
    calc
      _ = (16*I)^2*(O*R*K) := by grind
      _ = A*((16*I)^2*H) := by rw [← eq]; ac_rfl
      _ ≤ A*((16*I+1)^2*K) := Nat.mul_le_mul_left _ bound
      _ ≤ A*((256*I^2+33*I)*K) := by
        have e : (16*I+1)^2 = 256*I^2+32*I+1 := by grind
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ac_rfl
  have h3 : 2*A*(256*I^2)+256*(I^2*R) ≤ 2*(A*(256*I^2))+99*(I^2*R) := by
    calc
      _ = (2*A+R)*(256*I^2) := by grind
      _ ≤ (2*O*R)*(256*I^2) := Nat.mul_le_mul_right _ h1
      _ = 2*(O*R*(256*I^2)) := by ac_rfl
      _ ≤ 2*(A*(256*I^2+33*I)) := Nat.mul_le_mul_left _ h2
      _ = 2*(A*(256*I^2))+(2*A)*(33*I) := by grind
      _ ≤ 2*(A*(256*I^2))+(3*I*R)*(33*I) := Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _
      _ = _ := by grind
  rw [Nat.mul_assoc 2 A] at h3
  have := Nat.mul_pos (Nat.pow_pos ip : 0 < I^2) rp
  omega

private theorem near_one {x I : Nat} (hx : 16*I < x) (c : Nat) :
    16*I*geo x c ≤ (16*I+1)*x^c := by
  have h := geo_id (by omega : 1 ≤ x) c
  have g := Nat.mul_le_mul_right (geo x c - x^c) (show 16*I ≤ x-1 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at g
  have t : (x-1)*x^c+x^c = x*x^c := by rw [←Nat.succ_mul, show (x-1).succ = x by omega]
  have hi := Nat.mul_le_mul_left (16*I) (geo_low x c)
  have lo := Nat.mul_le_mul_left (x-1) (geo_low x c)
  rw [Nat.add_mul (16*I) 1,Nat.one_mul]
  omega

/-- §5.2. The third row may be absent, encoded by c=0. This proves the
required dichotomy without a bound on the number of distinct primes. -/
theorem spacing {p x r a c T : Nat}
    (hp : Prime p) (hx : Prime x) (hr : Prime r) (hr3 : 3 ≤ r)
    (tp : 0 < T)
    (div : r^c*(x^a*p^2) ∣ geo r c * (geo x a * geo p 2) * T) :
    p ≤ 16*T ∨ x ≤ 16*T := by
  by_cases pl : p ≤ 16*T
  · exact .inl pl
  by_cases xl : x ≤ 16*T
  · exact .inr xl
  let I := Nat.gcd (r^c) T
  have ip : 0 < I := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
  have it : I ≤ T := Nat.gcd_le_right _ tp
  have px : 0 < x := by omega
  have pp : 0 < p := by omega
  have cg : Nat.gcd (r^c*(x^a*p^2)) T = I := by
    have cx := Nat.gcd_pow_left_of_gcd_eq_one (k:=a)
      (prime_coprime hx (Nat.not_dvd_of_pos_of_lt tp (by omega)))
    have cp := Nat.gcd_pow_left_of_gcd_eq_one (k:=2)
      (prime_coprime hp (Nat.not_dvd_of_pos_of_lt tp (by omega)))
    rw [Nat.mul_comm (r^c),Nat.mul_assoc, Nat.gcd_mul_right_left_of_gcd_eq_one cx,
        Nat.gcd_mul_right_left_of_gcd_eq_one cp]
  rw [← Nat.dvd_mul_gcd_iff_dvd_mul,cg] at div
  obtain ⟨O,hO⟩ := div
  have eq : (I*geo r c)*(geo x a * geo p 2) = O*r^c*(x^a*p^2) := by
    calc
      _ = geo r c * (geo x a * geo p 2) * I := by ac_rfl
      _ = _ := by rw [hO]; ac_rfl
  have kpos := Nat.mul_pos (Nat.pow_pos px (n:=a)) (Nat.pow_pos pp (n:=2))
  have lt : x^a*p^2 < geo x a * geo p 2 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (geo_gt (x:=p) (by decide : 0 < 2))
      (Nat.pow_pos px)) (Nat.mul_le_mul_right _ (geo_low _ _))
  have bound : (16*I)^2*(geo x a*geo p 2) ≤ (16*I+1)^2*(x^a*p^2) := by
    have b := Nat.mul_le_mul (near_one (x:=x) (I:=I) (by omega) a) (near_one (x:=p) (I:=I) (by omega) 2)
    rw [Nat.pow_two (16*I),Nat.pow_two (16*I+1),Nat.mul_mul_mul_comm (16*I) (16*I),
      Nat.mul_mul_mul_comm (16*I+1) (16*I+1)]
    exact b
  obtain ⟨Z,z1,z2,z3⟩ := bracket hr hr3 (Nat.gcd_dvd_left (r^c) T)
  exact False.elim (narrow ip kpos (Nat.pow_pos (by omega : 0 < r)) z1 z2 z3 eq lt
    (Nat.mul_pos ip (geo_pos _ _)) bound)

end OPN
