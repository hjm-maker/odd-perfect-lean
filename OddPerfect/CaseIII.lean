import OddPerfect.Radical

/-! Integer certificates for the last, numerically tight branch of §6.6.
Here z = u*v and w = W(U)^2. The hypotheses are the preceding displayed
inequalities with relaxed powers of 2, derived in PairSupply. -/
namespace OPN

set_option exponentiation.threshold 16000

theorem caseIII_sizes {p t A u v : Nat} (pp : 0 < p)
    (h1 : p^2*t ≤ 16*u^3) (h2 : p ≤ 6*A*t^2*u) (h3 : p*t ≤ 2*v) :
    p^5 ≤ 2^14*A*u^7 ∧ p^13 ≤ 2^28*A^4*(u*v)^7 := by
  have a : p^5 ≤ 1536*A*u^7 := by
    calc
      _ = p*p^4 := by grind
      _ ≤ 6*A*t^2*u*p^4 := Nat.mul_le_mul_right _ h2
      _ = 6*A*u*(p^2*t)^2 := by grind
      _ ≤ 6*A*u*(16*u^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = _ := by grind
  have b : p^3*u ≤ 24*A*(u*v)^2 := by
    calc
      _ = p*(p^2*u) := by grind
      _ ≤ 6*A*t^2*u*(p^2*u) := Nat.mul_le_mul_right _ h2
      _ = 6*A*u^2*(p*t)^2 := by grind
      _ ≤ 6*A*u^2*(2*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
      _ = _ := by grind
  have up : 0 < u := by
    have e := pos_factor (a:=u) (b:=6*A*t^2)
      (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le pp h2)
    exact e
  refine ⟨Nat.le_trans a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),?_⟩
  apply pow_compare (n:=2) (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos up : 0 < u^7)
  calc
    _ = p^5*(p^3*u)^7 := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]
    _ ≤ 1536*A*u^7*(24*A*(u*v)^2)^7 := Nat.mul_le_mul a (Nat.pow_le_pow_left b 7)
    _ = (1536*24^7)*(A^8*(u*v)^14*u^7) := by
      rw [Nat.mul_pow (24*A),Nat.mul_pow 24,←Nat.pow_mul, show A^8=A*A^7 by rw [Nat.pow_succ,Nat.mul_comm]]
      ac_rfl
    _ ≤ (2^28)^2*(A^8*(u*v)^14*u^7) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [Nat.mul_pow (2^28*A^4), Nat.mul_pow (2^28),←Nat.pow_mul A,←Nat.pow_mul (u*v)]; ac_rfl

/-- The two branches give p^824 and p^785, against the required p^784.
This checks the 1/112 surplus without logs, roots, or floating-point powers. -/
theorem last_branch {p A u z w : Nat} (pp : 0 < p) (ap : 0 < A)
    (a : p^5 ≤ 2^14*A*u^7) (b : p^13 ≤ 2^28*A^4*z^7)
    (h : z^12*u^10 ≤ 2^230*w^2 ∨ z^48*p^23 ≤ 2^920*w^8) :
    p^785 ≤ 2^8500*A^232*w^56 := by
  have r : p^624 ≤ 2^1344*A^192*z^336 := by
    have e := Nat.pow_le_pow_left b 48
    rwa [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
  rcases h with c|c
  · have s : p^200 ≤ 2^560*A^40*u^280 := by
      have e := Nat.pow_le_pow_left a 40
      rwa [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
    have d : z^336*u^280 ≤ 2^6440*w^56 := by
      have e := Nat.pow_le_pow_left c 28
      rwa [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
    calc
      _ ≤ p^(624+200) := Nat.pow_le_pow_right pp (by decide)
      _ = p^624*p^200 := Nat.pow_add _ _ _
      _ ≤ (2^1344*A^192*z^336)*(2^560*A^40*u^280) := Nat.mul_le_mul r s
      _ = (2^1344*2^560)*(A^192*A^40)*(z^336*u^280) := by ac_rfl
      _ ≤ (2^1344*2^560)*(A^192*A^40)*(2^6440*w^56) := Nat.mul_le_mul_left _ d
      _ = (2^(1344+560+6440))*A^232*w^56 := by
        rw [Nat.pow_add 2 (1344+560),Nat.pow_add 2 1344,←Nat.pow_add A,show 192+40=232 by decide]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · have d : z^336*p^161 ≤ 2^6440*w^56 := by
      have e := Nat.pow_le_pow_left c 7
      rwa [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
    calc
      _ = p^624*p^161 := Nat.pow_add _ 624 161
      _ ≤ 2^1344*A^192*z^336*p^161 := Nat.mul_le_mul_right _ r
      _ = 2^1344*A^192*(z^336*p^161) := by ac_rfl
      _ ≤ 2^1344*A^192*(2^6440*w^56) := Nat.mul_le_mul_left _ d
      _ = (2^(1344+6440))*A^192*w^56 := by rw [Nat.pow_add 2 1344]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ap (by decide)))

theorem last_target {p A u v t w : Nat} (pp : 0 < p) (ap : 0 < A)
    (h1 : p^2*t ≤ 16*u^3) (h2 : p ≤ 6*A*t^2*u) (h3 : p*t ≤ 2*v)
    (h : (u*v)^12*u^10 ≤ 2^230*w^2 ∨ (u*v)^48*p^23 ≤ 2^920*w^8) : Target p A w := by
  obtain ⟨a,b⟩ := caseIII_sizes pp h1 h2 h3
  have r := last_branch pp ap a b h
  unfold Target
  apply pow_compare (n:=56) (by decide)
  rw [Nat.mul_pow, Nat.mul_pow, ←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right pp (by decide : 14*56 ≤ 785)) (Nat.le_trans r
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ap (by decide)))))

end OPN
