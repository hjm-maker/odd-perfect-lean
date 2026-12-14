import OddPerfect.Basic

/-! Lemma 6.4 and Table 6.2. Small cases use a kernel decision, not the compiler. -/
namespace OPN

private def testB (u B : Nat) : Bool :=
  let p := F u / B
  if 0 < B ∧ F u = B*p ∧ p%3 = 1 then
    (List.range ((F p + 1) / u^2 + 1)).all fun d =>
      decide (d % 2 = 0 → 2 ≤ d → ¬ (d*u^2 - 1) ∣ F p)
  else true

private def testU (u : Nat) : Bool :=
  if 3 ≤ u ∧ u%2 = 1 then (List.range (u+1)).all (testB u) else true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_check : (List.range 29).all testU = true := by decide +kernel

private theorem small_return {u p q B d : Nat}
    (hu : 3 ≤ u) (ho : u%2 = 1) (hl : u < 29) (hup : u < p)
    (hb : F u = B*p) (hr : p%3 = 1) (hq : q ∣ F p)
    (hd : q+1 = d*u^2) (he : d%2 = 0) (hd2 : 2 ≤ d) : False := by
  have bpos := pos_factor (hb ▸ F_pos u : 0 < B*p)
  have bl : B ≤ u := by
    apply Nat.le_of_not_lt
    intro h
    have t := Nat.mul_le_mul (show u+1 ≤ B from h) (show u+1 ≤ p from hup)
    have w : (u+1)*(u+1) = F u + u := by unfold F; grind
    omega
  have st := List.all_eq_true.mp small_check u (List.mem_range.mpr hl)
  unfold testU at st
  rw [if_pos ⟨hu,ho⟩] at st
  have bt := List.all_eq_true.mp st B (List.mem_range.mpr (by omega))
  have pe : F u / B = p := (Nat.eq_div_of_mul_eq_right (by omega) hb.symm).symm
  simp only [testB, pe, if_pos (show 0 < B ∧ F u = B*p ∧ p%3 = 1 from ⟨bpos,hb,hr⟩)] at bt
  have dl : d ≤ (F p+1)/u^2 :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by
      have := Nat.le_of_dvd (F_pos p) hq
      omega)
  have z := of_decide_eq_true (List.all_eq_true.mp bt d (List.mem_range.mpr (by omega)))
  apply z he hd2
  rwa [show d*u^2-1 = q by omega]

/-- Identity (6.6), keeping the full multiple of u². -/
def D (A B : Nat) := 1+B+(1+A)*B^2

theorem expansion {u p q A B : Nat} (hb : F u = B*p) (ha : F p = A*q) :
    B^2*A*(q+1) = u^2*(u^2+2*u+3+B) + (D A B + (B+2)*u) := by
  calc
    _ = B^2*(A*q+A) := by grind
    _ = (B*p)^2+B*(B*p)+(1+A)*B^2 := by rw [← ha]; unfold F; grind
    _ = _ := by rw [← hb]; unfold F D; grind

private theorem Ad_lower {u p q A B d : Nat}
    (hu : 29 ≤ u) (hup : u < p) (hp : Prime p) (hq : Prime q)
    (hb : F u = B*p) (ha : F p = A*q)
    (hd : q+1 = d*u^2) (he : d%2 = 0) (hd2 : 2 ≤ d) (pr : p%3 = 1) :
    18 ≤ A*d := by
  have t : 3 ∣ F p := Nat.dvd_of_mod_eq_zero ((F_mod_three p).mpr pr)
  have qa : 3 < q := by
    have x := Nat.mul_le_mul hd2 (Nat.pow_le_pow_left hu 2)
    omega
  have p3 : Prime 3 := by
    refine ⟨by decide, ?_⟩
    intro a h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    have : a ≠ 2 := by intro e; subst a; exact (by decide : ¬2 ∣ 3) h
    have : a ≠ 0 := by intro e; subst a; simp at h
    omega
  have a3 : 3 ∣ A := by
    rcases p3.split (ha ▸ t : 3 ∣ A*q) with h | h
    · exact h
    · have := hq.2 3 h
      omega
  have ao : A%2 = 1 := by
    have f : F p % 2 = 1 := by
      rw [F_mod]
      have c : ∀ x : Fin 2, F x.val % 2 = 1 := by decide
      exact c ⟨_,by omega⟩
    rw [ha,Nat.mul_mod] at f
    by_cases h : A%2 = 0
    · simp [h] at f
    omega
  by_cases a : 9 ≤ A
  · exact Nat.mul_le_mul a hd2
  have ae : A = 3 := by omega
  subst A
  by_cases s : 6 ≤ d
  · omega
  have dcase : d=2 ∨ d=4 := by omega
  rcases dcase with rfl | rfl
  · have d6 : p ∣ 6*u+10 := by
      have a1 : p ∣ 6*F u := by rw [hb]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left p B) 6
      have a2 : 6*F u = p*(p+1) + (6*u+10) := by
        have e1 : p*(p+1)+1 = F p := by unfold F; grind
        unfold F at *
        omega
      rw [a2] at a1
      exact dvd_cut a1 (Nat.dvd_mul_right _ _)
    have dv : p ∣ 76 := by
      have z : p ∣ 36*F u + 4*(6*u+10) := by
        rw [hb]
        exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _) (Nat.dvd_mul_left_of_dvd d6 _)
      have z' : 36*F u + 4*(6*u+10) = 6*u*(6*u+10)+76 := by unfold F; grind
      rw [z'] at z
      exact dvd_cut z (Nat.dvd_mul_left_of_dvd d6 _)
    rcases hp.split (a:=4) (b:=19) dv with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 19) h; omega
  · have e : q = (2*u-1)*(2*u+1) := by
      have g : (2*u-1)*(2*u+1)+1 = 4*u^2 := by
        obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
        rw [ek, show 2*(1+k)-1 = 1+2*k by omega]
        grind
      omega
    have v := hq.2 (2*u-1) ⟨_,e⟩
    have t1 : 29*u ≤ u^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right u hu
    omega

private theorem F_tight {x : Nat} (hx : 29 ≤ x) : 26*F x ≤ 27*x^2 := by
  have v : 29*x ≤ x^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right x hx
  unfold F
  omega

private theorem residue_bound {u p q A B d : Nat}
    (hu : 29 ≤ u) (hup : u < p) (hb : F u = B*p) (ha : F p = A*q)
    (hd : q+1 = d*u^2) (hd2 : 2 ≤ d) (had : 18 ≤ A*d) :
    D A B + (B+2)*u < u^2 := by
  have q0 : 1681 ≤ q := by
    have := Nat.mul_le_mul hd2 (Nat.pow_le_pow_left hu 2)
    omega
  have g1 : 1681*26*(A*(q+1)) ≤ 1682*27*p^2 := by
    calc
      _ = 26*A*(1681*(q+1)) := by grind
      _ ≤ 26*A*(1682*q) := Nat.mul_le_mul_left _ (by omega)
      _ = 1682*(26*F p) := by rw [ha]; ac_rfl
      _ ≤ 1682*(27*p^2) := Nat.mul_le_mul_left _ (F_tight (by omega))
      _ = _ := by ac_rfl
  have g2 : (26*26)*(B^2*p^2) ≤ (27*27)*(u^2*u^2) := by
    have l := Nat.pow_le_pow_left (F_tight hu) 2
    rwa [hb, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.pow_two 26, Nat.pow_two 27,
      Nat.pow_two (u^2)] at l
  have g3 : 33106806*(u^2*u^2) ≥ 29545256*((B^2*(A*d))*u^2) := by
    calc
      29545256*((B^2*(A*d))*u^2) = (26*26*B^2)*(1681*26*(A*(q+1))) := by
        rw [hd]; grind
      _ ≤ (26*26*B^2)*(1682*27*p^2) := Nat.mul_le_mul_left _ g1
      _ = 1682*27*((26*26)*(B^2*p^2)) := by grind
      _ ≤ 1682*27*((27*27)*(u^2*u^2)) := Nat.mul_le_mul_left _ g2
      _ = _ := by grind
  have g : 8*(B^2*(A*d)) ≤ 9*u^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < u) : 0 < u^2)
    rw [Nat.mul_assoc, Nat.mul_assoc 9]
    omega
  have b1 : 16*B^2 ≤ u^2 := by have := Nat.mul_le_mul_left (B^2) had; omega
  have b2 : 16*(A*B^2) ≤ 9*u^2 := by
    have t : 2*(A*B^2) ≤ B^2*(A*d) := by
      calc
        _ = B^2*(A*2) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd2)
    omega
  have b3 : 4*B ≤ u := by
    apply pow_compare (n:=2) (by decide)
    rw [Nat.mul_pow]; exact b1
  have ub : 4*(B*u) ≤ u^2 := by rw [← Nat.mul_assoc,Nat.pow_two]; exact Nat.mul_le_mul_right u b3
  have u2 : 29*u ≤ u^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right u hu
  unfold D
  rw [Nat.add_mul 1 A, Nat.add_mul B 2, Nat.one_mul]
  omega

/-- Lemma 6.4, first assertion. Oddness of p follows from the hypotheses. -/
theorem no_double_return {u p q : Nat}
    (hu : 3 ≤ u) (ho : u%2 = 1) (hp : Prime p) (hq : Prime q) (qo : q%2 = 1)
    (hpF : p ∣ F u) (hqF : q ∣ F p) : ¬u^2 ∣ q+1 := by
  rintro ⟨d,hd⟩
  rw [Nat.mul_comm] at hd
  have de : d%2 = 0 := by
    have t : (d*u^2)%2 = 0 := by rw [← hd]; omega
    rwa [Nat.mul_mod, Nat.pow_mod, ho, show 1^2%2=1 by decide, Nat.mul_one,Nat.mod_mod] at t
  have d2 : 2 ≤ d := by
    have dp := pos_factor (a:=d) (b:=u^2) (by rw [←hd]; omega)
    omega
  have p2 := hp.1
  have up : u < p := by
    apply pow_compare_lt (n:=2)
    have l := Nat.mul_le_mul_right (u^2) d2
    have a := Nat.le_of_dvd (F_pos p) hqF
    have b : p+2 < p^2 ∨ p=2 := by
      by_cases m : p = 2
      · exact .inr m
      have t : 3*p ≤ p^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right p (show 3 ≤ p by omega)
      omega
    have c := Nat.pow_le_pow_left hu 2
    unfold F at a
    rcases b with b | b
    · omega
    · subst p; omega
  have pr := prime_F_residue hp (by omega) hpF
  obtain ⟨B,hb⟩ := hpF
  rw [Nat.mul_comm] at hb
  by_cases h : u < 29
  · exact small_return hu ho h up hb pr hqF hd de d2
  obtain ⟨A,ha⟩ := hqF
  rw [Nat.mul_comm] at ha
  have he := expansion hb ha
  have div : u^2 ∣ D A B + (B+2)*u := by
    apply dvd_cut (k:=u^2) (a:=u^2*(u^2+2*u+3+B)) _ (Nat.dvd_mul_right _ _)
    rw [← he,hd]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
  have had := Ad_lower (by omega) up hp hq hb ha hd de d2 pr
  have lt := residue_bound (by omega) up hb ha hd d2 had
  exact Nat.not_dvd_of_pos_of_lt (by unfold D; omega) lt div

private theorem F_three {x : Nat} (hx : 0 < x) : F x ≤ 3*x^2 := by
  have h : x ≤ x^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right x hx
  unfold F; omega

/-- The first estimate in (6.5), with the paper's intermediate constant 96. -/
theorem short_return_bound {u p q A B : Nat} (hu : 2 ≤ u)
    (hb : F u = B*p) (ha : F p = A*q) (h : u ∣ q+1) :
    p ≤ 96*A^2*B^2 := by
  have hB := pos_factor (hb ▸ F_pos u : 0 < B*p)
  have hA := pos_factor (ha ▸ F_pos p : 0 < A*q)
  have he := expansion hb ha
  have hd : u ∣ D A B := by
    have r : u ∣ D A B + (B+2)*u := by
      refine dvd_cut (a:=u^2*(u^2+2*u+3+B)) ?_ ?_
      · rw [←he]; exact Nat.dvd_mul_left_of_dvd h _
      · rw [Nat.pow_two u]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left u (B+2))).mpr r
  obtain ⟨j,hj⟩ := hd
  rw [Nat.mul_comm] at hj
  have jp : 0 < j := pos_factor (a:=j) (b:=u) (by rw [←hj]; unfold D; omega)
  let w := 1 + (1+A)*B
  have jw : j*u = 1+B*w := by rw [← hj]; unfold D w; grind
  have jd : B ∣ F j := by
    have e : j^2*F u = B*(2*w+B*w^2+j*w)+F j := by
      calc
        _ = (j*u)^2+j*(j*u)+j^2 := by unfold F; grind
        _ = _ := by rw [jw]; unfold F; grind
    have z : B ∣ j^2*F u := by rw [hb]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    rw [e] at z
    exact dvd_cut z (Nat.dvd_mul_right _ _)
  have b3 := Nat.le_trans (Nat.le_of_dvd (F_pos j) jd) (F_three jp)
  have ju : j*u ≤ 4*A*B^2 := by
    rw [←hj]
    have b2 : B ≤ B^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right B hB
    have a2 : B^2 ≤ A*B^2 := by simpa using Nat.mul_le_mul_right (B^2) hA
    unfold D; rw [Nat.add_mul 1 A, Nat.one_mul, Nat.mul_assoc 4]; omega
  have z : B*u^2 ≤ 48*A^2*B^4 := by
    calc
      _ ≤ 3*j^2*u^2 := Nat.mul_le_mul_right _ b3
      _ = 3*(j*u)^2 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ 3*(4*A*B^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ju 2)
      _ = _ := by grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hB : 0 < B^2)
  calc
    B^2*p = B*F u := by rw [hb,Nat.pow_two]; ac_rfl
    _ ≤ B*(2*u^2) := Nat.mul_le_mul_left _ (F_upper hu)
    _ = 2*(B*u^2) := by ac_rfl
    _ ≤ 2*(48*A^2*B^4) := Nat.mul_le_mul_left _ z
    _ = _ := by grind

/-- All three inequalities (6.5) with denominators cleared, raised respectively
to powers 2, 4 and 4. No real rounding is involved. -/
theorem short_return_estimates {u p q A B : Nat} (hu : 2 ≤ u)
    (hb : F u = B*p) (ha : F p = A*q) (h : u ∣ q+1) :
    p ≤ (10*A*B)^2 ∧ p^3 ≤ 5^4*A^2*u^4 ∧ p^5 ≤ 50^4*A^6*(B*u)^4 := by
  have r := short_return_bound hu hb ha h
  have r1 : p ≤ (10*A*B)^2 := by
    rw [Nat.mul_pow,Nat.mul_pow, Nat.mul_assoc (10^2)]
    rw [Nat.mul_assoc 96] at r
    omega
  have r2 : p^3 ≤ 5^4*A^2*u^4 := by
    calc
      _ = p*p^2 := by grind
      _ ≤ (96*A^2*B^2)*p^2 := Nat.mul_le_mul_right _ r
      _ = 96*A^2*(F u)^2 := by rw [hb]; grind
      _ ≤ 96*A^2*(2*u^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (F_upper hu) 2)
      _ = 384*(A^2*u^4) := by grind
      _ ≤ _ := by rw [Nat.mul_assoc (5^4)]; exact Nat.mul_le_mul_right _ (by decide)
  refine ⟨r1,r2,?_⟩
  calc
    _ = p^2*p^3 := by grind
    _ ≤ ((10*A*B)^2)^2*(5^4*A^2*u^4) := Nat.mul_le_mul (Nat.pow_le_pow_left r1 2) r2
    _ = _ := by grind

end OPN
