import OddPerfect.Enlarge

namespace OPN

/-- A finite product bound using integers only. -/
theorem packed {a : List Row} {B : Nat} (lo : Lower B a) (len : a.length < B) :
    (B-a.length)*S a ≤ B*N a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    rw [List.length_cons] at len ⊢
    have xb := lo _ List.mem_cons_self
    have xp : 0 < x.p := by omega
    have e := geo_id xp x.a
    let k := B-(a.length+1)
    have t : k*geo x.p x.a ≤ (k+1)*x.p^x.a := by
      have z := Nat.mul_le_mul_right (geo x.p x.a - x.p^x.a) (show k ≤ x.p-1 by unfold k;omega)
      rw [Nat.mul_sub,Nat.mul_sub] at z
      have b : (x.p-1)*x.p^x.a + x.p^x.a = x.p*x.p^x.a := by
        rw [←Nat.succ_mul,show (x.p-1).succ=x.p by omega]
      rw [Nat.add_mul,Nat.one_mul]
      omega
    change k*(geo x.p x.a*S a) ≤ B*(x.p^x.a*N a)
    calc
      _ = k*geo x.p x.a*S a := (Nat.mul_assoc _ _ _).symm
      _ ≤ (k+1)*x.p^x.a*S a := Nat.mul_le_mul_right _ t
      _ = x.p^x.a*((B-a.length)*S a) := by rw [show k+1 = B-a.length by unfold k;omega];ac_rfl
      _ ≤ x.p^x.a*(B*N a) := Nat.mul_le_mul_left _
        (ih (fun r hr => lo _ (List.mem_cons_of_mem _ hr)) (by omega))
      _ = _ := by ac_rfl

private theorem gap_upper {z : Nat} (h : 5 ≤ z) :
    z^2*(16*z) < (z+3)*((z-1)*(16*z-13)) := by
  have a : (z+3)*((z-1)*(16*z-13)) + 74*z = z^2*(16*z)+19*z^2+39 := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e,show 5+k-1 = 4+k by omega,show 16*(5+k)-13=67+16*k by omega]
    grind
  have b := Nat.mul_le_mul_right z h
  rw [←Nat.pow_two] at b
  omega

private theorem gap_impossible {z c O : Nat} {a : List Row} (hz : 5 ≤ z)
    (hc : 1 ≤ c) (ga : Good a) (ha : a ≠ []) (len : a.length ≤ 13) (lo : Lower (16*z) a)
    (odd : z%2=1) (even : 2 ∣ O)
    (eq : geo z c * S a * z = z^c * N a * O) : False := by
  have zp : 0 < z := by omega
  have np := Nat.mul_pos (Nat.pow_pos zp (n:=c)) (N_pos ga)
  have first : (z+1)*z^c ≤ z*geo z c := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    rw [hb,Nat.pow_succ,geo]
    calc
      _ = z*(z^b + z*z^b) := by grind
      _ ≤ z*(1 + z*geo z b) := by
        have v := geo_low z b
        have w := Nat.mul_le_mul_left z v
        have s := geo_id zp b
        have g : z*geo z b = (z-1)*geo z b + geo z b := by
          rw [← Nat.succ_mul,show (z-1).succ=z by omega]
        exact Nat.mul_le_mul_left _ (by omega)
  have l : z+1 < O := by
    apply Nat.lt_of_mul_lt_mul_left (a:=z^c*N a)
    calc
      _ = (z+1)*z^c*N a := by ac_rfl
      _ < (z+1)*z^c*S a := Nat.mul_lt_mul_of_pos_left (prod_gt ga ha) (Nat.mul_pos (by omega) (Nat.pow_pos zp))
      _ ≤ z*geo z c*S a := Nat.mul_le_mul_right _ first
      _ = _ := by rw [←eq];ac_rfl
  have far := Nat.le_trans (Nat.mul_le_mul_right (S a) (show 16*z-13 ≤ 16*z-a.length by omega))
    (packed lo (by omega))
  have u : O < z+3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(z-1)*(16*z-13))
    apply Nat.lt_of_mul_lt_mul_right (a:=z^c*N a)
    calc
      _ = z * (((z-1)*geo z c)*((16*z-13)*S a)) := by
        rw [show O*((z-1)*(16*z-13))*(z^c*N a) = ((z-1)*(16*z-13))*(z^c*N a*O) by ac_rfl,←eq]
        ac_rfl
      _ ≤ z*((z*z^c)*(16*z*N a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by have := geo_id zp c; omega) far)
      _ = z^2*(16*z)*(z^c*N a) := by rw [Nat.pow_two];ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right (gap_upper hz) np
  omega

/-- Section 6.1 before Lemma 6.2. If the rest of L is far from its smallest
prime z, an outside row supplies a different prime of L or S(T) contains z². -/
theorem separated_minimum {z c : Nat} {a b : List Row}
    (h : Perfect ((⟨z,c⟩::a)++b)) (hz : 5 ≤ z) (ha : a ≠ []) (hb : b ≠ [])
    (len : a.length ≤ 13) (lo : Lower (16*z) a) (even : 2 ∣ S (⟨z,c⟩::a)) :
    (∃ r ∈ a, r.p ∣ S b) ∨ z^2 ∣ S b := by
  by_cases ex : ∃ r ∈ a, r.p ∣ S b
  · exact .inl ex
  have gl : Good (⟨z,c⟩::a) := fun r hr => h.good _ (List.mem_append_left _ hr)
  have gp : Prime z := gl.head.1
  have gc : Nat.gcd (S b) (N a) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d ds dn
    have dp : 0 < d := by
      have hn := N_pos gl.tail
      by_cases e : d=0
      · rw [e,Nat.zero_dvd] at dn;omega
      omega
    by_cases d1 : d = 1
    · exact d1
    obtain ⟨r,rp,rd⟩ := exists_prime d (by omega)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp ((prime_in_rows rp gl.tail).mp (Nat.dvd_trans rd dn))
    exact False.elim (ex ⟨x,hx,eq.symm ▸ Nat.dvd_trans rd ds⟩)
  obtain ⟨ig,O,e,_,_⟩ := cut (a:=⟨z,c⟩::a) h (by simp) hb
  have g : Nat.gcd (S b) (N (⟨z,c⟩::a)) = Nat.gcd (S b) (z^c) := by
    change Nat.gcd (S b) (z^c*N a) = _
    rw [Nat.gcd_comm] at gc
    rw [Nat.mul_comm, Nat.gcd_comm, Nat.gcd_mul_right_left_of_gcd_eq_one gc, Nat.gcd_comm]
  rw [g] at ig e
  obtain ⟨k,hk⟩ := gp.power_divisor (Nat.gcd_dvd_right (S b) (z^c))
  rw [hk] at ig e
  by_cases big : 2 ≤ k
  · exact .inr (Nat.dvd_trans (Nat.pow_dvd_pow z big) (hk ▸ Nat.gcd_dvd_left (S b) (z^c)))
  have k1 : k=1 := by
    by_cases ke : k=0
    · rw [ke,Nat.pow_zero] at ig;omega
    omega
  rw [k1,Nat.pow_one] at e
  have eo : 2 ∣ O := by
    have u := Nat.dvd_mul_right_of_dvd even z
    rw [e] at u
    have n := N_odd gl
    have m := Nat.mod_eq_zero_of_dvd u
    rw [Nat.mul_mod,n,Nat.one_mul,Nat.mod_mod] at m
    exact Nat.dvd_of_mod_eq_zero m
  exact False.elim (gap_impossible hz gl.head.2.2.2 gl.tail ha len lo gl.head.2.2.1 eo e)

end OPN
