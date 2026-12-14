import OddPerfect.Rows

namespace OPN

theorem geo_split (x b c : Nat) :
    geo x (b+1+c) = geo x b + x^(b+1)*geo x c := by
  induction b with
  | zero =>
    rw [show 0+1+c = c+1 by omega, geo, geo, Nat.pow_one]
  | succ b ih =>
    rw [show b+1+1+c = b+1+c+1 by omega, geo, ih, geo, Nat.pow_succ x (b+1)]
    grind

/-- If p divides a row at x, the part of x^c shared with p+1
is at most twice the cofactor. This includes the case b=0. -/
theorem linear_cofactor {p x c d : Nat} (hx : Prime x) (hx3 : 3 ≤ x)
    (h : geo x c = p*d) : Nat.gcd (x^c) (p+1) ≤ 2*d := by
  have dp : 0 < d := pos_factor (a:=d) (b:=p) (by rw [Nat.mul_comm,←h]; exact geo_pos _ _)
  obtain ⟨b,hb⟩ := hx.power_divisor (Nat.gcd_dvd_left (x^c) (p+1))
  rw [hb]
  cases b with
  | zero => rw [Nat.pow_zero]; omega
  | succ b =>
    have bc := (Nat.pow_dvd_pow_iff_le_right hx.1).mp (hb ▸ Nat.gcd_dvd_left (x^c) (p+1) :
      x^(b+1) ∣ x^c)
    have div : x^(b+1) ∣ p+1 := hb ▸ Nat.gcd_dvd_right (x^c) (p+1)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le bc
    have v := Nat.dvd_mul_right_of_dvd div d
    rw [Nat.add_mul,Nat.one_mul,←h,hm,geo_split,
        Nat.add_comm (geo x b), Nat.add_assoc] at v
    have a := dvd_cut v (Nat.dvd_mul_right _ _)
    have l := Nat.le_of_dvd (by omega : 0 < geo x b+d) a
    have s := geo_id (by omega : 1 ≤ x) b
    rw [Nat.mul_comm x (x^b), ← Nat.pow_succ, Nat.succ_eq_add_one] at s
    change x^(b+1) ≤ 2*d
    have := Nat.mul_le_mul_right (geo x b) (show 2 ≤ x-1 by omega)
    omega

/-- Remove the row and its supplier and use the balance to bound the rest. -/
theorem linear_rest {p x c d T U : Nat}
    (hp : 0 < p) (hx : Prime x) (hx3 : 3 ≤ x)
    (h : geo x c = p*d) (tpos : 0 < T) (bal : (p+1)*(geo x c*T) = 2*(p*(x^c*U))) :
    p ≤ 2*x^c ∧ p ≤ 8*U := by
  have u := geo_upper (by omega : 2 ≤ x) c
  have p1 := Nat.le_of_dvd (geo_pos x c) (show p ∣ geo x c from ⟨d,h⟩)
  have t : T ≤ 2*U := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp (Nat.pow_pos (by omega : 0 < x) : 0 < x^c))
    calc
      _ = p*(x^c*T) := by ac_rfl
      _ ≤ (p+1)*(geo x c*T) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (geo_low x c))
      _ = _ := by rw [bal]; ac_rfl
  have div : x^c ∣ geo x c*((p+1)*T) := by
    rw [show geo x c*((p+1)*T) = (p+1)*(geo x c*T) by ac_rfl,bal]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul,geo_coprime,Nat.one_mul,
      ←Nat.dvd_gcd_mul_iff_dvd_mul] at div
  let g := Nat.gcd (x^c) (p+1)
  have gp : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
  have b : x^c ≤ g*T :=
    Nat.le_of_dvd (Nat.mul_pos gp tpos) div
  have hc : g ≤ 2*d := linear_cofactor hx hx3 h
  have pd : p*d < 2*x^c := h ▸ u
  have q : p ≤ 4*T := by
    apply Nat.le_of_mul_le_mul_right _ gp
    calc
      _ ≤ p*(2*d) := Nat.mul_le_mul_left _ hc
      _ = 2*(p*d) := by ac_rfl
      _ ≤ 4*(g*T) := by omega
      _ = _ := by ac_rfl
  exact ⟨by omega, by omega⟩

/-- The a=1 claim of Theorem 5.1. Only the hypotheses in §1.1 are required. -/
theorem linear_component {l : List Row} (h : Perfect l) {p : Nat} (hm : (⟨p,1⟩ : Row) ∈ l) :
    p^3 ≤ 16*N l := by
  let t := l.erase (⟨p,1⟩ : Row)
  have e : l.Perm (⟨p,1⟩::t) := List.perm_cons_erase hm
  have h1 := h.perm e
  have hp : Prime p := h1.good.head.1
  have pp : 0 < p := Nat.lt_trans (by decide) hp.1
  have h2 := h1.balance
  change geo p 1 * S t = 2*(p^1*N t) at h2
  simp only [geo, Nat.mul_one, Nat.pow_one, Nat.add_comm 1 p] at h2
  have dp : p ∣ (p+1)*S t := by rw [h2]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have d : p ∣ S t := by
    rcases hp.split dp with div|div
    · have := Nat.eq_one_of_dvd_one (dvd_cut div (Nat.dvd_refl _))
      have := hp.1; omega
    exact div
  obtain ⟨r,hr,k,eq⟩ := row_supplier hp d
  let v := t.erase r
  have et : t.Perm (r::v) := List.perm_cons_erase hr
  have ok := h1.good.tail r hr
  have a : S t = geo r.p r.a * S v := prod_perm sumRow et
  have b : N t = r.p^r.a * N v := prod_perm value et
  rw [a,b] at h2
  have vt : 0 < S v := Nat.lt_of_lt_of_le (N_pos (h1.perm (et.cons _)).good.tail.tail) (prod_low v)
  obtain ⟨lb,ub⟩ := linear_rest pp ok.1 ok.2.1 eq vt h2
  have nl : N l = p*N t := by
    unfold N
    rw [prod_perm value e,prod]
    simp [value]
  calc
    _ = p*(p*p) := by grind
    _ ≤ p*((2*r.p^r.a)*(8*N v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul lb ub)
    _ = _ := by rw [nl,b]; grind

end OPN
