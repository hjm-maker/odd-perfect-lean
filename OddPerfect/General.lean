import OddPerfect.GeneralLocal
import OddPerfect.Divisors

namespace OPN

theorem succ_power (a : Nat) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ];omega

/-- One elementary estimate replaces separate bookkeeping for prime divisors
of a+1. Charge a factor 2^(3 a β) to each row, where the β's sum to a. -/
private theorem local_charge {p a beta d : Nat} {r : Row} (ro : r.ok)
    (po : p%2=1) (ha : 2 ≤ a) (eq : sumRow r = p^beta*d) :
    Nat.gcd (value r) (geo p a)^2 ≤ value r * (2^(3*a*beta)*d^(a*(a+1))) := by
  obtain ⟨x,c⟩ := r
  obtain ⟨hx,x3,xo,cp⟩ := ro
  change 3 ≤ x at x3
  change x%2=1 at xo
  change 1 ≤ c at cp
  change geo x c = p^beta*d at eq
  change Nat.gcd (x^c) (geo p a)^2 ≤ x^c * _
  have xp : 0 < x := by omega
  have pp : 0 < p := by omega
  have dp := pos_factor (a:=d) (b:=p^beta) (by rw [Nat.mul_comm,←eq];exact geo_pos _ _)
  have low := Nat.gcd_le_left (geo p a) (Nat.pow_pos xp (n:=c))
  by_cases be : beta=0
  · rw [be,Nat.pow_zero,Nat.one_mul] at eq
    rw [be,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_two]
    have v := geo_low x c
    have w := Nat.pow_le_pow_right dp (show 1 ≤ a*(a+1) from Nat.mul_pos (by omega) (by omega))
    rw [Nat.pow_one] at w
    exact Nat.mul_le_mul low (by omega)
  by_cases de : d=1
  · rw [de,Nat.mul_one] at eq
    rw [de,Nat.one_pow,Nat.mul_one]
    have c2 : 2 ≤ c := by
      by_cases ce : c = 1
      · rw [ce,geo,geo,Nat.mul_one] at eq
        have z : (1+x)%2=1 := by rw [eq,Nat.pow_mod,po,Nat.one_pow]
        omega
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    have u := unit_row_gcd (a:=a) (x:=x) hx x3 pp eq
    have ab : 2*a ≤ 3*a*beta := by
      have := Nat.mul_le_mul_left (3*a) (show 1 ≤ beta by omega)
      omega
    calc
      _ ≤ (x*(a+1))^2 := Nat.pow_le_pow_left u _
      _ = x^2*(a+1)^2 := Nat.mul_pow _ _ _
      _ ≤ x^k.succ*(2^a)^2 := Nat.mul_le_mul (Nat.pow_le_pow_right xp c2)
        (Nat.pow_le_pow_left (succ_power a) _)
      _ ≤ _ := by
        rw [←Nat.pow_mul,Nat.mul_comm a 2]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ab)
  · have m : a ≤ 3*a*beta := by
      have := Nat.mul_le_mul_left (3*a) (show 1 ≤ beta by omega)
      omega
    rw [Nat.pow_two]
    exact Nat.mul_le_mul low (Nat.le_trans (row_nonunit hx x3 pp ha eq (by omega))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m)))

private theorem accumulate {p a : Nat} (hp : Prime p) (po : p%2=1) (ha : 2 ≤ a)
    {l : List Row} (good : Good l) {b D : Nat} (eq : S l = p^b*D) :
    Nat.gcd (N l) (geo p a)^2 ≤ N l * (2^(3*a*b)*D^(a*(a+1))) := by
  have pp : 0 < p := by omega
  have dp := pos_factor (a:=D) (b:=p^b) (by
    rw [Nat.mul_comm,←eq];exact Nat.lt_of_lt_of_le (N_pos good) (prod_low _))
  induction l generalizing b D with
  | nil =>
    simp only [N,prod,Nat.gcd_one_left,Nat.one_pow,Nat.one_mul]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos dp)
  | cons r l ih =>
    change sumRow r * S l = p^b*D at eq
    obtain ⟨beta,hb⟩ := hp.power_divisor (Nat.gcd_dvd_left (p^b) (sumRow r))
    have bg : p^beta ∣ p^b := hb ▸ Nat.gcd_dvd_left (p^b) (sumRow r)
    obtain ⟨d,hd⟩ : p^beta ∣ sumRow r := hb ▸ Nat.gcd_dvd_right (p^b) (sumRow r)
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ((Nat.pow_dvd_pow_iff_le_right hp.1).mp bg)
    have s : p^b ∣ sumRow r*S l := ⟨D,eq⟩
    rw [←Nat.dvd_gcd_mul_iff_dvd_mul,hb,hz,Nat.pow_add] at s
    obtain ⟨w,hw⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos pp) s
    have wp := pos_factor (a:=w) (b:=p^z) (by
      rw [Nat.mul_comm,←hw];exact Nat.lt_of_lt_of_le (N_pos good.tail) (prod_low _))
    have de : D = d*w := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pp (n:=b))
      rw [←eq,hd,hw,hz,Nat.pow_add]
      ac_rfl
    have g := Nat.gcd_mul_left_dvd_mul_gcd (geo p a) (value r) (N l)
    have x := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (m:=value r) (Nat.ne_of_gt (geo_pos p a)))
    have y := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (m:=N l) (Nat.ne_of_gt (geo_pos p a)))
    change Nat.gcd (value r*N l) (geo p a)^2 ≤ value r*N l * _
    calc
      _ ≤ (Nat.gcd (value r) (geo p a) * Nat.gcd (N l) (geo p a))^2 :=
        Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos x y) g) _
      _ = _ := Nat.mul_pow _ _ _
      _ ≤ (value r*(2^(3*a*beta)*d^(a*(a+1))))*(N l*(2^(3*a*z)*w^(a*(a+1)))) :=
        Nat.mul_le_mul (local_charge good.head po ha hd) (ih good.tail hw wp)
      _ = _ := by rw [de,hz,Nat.mul_add (3*a),Nat.pow_add,Nat.mul_pow]; ac_rfl

private theorem finish_general {X Y Z D n a : Nat} (xp : 0 < X) (lt : X < Y)
    (nval : n = X*Z) (eq : Y*D=2*Z)
    (charge : Nat.gcd Z Y ^2 ≤ Z*(2^(3*a*a)*D^(a*(a+1)))) :
    let m := a*(a+1)+1
    X^(2*m+1) < (16*n)^m := by
  let m := a*(a+1)+1
  let C := 2^(3*a*a)
  have yp : 0 < Y := by omega
  have h : Y ∣ 2*Nat.gcd Z Y := by
    rw [Nat.gcd_comm,Nat.dvd_mul_gcd_iff_dvd_mul,←eq]
    exact Nat.dvd_mul_right _ _
  have y2 := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2)
    (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (Nat.ne_of_gt yp)))) h
  have xx : X < 2*C*D^m := by
    apply Nat.lt_of_lt_of_le lt
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) yp)
    calc
      _ = 2*Y^2 := by rw [Nat.pow_two]; ac_rfl
      _ ≤ 2*(2*Nat.gcd Z Y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y2 _)
      _ = 8*(Nat.gcd Z Y)^2 := by rw [Nat.mul_pow,←Nat.mul_assoc]
      _ ≤ 8*(Z*(C*D^(a*(a+1)))) := Nat.mul_le_mul_left _ charge
      _ = 4*(2*Z)*(C*D^(a*(a+1))) := by rw [←Nat.mul_assoc 8,←Nat.mul_assoc 4]
      _ = _ := by rw [←eq,show D^m=D^(a*(a+1))*D by exact Nat.pow_succ _ _,
        show 4=2*2 by decide];ac_rfl
  have x2 : D*X^2 ≤ 2*n := by
    calc
      _ = X*(X*D) := by rw [Nat.pow_two];ac_rfl
      _ ≤ X*(Y*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt lt))
      _ = _ := by rw [eq,nval]; ac_rfl
  have z : 2*C*2^m ≤ 16^m := by
    change 2^1*2^(3*a*a)*2^m ≤ (2^4)^m
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold m
    rw [Nat.mul_add a, Nat.mul_one, Nat.mul_assoc 3]
    omega
  change X^(2*m+1) < (16*n)^m
  calc
    _ = X*(X^2)^m := by rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]
    _ < (2*C*D^m)*(X^2)^m := Nat.mul_lt_mul_of_pos_right xx (Nat.pow_pos (Nat.pow_pos xp))
    _ = 2*C*(D*X^2)^m := by rw [Nat.mul_pow,Nat.mul_assoc (2*C)]
    _ ≤ 2*C*(2*n)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x2 _)
    _ ≤ (16*n)^m := by rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ z

/-- Theorem 5.1, first inequality for every positive exponent. -/
theorem fixed_exponent {l : List Row} (h : Perfect l) {p a : Nat} (hr : (⟨p,a⟩ : Row) ∈ l) :
    let m := a*(a+1)+1
    (p^a)^(2*m+1) < (16*N l)^m := by
  have ok := h.good _ hr
  have ap : 1 ≤ a := ok.2.2.2
  have pp : 3 ≤ p := ok.2.1
  by_cases a1 : a=1
  · subst a
    have b := linear_component h hr
    change (p^1)^7 < (16*N l)^3
    rw [Nat.pow_one]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < p) (by decide : 7 < 3*3))
      (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left b 3)
  have ha : 2 ≤ a := by omega
  let v := l.erase (⟨p,a⟩ : Row)
  have perm : l.Perm (⟨p,a⟩::v) := List.perm_cons_erase hr
  have hv := h.perm perm
  have f : geo p a*S v = 2*(p^a*N v) := hv.balance
  have xp : 0 < p^a := Nat.pow_pos (by omega)
  have dv : p^a ∣ S v := by
    apply cancel_left (geo_coprime p a)
    rw [f];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  obtain ⟨D,hd⟩ := dv
  have eq : geo p a*D = 2*N v := by
    apply Nat.eq_of_mul_eq_mul_left xp
    calc
      _ = geo p a*S v := by rw [hd];ac_rfl
      _ = _ := by rw [f];ac_rfl
  exact finish_general xp (geo_gt ap) (prod_perm value perm) eq
    (accumulate ok.1 ok.2.2.1 ha hv.good.tail hd)

end OPN
