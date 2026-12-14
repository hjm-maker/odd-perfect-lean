import OddPerfect.SquareLocal

namespace OPN

/-- First two terms of 2 times a geometric sum around 1. -/
private theorem linear_terms (t a : Nat) : ∃ w,
    2*geo (1+t) a = 2*(a+1)+a*(a+1)*t+t^2*w := by
  induction a with
  | zero => exact ⟨0,by simp [geo]⟩
  | succ a ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨a*(a+1)+(1+t)*w,?_⟩
    rw [geo]
    calc
      _ = 2+(1+t)*(2*geo (1+t) a) := by grind
      _ = _ := by rw [hw];grind

private theorem no_lift_twice {x y : Nat} (hx : 3 ≤ x) (hy : y%x=1) :
    ¬x^2 ∣ geo y (x-1) := by
  intro d
  obtain ⟨k,hk⟩ : ∃ k, y = 1+x*k := ⟨y/x, by have := Nat.mod_add_div y x; omega⟩
  obtain ⟨w,hw⟩ := linear_terms (x*k) (x-1)
  rw [←hk, Nat.sub_add_cancel (by omega : 1 ≤ x)] at hw
  have dv := Nat.dvd_mul_left_of_dvd d 2
  rw [hw, Nat.add_assoc] at dv
  have dd : x^2 ∣ (x-1)*x*(x*k)+(x*k)^2*w := by
    refine ⟨(x-1)*k+k^2*w,?_⟩
    grind
  have t := (Nat.dvd_add_iff_left dd).mpr dv
  rw [Nat.pow_two] at t
  have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < x) t)
  omega

theorem geo_factor {y x m a : Nat} (hy : 1 < y) (hx : 0 < x) (hm : 0 < m)
    (eq : a+1=x*m) : geo y a = geo y (x-1) * geo (y^x) (m-1) := by
  have p : 1 ≤ y^x := Nat.pow_pos (by omega)
  have z : (y-1)*geo y (x-1) = y^x-1 := by
    have t := geo_id (show 1 ≤ y by omega) (x-1)
    rw [Nat.mul_comm y,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hx] at t
    omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < y-1)
  apply Nat.add_right_cancel (m:=1)
  rw [geo_id (by omega : 1 ≤ y),←Nat.mul_assoc,z,geo_id p,
    Nat.mul_comm y,←Nat.pow_succ,Nat.succ_eq_add_one,eq,Nat.pow_mul,
    Nat.mul_comm (y^x),←Nat.pow_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel hm]

/-- A lifting argument at an odd prime. -/
theorem lift_geo {x : Nat} (hpx : Prime x) (hx : 3 ≤ x) (j : Nat) :
    ∀ y a, 1 < y → y%x=1 → x^j ∣ geo y a → x^j ∣ a+1 := by
  induction j with
  | zero => intro y a _ _ _; exact Nat.one_dvd _
  | succ j ih =>
    intro y a hy h1 d
    have xp : 0 < x := by omega
    have xd := Nat.dvd_trans (show x ∣ x^(j+1) by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) d
    have q := Nat.mod_eq_zero_of_dvd xd
    rw [geo_mod hpx.1 h1] at q
    obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero q
    have mp := pos_factor (a:=m) (b:=x) (by rw [Nat.mul_comm,←hm]; omega)
    rw [geo_factor hy xp mp hm] at d
    have dv : x ∣ geo y (x-1) := Nat.dvd_of_mod_eq_zero (by
      rw [geo_mod hpx.1 h1, Nat.sub_add_cancel xp,Nat.mod_self])
    obtain ⟨k,ek⟩ := dv
    have nk : ¬x ∣ k := by
      intro z
      apply no_lift_twice hx h1
      rw [Nat.pow_two,ek];exact Nat.mul_dvd_mul_left _ z
    rw [ek,Nat.pow_succ,Nat.mul_comm (x^j),Nat.mul_assoc] at d
    have dr := cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hpx nk))
      (Nat.dvd_of_mul_dvd_mul_left xp d)
    have uy : 1 < y^x := by
      have e := Nat.pow_le_pow_right (by omega : 0 < y) xp
      rw [Nat.pow_one] at e;omega
    have uy1 : y^x%x = 1 := by rw [Nat.pow_mod,h1,Nat.one_pow,Nat.mod_eq_of_lt hpx.1]
    have v := ih _ _ uy uy1 dr
    rw [Nat.sub_add_cancel mp] at v
    rw [hm,Nat.pow_succ,Nat.mul_comm (x^j)];exact Nat.mul_dvd_mul_left _ v

theorem pow_div_of_geo {p a beta g : Nat} (hp : 0 < p)
    (hg : g ∣ geo p a) : g ∣ (p^beta)^(a+1)-1 := by
  rw [←Nat.pow_mul,Nat.mul_comm beta,Nat.pow_mul]
  cases beta with
  | zero => simp
  | succ b =>
    have z := geo_id hp a
    rw [Nat.mul_comm p,←Nat.pow_succ,Nat.succ_eq_add_one] at z
    have y := geo_id (Nat.pow_pos hp : 0 < p^(a+1)) b
    rw [Nat.mul_comm (p^(a+1)),←Nat.pow_succ] at y
    rw [←y,Nat.add_sub_cancel,show p^(a+1)-1 = (p-1)*geo p a by omega]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hg _) _

theorem unit_row_gcd {x c p a beta : Nat} (hx : Prime x) (hx3 : 3 ≤ x)
    (hp : 0 < p) (hs : geo x (c+1) = p^beta) :
    Nat.gcd (x^(c+1)) (geo p a) ≤ x*(a+1) := by
  obtain ⟨j,hj⟩ := hx.power_divisor (Nat.gcd_dvd_left (x^(c+1)) (geo p a))
  rw [hj]
  have gp : x^j ∣ geo p a := hj ▸ Nat.gcd_dvd_right (x^(c+1)) (geo p a)
  have d := pow_div_of_geo (beta:=beta) hp gp
  let y := geo x (c+1)
  have yp : 1 < y := by
    have v := Nat.mul_pos (by omega : 0 < x) (geo_pos x c)
    unfold y;rw [geo];omega
  have y1 : y%x = 1 := by unfold y;rw [geo,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx.1]
  have he : (p^beta)^(a+1)-1 = x*(geo x c * geo y a) := by
    have z := geo_id (by omega : 1 ≤ y) a
    rw [Nat.mul_comm y,←Nat.pow_succ] at z
    rw [←hs,←z,Nat.add_sub_cancel,show y-1=x*geo x c by unfold y; rw [geo];omega, Nat.mul_assoc]
  rw [he] at d
  cases j with
  | zero => exact Nat.mul_pos (by omega) (by omega)
  | succ j =>
    rw [Nat.pow_succ,Nat.mul_comm (x^j)] at d ⊢
    have r := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < x) d
    have co : Nat.gcd x (geo x c) = 1 := by cases c <;> simp [geo]
    have v := lift_geo hx hx3 j y a yp y1 (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one co) r)
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) v)

end OPN
