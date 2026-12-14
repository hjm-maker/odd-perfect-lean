import OddPerfect.Lifting

namespace OPN

private theorem neg_pow {y k : Nat} (hk : k ∣ y+1) (n : Nat) :
    (n%2=0 → y^n%k=1%k) ∧ (n%2=1 → k ∣ y^n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro e
      have a := ih.2 (by omega)
      apply Nat.mod_eq_mod_iff.mpr
      obtain ⟨r,hr⟩ := hk
      obtain ⟨s,hs⟩ := a
      refine ⟨r,s*y,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm r,←hr,show s*y*k = k*s*y by ac_rfl,←hs]
      grind
    · intro e
      have a := ih.1 (by omega)
      rw [Nat.dvd_iff_mod_eq_zero,Nat.pow_succ,Nat.add_mod,Nat.mul_mod,a,←Nat.mul_mod,
        Nat.one_mul,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hk

private theorem alt_size {g z n : Nat} (hz : 2 ≤ z)
    (h : (n+1)%2=0 → z^(n+1)%g=1%g) (t : (n+1)%2=1 → g ∣ z^(n+1)+1) :
    g ≤ (z+1)^(n+1) ∧ (Nat.gcd g (z+1) = 1 → g ≤ z^n) := by
  have zp := Nat.pow_pos (by omega : 0 < z) (n:=n)
  have less := Nat.pow_lt_pow_left (show z < z+1 by omega) (show n+1 ≠ 0 by omega)
  have more : z^(n+1)+1 ≤ (z+1)*z^n := by rw [Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.mul_comm z];omega
  have e := neg_pow (Nat.dvd_refl (z+1)) (n+1)
  have get : ∃ w, 0 < w ∧ w ≤ z^(n+1)+1 ∧ g ∣ w ∧ z+1 ∣ w := by
    by_cases even : (n+1)%2=0
    · have p := Nat.pow_lt_pow_left (show 1 < z by omega) (show n+1 ≠ 0 by omega)
      rw [Nat.one_pow] at p
      have sub : ∀ m : Nat, z^(n+1)%m = 1%m → m ∣ z^(n+1)-1 := by
        intro m eq
        have s := Nat.mod_add_div (z^(n+1)) m
        have s1 := Nat.mod_add_div 1 m
        rw [eq] at s
        rw [show z^(n+1)-1 = m*(z^(n+1)/m)-m*(1/m) by omega]
        exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
      exact ⟨z^(n+1)-1, by omega, by omega, sub _ (h even), sub _ (e.1 even)⟩
    exact ⟨z^(n+1)+1, by omega,Nat.le_refl _,t (by omega),e.2 (by omega)⟩
  obtain ⟨w,wp,wl,gw,zw⟩ := get
  refine ⟨Nat.le_trans (Nat.le_of_dvd wp gw) (by omega),?_⟩
  intro cop
  obtain ⟨u,eq⟩ := zw
  rw [eq] at gw wl wp
  have d := cancel_left cop gw
  exact Nat.le_trans (Nat.le_of_dvd (pos_factor (a:=u) (b:=z+1) (by rw [Nat.mul_comm];exact wp)) d)
    (Nat.le_of_mul_le_mul_left (Nat.le_trans wl more) (by omega))

theorem pos_power_mod {g p a beta : Nat} (hp : 0 < p) (d : g ∣ geo p a) :
    (p^beta)^(a+1)%g = 1%g := by
  have r := pow_div_of_geo (beta:=beta) hp d
  have u := Nat.pow_pos (Nat.pow_pos hp : 0 < p^beta) (n:=a+1)
  obtain ⟨k,hk⟩ := r
  rw [show (p^beta)^(a+1) = 1+g*k by omega, Nat.add_mul_mod_self_left]

private theorem mod_transfer {x c p a beta d g : Nat} (hp : 0 < p)
    (hs : geo x c = p^beta*d) (dg : g ∣ geo p a) (b : Nat) :
    (b*geo x c)^(a+1)%g = (b*d)^(a+1)%g := by
  rw [hs,show b*(p^beta*d)=p^beta*(b*d) by ac_rfl, Nat.mul_pow (p^beta),Nat.mul_mod,
    pos_power_mod hp dg,←Nat.mul_mod,Nat.one_mul]

private theorem x_bound {x c p a beta d : Nat} (hx : Prime x) (hp : 0 < p) (ha : 2 ≤ a)
    (hs : geo x c = p^beta*d) (xd : x ∣ geo p a) (dp : 2 ≤ d) : x ≤ 2*d^a := by
  have v := mod_transfer hp hs xd 1
  have hx1 := hx.1
  have m : geo x c % x = 1 := by
    cases c with
    | zero => exact Nat.mod_eq_of_lt hx1
    | succ c => rw [geo,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx1]
  rw [Nat.one_mul,Nat.one_mul,Nat.pow_mod,m,Nat.one_pow] at v
  have f := geo_id (by omega : 1 ≤ d) a
  rw [Nat.mul_comm d, ← Nat.pow_succ,Nat.succ_eq_add_one] at f
  rw [←f,Nat.add_mod] at v
  have q : x ∣ (d-1)*geo d a := by
    have r := Nat.mod_add_div ((d-1)*geo d a+1) x
    have t : ((d-1)*geo d a+1)%x = 1 := by rw [Nat.add_mod,←v,Nat.mod_eq_of_lt hx1]
    rw [t] at r
    exact ⟨_,show (d-1)*geo d a = x*(((d-1)*geo d a+1)/x) by omega⟩
  rcases hx.split q with b|b
  · have r := Nat.le_of_dvd (show 0 < d-1 by omega) b
    have s := Nat.pow_le_pow_right (by omega : 0 < d) (show 1 ≤ a by omega)
    rw [Nat.pow_one] at s
    omega
  exact Nat.le_trans (Nat.le_of_dvd (geo_pos d a) b) (Nat.le_of_lt (geo_upper dp _))

theorem row_nonunit {x c p a beta d : Nat} (hx : Prime x) (hx3 : 3 ≤ x)
    (hp : 0 < p) (ha : 2 ≤ a) (hs : geo x c = p^beta*d) (dp : 2 ≤ d) :
    Nat.gcd (x^c) (geo p a) ≤ 2^a * d^(a*(a+1)) := by
  let g := Nat.gcd (x^c) (geo p a)
  have gx : g ∣ x^c := Nat.gcd_dvd_left _ _
  have gs : g ∣ geo p a := Nat.gcd_dvd_right _ _
  obtain ⟨j,gj⟩ := hx.power_divisor gx
  by_cases small : j=0
  · change g ≤ _
    rw [gj,small,Nat.pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have xd : x ∣ geo p a := by
    rw [gj] at gs
    exact Nat.dvd_trans (show x ∣ x^j by simpa using Nat.pow_dvd_pow x (show 1 ≤ j by omega)) gs
  let z := (x-1)*d
  have zp : 2 ≤ z := by have := Nat.mul_le_mul (show 2 ≤ x-1 by omega) dp; unfold z;omega
  have t := geo_id (show 1 ≤ x by omega) c
  have y : g ∣ (x-1)*geo x c+1 := by rw [t];exact Nat.dvd_mul_left_of_dvd gx _
  have l := neg_pow y (a+1)
  have v := mod_transfer hp hs gs (x-1)
  have b : (a+1)%2=0 → z^(a+1)%g=1%g := fun e => v.symm.trans (l.1 e)
  have r : (a+1)%2=1 → g ∣ z^(a+1)+1 := by
    intro e
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←v,←Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (l.2 e)
  obtain ⟨k1,k2⟩ := alt_size zp b r
  by_cases c1 : x ∣ z+1
  · have xs : x ≤ d := by
      have eq : z+1+(d-1) = x*d := by unfold z; rw [Nat.sub_mul,Nat.one_mul];have := Nat.mul_le_mul_right d hx3;omega
      have ff : x ∣ d-1 := dvd_cut (by rw [eq]; exact Nat.dvd_mul_right _ _) c1
      have := Nat.le_of_dvd (by omega : 0 < d-1) ff;omega
    have zl : z+1 ≤ d^2 := by
      have e := Nat.mul_le_mul_right d hx3
      have f := Nat.mul_le_mul_right d xs
      unfold z; rw [Nat.sub_mul,Nat.one_mul,Nat.pow_two];omega
    calc
      _ ≤ (z+1)^(a+1) := k1
      _ ≤ (d^2)^(a+1) := Nat.pow_le_pow_left zl _
      _ ≤ (d^a)^(a+1) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) ha) _
      _ ≤ _ := by rw [←Nat.pow_mul];simpa using Nat.mul_le_mul_right (d^(a*(a+1))) (Nat.pow_pos (by decide : 0 < 2) (n:=a))
  · have co : Nat.gcd g (z+1)=1 := by rw [gj];exact Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx c1)
    have xl := x_bound hx hp ha hs xd dp
    calc
      _ ≤ z^a := k2 co
      _ ≤ (2*d^a*d)^a := Nat.pow_le_pow_left (Nat.mul_le_mul_right d (by omega)) _
      _ = _ := by rw [Nat.mul_assoc,← Nat.pow_succ,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (a+1)]

end OPN
