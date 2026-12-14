import OddPerfect.Costs

namespace OPN

private theorem near_cost {a t z k b C x i} (h : Frame a (x::t) z)
    (g : Growth k b C) (len : a.length+1 ≤ k) (hi : i ≤ 15) (ib : i ≤ b+4)
    (xa : x.a=2) (xl : z ≤ 16*x.p) (big : 2^14 < z) :
    z^i ≤ 2^(C+40)*W (x::t)^2 := by
  let m := min z x.p
  have d : z ≤ 16*m := by unfold m;omega
  have mp : 32 ≤ m := by omega
  have p := g h.move len
  have s : m^8 ≤ weight x^2 := by
    rw [weight,xa,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.min_le_right _ _) 8
  change z^i ≤ 2^(C+40)*(weight x*W t)^2
  calc
    _ ≤ ((2^4)*m)^i := Nat.pow_le_pow_left d _
    _ = 2^(4*i)*m^i := by rw [Nat.mul_pow,←Nat.pow_mul]
    _ ≤ 2^60*m^i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^40*(32^4*m^i) := by rw [←Nat.mul_assoc]
    _ ≤ 2^40*(m^4*m^i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mp 4))
    _ ≤ 2^40*(m^b*m^8) := by
      rw [←Nat.pow_add,←Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ 2^40*((2^C*W t^2)*weight x^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul p s)
    _ = _ := by rw [Nat.pow_add,Nat.mul_pow];ac_rfl

private theorem two_squares {a t z k b C x y i} (h : Frame a (x::y::t) z)
    (g : Growth k b C) (len : a.length+2 ≤ k) (hi : i ≤ 15) (ib : 2*i=16+b)
    (xa : x.a=2) (ya : y.a=2) (xs : z ≤ 2*x.p^2) (ys : z ≤ 2*y.p^2) :
    z^i ≤ 2^(C+40)*W (x::y::t)^2 := by
  let m := min (min z x.p) y.p
  have d : z ≤ 2*m^2 := by
    have zz : z ≤ 2*z^2 := by
      by_cases a0 : z=0
      · omega
      have h1 : z ≤ z^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 1 ≤ 2)
      omega
    unfold m
    simp only [Nat.min_def]
    split <;> split <;> omega
  have lx : m^8 ≤ weight x^2 := by
    rw [weight,xa,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (by unfold m;omega) 8
  have ly : m^8 ≤ weight y^2 := by
    rw [weight,ya,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (by unfold m;omega) 8
  have p := g h.move.move len
  change z^i ≤ 2^(C+40)*(weight x*(weight y*W t))^2
  calc
    _ ≤ (2*m^2)^i := Nat.pow_le_pow_left d _
    _ = 2^i*(m^8*m^8*m^b) := by
      rw [Nat.mul_pow,←Nat.pow_mul,ib,←Nat.pow_add,←Nat.pow_add]
    _ ≤ 2^40*(weight x^2*weight y^2*(2^C*W t^2)) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.mul_le_mul (Nat.mul_le_mul lx ly) p)
    _ = _ := by rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow]; ac_rfl

private theorem higher_cost {x : Row} {z r i C : Nat} (g : x.ok)
    (hi : i ≤ 15) (hc : 15 ≤ C) (zp : 0 < z) (sz : z ≤ r) (d : r ∣ sumRow x)
    (a : 4 ≤ x.a) : z^i ≤ 2^C*weight x^2 := by
  have e := weight_cost (j:=15) g d (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_right zp hi) (Nat.le_trans (Nat.pow_le_pow_left sz 15)
    (Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))))

set_option maxHeartbeats 400000 in
/-- Induction step of Lemma 6.2. b,i are four times the exponents of
Table 6.1 and C,D are four times the corresponding binary losses. -/
theorem growth_step {k b C i D : Nat} (g : Growth (k+3) b C)
    (hk : k ≤ 13) (hb : 8 ≤ b) (hb' : b ≤ 14) (ib : 2*i=16+b)
    (cost : C+40 ≤ D) (small : 24+14*(i-8) ≤ D) : Growth k i D := by
  intro a t z h len
  have hi : i ≤ 15 := by omega
  by_cases sm : z ≤ 2^14
  · have e := growth0 k h len
    calc
      _ = z^(i-8)*z^8 := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : 8 ≤ i)]
      _ ≤ (2^14)^(i-8)*(2^24*W t^2) := Nat.mul_le_mul (Nat.pow_le_pow_left sm _) e
      _ = 2^(24+14*(i-8))*W t^2 := by rw [←Nat.pow_mul,Nat.pow_add];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)
  have zp : 0 < z := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost))
  obtain ⟨x,hx,r,hr,rd⟩ := incoming_row h.perfect h.nonempty (h.outside (by omega))
  let u := t.erase x
  have p : t.Perm (x::u) := List.perm_cons_erase hx
  have f := h.perm p
  rw [show W t = W (x::u) from prod_perm _ p]
  have rlo := h.low _ hr
  have xe := f.ordinary _ List.mem_cons_self
  have xp := f.good.head.2.2.2
  by_cases xa : x.a=2
  case neg =>
    exact Nat.le_trans (higher_cost f.good.head hi (by omega) zp rlo rd (by omega))
      (Nat.mul_le_mul_left _ (W_take f))
  have xs := Nat.le_trans rlo (supply_size f.good.head rd)
  rw [xa] at xs
  by_cases xl : z ≤ 16*x.p
  · exact near_cost f g (by omega) hi (by omega) xa xl (by omega)
  have big : 5 ≤ x.p := by
    by_cases m : x.p ≤ 4
    · have := Nat.pow_le_pow_left m 2;omega
    omega
  have m : Frame (x::a) u x.p := by
    have v := f.move
    rw [Nat.min_eq_right (by omega : x.p ≤ z)] at v
    exact v
  have ll : Lower (16*x.p) a := fun w hw => Nat.le_trans (by omega : 16*x.p ≤ z) (h.low _ hw)
  have cases : (∃ w ∈ a, w.p ∣ S u) ∨ x.p^2 ∣ S u := by
    cases x
    exact separated_minimum m.perfect big h.nonempty (m.outside (by omega))
      (by omega) ll m.special
  rcases cases with ⟨w,hw,dw⟩|d
  · have wp := (h.perfect.good _ (List.mem_append_left _ hw)).1
    obtain ⟨y,my,dy⟩ := row_supplier wp dw
    have wz := h.low _ hw
    let l := u.erase y
    have pl : u.Perm (y::l) := List.perm_cons_erase my
    have v := f.perm (pl.cons x)
    rw [show W (x::u) = W (x::y::l) from prod_perm _ (pl.cons _)]
    have ye := v.move.ordinary _ List.mem_cons_self
    have yp := v.good.tail.head.2.2.2
    by_cases ya : y.a=2
    · have ys := Nat.le_trans wz (supply_size v.good.tail.head dy)
      rw [ya] at ys
      exact two_squares v g (by omega) hi ib xa ya xs ys
    exact Nat.le_trans (higher_cost v.good.tail.head hi (by omega) zp wz dy (by omega))
      (Nat.mul_le_mul_left _ (Nat.le_trans (W_take v.move) (W_skip v)))
  · have c := two_copy_cost m g (by simp;omega) hb' f.good.head.1 d
    change z^i ≤ 2^(C+40)*(weight x*W u)^2
    calc
      _ ≤ (2*x.p^2)^i := Nat.pow_le_pow_left xs i
      _ = 2^i*(x.p^8*x.p^(b+8)) := by
        rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_add,show 2*i=8+(b+8) by omega]
      _ ≤ 2^i*(x.p^8*(2^(C+22)*W u^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
      _ = 2^(i+(C+22))*(weight x*W u)^2 := by
        rw [Nat.mul_pow,show weight x^2 = x.p^8 by rw [weight,xa,←Nat.pow_mul],Nat.pow_add 2 i,
          Nat.mul_assoc (2^i),Nat.mul_left_comm (x.p^8)]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem growth1 : Growth 13 12 80 :=
  growth_step (growth0 _) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem growth2 : Growth 10 14 120 :=
  growth_step growth1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem growth3 : Growth 7 15 160 :=
  growth_step growth2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end OPN
