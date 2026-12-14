import OddPerfect.ReturnPair
import OddPerfect.Mixed

namespace OPN

set_option exponentiation.threshold 8000

def PairCost (p u z w : Nat) : Prop :=
  z^4*u^10 ≤ 2^230*w^2 ∨ z^16*p^23 ≤ 2^920*w^8

private theorem square_donors {a l x u p z w b} (h : Frame (x::a) l (min b x.p))
    (ha : a ≠ []) (len : a.length ≤ 5) (lo : Lower b a) (bp : 0 < b)
    (ux : u ≤ 2*x.p^2) (pb : p ≤ 4*b^2)
    (cost : z^4*W l^2 ≤ 2^8*w^2) : PairCost p u z w := by
  rcases minima_or_growth h ha len lo bp with r|r
  · have d : u^10 ≤ 2^218 * W l^2 := by
      apply pow_compare (n:=2) (by decide)
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
      apply Nat.le_trans (Nat.pow_le_pow_left ux 20)
      rw [Nat.mul_pow,←Nat.pow_mul]
      apply Nat.le_trans (Nat.mul_le_mul_left _ r)
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    left
    calc
      _ ≤ z^4*(2^218*W l^2) := Nat.mul_le_mul_left _ d
      _ = 2^218*(z^4*W l^2) := Nat.mul_left_comm _ _ _
      _ ≤ 2^218*(2^8*w^2) := Nat.mul_le_mul_left _ cost
      _ ≤ _ := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  · have d : p^23 ≤ 2^878*W l^8 := by
      have e := Nat.pow_le_pow_left r 2
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
      apply Nat.le_trans (Nat.pow_le_pow_left pb 23)
      rw [Nat.mul_pow,←Nat.pow_mul]
      apply Nat.le_trans (Nat.mul_le_mul_left _ e)
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    have c := Nat.pow_le_pow_left cost 4
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at c
    right
    calc
      _ ≤ z^16*(2^878*W l^8) := Nat.mul_le_mul_left _ d
      _ = 2^878*(z^16*W l^8) := Nat.mul_left_comm _ _ _
      _ ≤ 2^878*(2^32*w^8) := Nat.mul_le_mul_left _ c
      _ ≤ _ := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

private theorem common_donor {a t x p u v} (h : Frame a (x::t) u) (n : a.length ≤ 4)
    (up : 0 < u) (uv : u < v) (pu : p ≤ 2*u^2) (d : u*v ∣ sumRow x) :
    PairCost p u (u*v) (W (x::t)) := by
  have uv1 : u ≤ u*v := by simpa using Nat.mul_le_mul_left u (show 1 ≤ v by omega)
  have xp := h.good.head.2.2.2
  have ev := h.ordinary _ List.mem_cons_self
  by_cases xa : x.a=2
  · have ux := Nat.le_trans uv1 (supply_size h.good.head d)
    rw [xa] at ux
    apply square_donors h.move h.nonempty (by omega) h.low up ux (by omega : p ≤ 4*u^2)
    have w := weight_cost (j:=4) h.good.head d (by omega)
    change _ ≤ 2^8*(weight x*W t)^2
    rw [Nat.mul_pow (weight x),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans w (Nat.mul_le_mul_right _ (by decide)))
  left
  have c := weight_cost (j:=14) h.good.head d (by omega)
  calc
    _ ≤ (u*v)^4*(u*v)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uv1 10)
    _ = (u*v)^14 := (Nat.pow_add _ 4 10).symm
    _ ≤ _ := Nat.le_trans c (Nat.mul_le_mul (by decide) (W_take h))

private theorem high_donor {a t x y p u v} (h : Frame a (x::y::t) u)
    (uv : u < v) (du : u ∣ sumRow x) (dv : v ∣ sumRow y)
    (high : 4 ≤ x.a ∨ 4 ≤ y.a) : PairCost p u (u*v) (W (x::y::t)) := by
  left
  have xu := h.thick _ List.mem_cons_self
  have yv := h.move.thick _ List.mem_cons_self
  have sz : (u*v)^4*u^10 ≤ (2^18)*(weight x^2*weight y^2) := by
    rcases high with high|high
    · have x1 := weight_cost (j:=14) h.good.head du (by omega)
      have y1 := weight_cost (j:=4) h.good.tail.head dv (by omega)
      rw [Nat.mul_pow, Nat.mul_right_comm,←Nat.pow_add,show 2^18 = 2^14*2^4 from Nat.pow_add _ 14 4,
         Nat.mul_mul_mul_comm (2^14)]
      exact Nat.mul_le_mul x1 y1
    have x1 := weight_cost (j:=4) h.good.head du (by omega)
    have y1 := weight_cost (j:=14) h.good.tail.head dv (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt uv) 10))
    rw [Nat.mul_pow, Nat.mul_assoc,←Nat.pow_add,show 2^18 = 2^4*2^14 from Nat.pow_add _ 4 14,
        Nat.mul_mul_mul_comm (2^4)]
    exact Nat.mul_le_mul x1 y1
  change _ ≤ 2^230*(weight x*W (y::t))^2
  rw [Nat.mul_pow (weight x)]
  exact Nat.le_trans sz (Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ (W_take h.move)))

private theorem split_donors {a t x y p u v} (h : Frame a (x::y::t) u) (n : a.length ≤ 4)
    (up : 0 < u) (uv : u < v) (pu : p ≤ 2*u^2) (pv : p ≤ 2*v)
    (du : u ∣ sumRow x) (dv : v ∣ sumRow y) : PairCost p u (u*v) (W (x::y::t)) := by
  have xu := h.thick _ List.mem_cons_self
  have yv := h.move.thick _ List.mem_cons_self
  have ex := h.ordinary _ List.mem_cons_self
  have ey := h.move.ordinary _ List.mem_cons_self
  by_cases high : 4 ≤ x.a ∨ 4 ≤ y.a
  · exact high_donor h uv du dv high
  have ux := supply_size h.good.head du
  have vy := supply_size h.good.tail.head dv
  rw [show x.a=2 by omega] at ux
  rw [show y.a=2 by omega] at vy
  have f := (h.perm (List.Perm.swap _ _ _)).move
  have bp : 0 < min u y.p := by have := h.good.tail.head.2.1;omega
  have pb : p ≤ 4*(min u y.p)^2 := by rw [Nat.min_def];split <;> omega
  apply square_donors f.move (by simp) (by simp;omega) f.low bp ux pb
  have x1 := weight_cost (j:=4) h.good.head du (by omega)
  have y1 := weight_cost (j:=4) h.good.tail.head dv (by omega)
  change (u*v)^4*W t^2 ≤ 2^8*(weight x*(weight y*W t))^2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc (weight x^2),←Nat.mul_assoc (2^8),
    show 2^8=2^4*2^4 from Nat.pow_add _ 4 4, Nat.mul_mul_mul_comm (2^4)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul x1 y1)

theorem pair_supply {a t p u v} (h : Frame a t u) (n : a.length ≤ 4)
    (hu : Prime u) (hv : Prime v) (uv : u < v) (pu : p ≤ 2*u^2) (pv : p ≤ 2*v)
    (du : u ∣ S t) (dv : v ∣ S t) : PairCost p u (u*v) (W t) := by
  have up := Nat.lt_trans (by decide : 0 < 1) hu.1
  obtain ⟨y,my,dy⟩ := row_supplier hv dv
  have e := List.perm_cons_erase my
  by_cases uy : u ∣ sumRow y
  · have ne : ¬u ∣ v := by
      intro d; have := hv.2 u d;have := hu.1;omega
    obtain ⟨c,ec⟩ := dy
    rw [ec] at uy
    obtain ⟨k,hk⟩ := (hu.split uy).resolve_left ne
    rw [show W t = W (y::t.erase y) from prod_perm _ e]
    exact common_donor (h.perm e) n up uv pu ⟨k,by rw [ec,hk];ac_rfl⟩
  rw [show S t = sumRow y*S (t.erase y) from prod_perm _ e] at du
  obtain ⟨x,mx,dx⟩ := row_supplier hu ((hu.split du).resolve_left uy)
  have perm := (e.trans ((List.perm_cons_erase mx).cons _)).trans (List.Perm.swap _ _ _)
  rw [show W t = W (x::y::_) from prod_perm _ perm]
  exact split_donors (h.perm perm) n up uv pu pv dx dy

end OPN
