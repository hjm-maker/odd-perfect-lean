import OddPerfect.Supply

namespace OPN

def Growth (k b C : Nat) : Prop := ∀ {a t z}, Frame a t z → a.length ≤ k →
  z^b ≤ 2^C * W t^2

theorem growth0 (k : Nat) : Growth k 8 24 := by
  intro a t z h _
  have e := Nat.pow_le_pow_left (lemma62_step0 h.perfect h.nonempty h.low h.three h.thick) 2
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at e
  exact e

theorem supply_size {x : Row} {r : Nat} (g : x.ok) (d : r ∣ sumRow x) :
    r ≤ 2*x.p^x.a :=
  Nat.le_trans (Nat.le_of_dvd (geo_pos _ _) d)
    (Nat.le_of_lt (geo_upper (Nat.le_trans (by decide) g.2.1) _))

theorem weight_cost {x : Row} {r j : Nat} (g : x.ok) (d : r ∣ sumRow x)
    (a : x.a*j ≤ (13*x.a-22)*2) :
    r^j ≤ 2^j*weight x^2 := by
  have xp : 0 < x.p := by have := g.2.1;omega
  apply Nat.le_trans (Nat.pow_le_pow_left (supply_size g d) j)
  rw [Nat.mul_pow,weight,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp a)

theorem W_take {a t z r} (h : Frame a (r::t) z) :
    weight r^2 ≤ W (r::t)^2 := by
  change _ ≤ (weight r*W t)^2
  exact Nat.pow_le_pow_left (by simpa using Nat.mul_le_mul_left (weight r) (W_pos h.good.tail)) _

theorem W_skip {a t z r} (h : Frame a (r::t) z) : W t^2 ≤ W (r::t)^2 := by
  have v : 0 < weight r := Nat.pow_pos (by have := h.good.head.2.1; omega : 0 < r.p)
  exact Nat.pow_le_pow_left (by simpa using Nat.mul_le_mul_right (W t) v : W t ≤ weight r*W t) _

private theorem simple_cost {r v k d w : Nat} (rp : 0 < r)
    (m : v ≤ k) (n : d ≤ w) {T : Nat} (h : r^k ≤ 2^d*T) : r^v ≤ 2^w*T :=
  Nat.le_trans (Nat.pow_le_pow_right rp m) (Nat.le_trans h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) n)))

theorem supply_pair {a t z u v r i j} (h : Frame a (u::v::t) z)
    (x : r^i ≤ 2^i*weight u^2) (y : r^j ≤ 2^j*weight v^2) :
    r^(i+j) ≤ 2^(i+j)*W (u::v::t)^2 := by
  change _ ≤ 2^(i+j)*(weight u*W (v::t))^2
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_pow,Nat.mul_mul_mul_comm (2^i)]
  exact Nat.mul_le_mul x (Nat.le_trans y (Nat.mul_le_mul_left _ (W_take h.move)))

private theorem large_square_cost {a t r k b C x} (h : Frame a (x::t) r)
    (g : Growth k b C) (len : a.length+1 ≤ k) (hb : b ≤ 14)
    (xa : x.a=2) (xl : r ≤ 2*x.p) :
    r^(b+8) ≤ 2^(C+22)*W (x::t)^2 := by
  let m := min r x.p
  have d : r ≤ 2*m := by unfold m;omega
  have p := g h.move len
  have s : m^8 ≤ weight x^2 := by
    rw [weight,xa,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.min_le_right _ _) 8
  change r^(b+8) ≤ 2^(C+22)*(weight x*W t)^2
  calc
    _ ≤ (2*m)^(b+8) := Nat.pow_le_pow_left d _
    _ = 2^(b+8)*(m^b*m^8) := by rw [Nat.mul_pow,Nat.pow_add m]
    _ ≤ 2^22*((2^C*W t^2)*weight x^2) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.mul_le_mul p s)
    _ = _ := by rw [Nat.pow_add,Nat.mul_pow];ac_rfl

private theorem mixed_cost {a t r k b C x y} (h : Frame a (x::y::t) r)
    (g : Growth k b C) (len : a.length+2 ≤ k) (hb : b ≤ 14) (rp : 0 < r)
    (xa : 4 ≤ x.a) (ya : y.a=2) (dx : r ∣ sumRow x) (dy : r ∣ sumRow y) :
    r^(b+8) ≤ 2^(C+22)*W (x::y::t)^2 := by
  have yb := weight_cost (j:=4) h.good.tail.head dy (by omega)
  have xe := h.ordinary _ List.mem_cons_self
  by_cases x4 : x.a=4
  · have xb := weight_cost (j:=15) h.good.head dx (by omega)
    let s := b-11
    let m := min (min r x.p) y.p
    have mx := supply_size h.good.head dx
    have my := supply_size h.good.tail.head dy
    rw [x4] at mx
    rw [ya] at my
    have m4 : r ≤ 2*m^4 := by
      have rr : r ≤ r^4 := by simpa using Nat.pow_le_pow_right rp (by decide : 1 ≤ 4)
      have yy : y.p^2 ≤ y.p^4 := Nat.pow_le_pow_right
        (by have := h.good.tail.head.2.1;omega) (by decide)
      unfold m
      simp only [Nat.min_def]
      split <;> split <;> omega
    have mp : 0 < m := by
      unfold m;have := h.good.head.2.1;have := h.good.tail.head.2.1;omega
    have p : r^s ≤ 2^s*(2^C*W t^2) := by
      apply Nat.le_trans (Nat.pow_le_pow_left m4 s)
      rw [Nat.mul_pow,←Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right mp
        (show 4*s ≤ b by unfold s;omega)) (g h.move.move len))
    change r^(b+8) ≤ 2^(C+22)*(weight x*(weight y*W t))^2
    calc
      _ ≤ r^(15+4+s) := Nat.pow_le_pow_right rp (by unfold s;omega)
      _ = r^15*r^4*r^s := by rw [Nat.pow_add,Nat.pow_add]
      _ ≤ 2^15*weight x^2*(2^4*weight y^2)*(2^s*(2^C*W t^2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul xb yb) p
      _ = 2^(C+(15+4+s))*(weight x*(weight y*W t))^2 := by
        simp only [Nat.pow_add,Nat.mul_pow];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold s;omega))
  have xb := weight_cost (j:=18) h.good.head dx (by omega)
  exact simple_cost rp (by omega : b+8 ≤ 18+4) (by omega) (supply_pair h xb yb)

/-- Two copies of the current minimum in the external product. -/
theorem two_copy_cost {a t r k b C} (h : Frame a t r) (g : Growth k b C)
    (len : a.length+2 ≤ k) (hb : b ≤ 14) (hr : Prime r) (d : r^2 ∣ S t) :
    r^(b+8) ≤ 2^(C+22)*W t^2 := by
  have rp : 0 < r := Nat.lt_trans (by decide) hr.1
  rcases split_supply hr d with ⟨u,l,p,du⟩ | ⟨u,v,l,p,du,dv⟩
  · have f := h.perm p
    rw [show W t = W (u::l) from prod_perm _ p]
    have eu := f.ordinary _ List.mem_cons_self
    have pu := f.good.head.2.2.2
    by_cases ua : u.a=2
    · rw [sumRow,ua,geo_two] at du
      have xl := double_root (by have := f.good.head.2.1;omega : 0 < u.p) du
      exact large_square_cost f g (by omega) hb ua (by omega)
    have b1 := weight_cost (j:=15) f.good.head du (by omega)
    rw [←Nat.pow_mul] at b1
    exact simple_cost rp (by omega : b+8 ≤ 2*15) (by omega)
      (Nat.le_trans b1 (Nat.mul_le_mul_left _ (W_take f)))
  · have f := h.perm p
    rw [show W t = W (u::v::l) from prod_perm _ p]
    have pu := f.good.head.2.2.2
    have pv := f.good.tail.head.2.2.2
    have eu := f.ordinary _ List.mem_cons_self
    have ev := f.move.ordinary _ List.mem_cons_self
    have s : Frame a (v::u::l) r := f.perm (List.Perm.swap _ _ _)
    by_cases ua : u.a=2
    · by_cases va : v.a=2
      · rw [sumRow,ua,geo_two] at du
        rw [sumRow,va,geo_two] at dv
        rcases two_roots hr f.distinct du dv with xl|xl
        · exact large_square_cost f g (by omega) hb ua xl
        rw [show W (u::v::l)=W (v::u::l) from prod_perm _ (List.Perm.swap _ _ _)]
        exact large_square_cost s g (by omega) hb va xl
      rw [show W (u::v::l)=W (v::u::l) from prod_perm _ (List.Perm.swap _ _ _)]
      exact mixed_cost s g len hb rp (by omega) ua dv du
    by_cases va : v.a=2
    · exact mixed_cost f g len hb rp (by omega) va du dv
    have p1 := supply_pair f (weight_cost (j:=11) f.good.head du (by omega))
      (weight_cost (j:=11) f.good.tail.head dv (by omega))
    exact simple_cost rp (by omega : b+8 ≤ 11+11) (by omega) p1

end OPN
