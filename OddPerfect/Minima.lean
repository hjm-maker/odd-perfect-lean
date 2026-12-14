import OddPerfect.Growth

namespace OPN

set_option exponentiation.threshold 5000

private theorem enough21 {r z w : Nat} (d : z ≤ r) (b : r^21 ≤ 2^21*w) :
    r^19*z^2 ≤ 2^48*w := by
  calc
    _ ≤ r^19*r^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 2)
    _ = r^21 := (Nat.pow_add r 19 2).symm
    _ ≤ 2^21*w := b
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem mixed21 {a t r z x y} (h : Frame a (x::y::t) z) (d : z ≤ r)
    (xa : 4 ≤ x.a) (ya : y.a=2) (dx : r ∣ sumRow x) (dy : r ∣ sumRow y) :
    r^19*z^2 ≤ 2^48*W (x::y::t)^2 := by
  have yb := weight_cost (j:=4) h.good.tail.head dy (by omega)
  have xe := h.ordinary _ List.mem_cons_self
  by_cases x4 : x.a=4
  case neg =>
    have xb := weight_cost (j:=17) h.good.head dx (by omega)
    exact enough21 d (supply_pair h xb yb)
  have xb := weight_cost (j:=15) h.good.head dx (by omega)
  have mx := Nat.le_trans d (supply_size h.good.head dx)
  have my := Nat.le_trans d (supply_size h.good.tail.head dy)
  rw [x4] at mx
  rw [ya] at my
  let m := min (min z x.p) y.p
  have m4 : z ≤ 2*m^4 := by
    have zz : z ≤ z^4 := by
      by_cases e : z=0
      · omega
      simpa using Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 1 ≤ 4)
    have yy : y.p^2 ≤ y.p^4 := Nat.pow_le_pow_right (by have := h.good.tail.head.2.1;omega) (by decide)
    unfold m
    simp only [Nat.min_def]
    split <;> split <;> omega
  have p : z^2 ≤ 2^26 * W t^2 := by
    apply Nat.le_trans (Nat.pow_le_pow_left m4 2)
    rw [Nat.mul_pow,←Nat.pow_mul,show 2^26 = 2^2*2^24 by decide,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (growth0 _ h.move.move (Nat.le_refl _))
  change _ ≤ 2^48*(weight x*(weight y*W t))^2
  calc
    _ = r^15*r^4*z^2 := by rw [←Nat.pow_add]
    _ ≤ 2^15*weight x^2*(2^4*weight y^2)*(2^26*W t^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul xb yb) p
    _ = (2^15*2^4*2^26)*(weight x*(weight y*W t))^2 := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_mul_mul_comm (2^15) (weight x^2),Nat.mul_mul_mul_comm (2^15*2^4),
        Nat.mul_assoc (weight x^2)]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Lemma 6.3, (6.3), fourth powers. In fact the size limit on a is unnecessary. -/
theorem lemma63_two {a t r z} (h : Frame a t z) (hr : Prime r) (zr : z ≤ r)
    (d : r^2 ∣ S t) :
    (∃ x ∈ t, x.a=2 ∧ r ∣ sumRow x ∧ r ≤ 2*x.p) ∨ r^19*z^2 ≤ 2^48*W t^2 := by
  have rp := Nat.lt_trans (by decide : 0 < 1) hr.1
  rcases split_supply hr d with ⟨u,l,p,du⟩ | ⟨u,v,l,p,du,dv⟩
  · have f := h.perm p
    have eu := f.ordinary _ List.mem_cons_self
    have pu := f.good.head.2.2.2
    by_cases ua : u.a=2
    · refine .inl ⟨u,p.mem_iff.mpr List.mem_cons_self,ua,
        Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) du,?_⟩
      rw [sumRow,ua,geo_two] at du
      have xl := double_root (by have := f.good.head.2.1;omega : 0 < u.p) du
      omega
    right
    rw [show W t = W (u::l) from prod_perm _ p]
    apply enough21 zr
    have b1 := weight_cost (j:=11) f.good.head du (by omega)
    rw [←Nat.pow_mul] at b1
    exact Nat.le_trans (Nat.pow_le_pow_right rp (by decide : 21 ≤ 2*11))
      (Nat.le_trans b1 (Nat.mul_le_mul (by decide) (W_take f)))
  · have f := h.perm p
    have pu := f.good.head.2.2.2
    have pv := f.good.tail.head.2.2.2
    have eu := f.ordinary _ List.mem_cons_self
    have ev := f.move.ordinary _ List.mem_cons_self
    have s : Frame a (v::u::l) z := f.perm (List.Perm.swap _ _ _)
    by_cases ua : u.a=2
    · by_cases va : v.a=2
      · have f1 := du
        have f2 := dv
        rw [sumRow,ua,geo_two] at f1
        rw [sumRow,va,geo_two] at f2
        rcases two_roots hr f.distinct f1 f2 with xl|xl
        · exact .inl ⟨u,p.mem_iff.mpr List.mem_cons_self,ua,du,xl⟩
        exact .inl ⟨v,p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),va,dv,xl⟩
      right
      rw [show W t = W (v::u::l) from prod_perm _ (p.trans (List.Perm.swap _ _ _))]
      exact mixed21 s zr (by omega) ua dv du
    right
    rw [show W t = W (u::v::l) from prod_perm _ p]
    by_cases va : v.a=2
    · exact mixed21 f zr (by omega) va du dv
    exact enough21 zr (supply_pair f (weight_cost (j:=11) f.good.head du (by omega))
      (weight_cost (j:=10) f.good.tail.head dv (by omega)))

private theorem square_minimum {a t x z s} (h : Frame a (x::t) z) (len : a.length ≤ 6)
    (za : 0 < z) (xa : x.a=2) (orx : z ≤ 2*x.p ∨ s ≤ 2*x.p^2) :
    min (z^40) (s^23) ≤ 2^416*W (x::t)^4 := by
  let m := min z x.p
  have mp : 0 < m := by unfold m;have := h.good.head.2.1;omega
  have r : min (z^40) (s^23) ≤ 2^40*m^46 := by
    by_cases zx : z ≤ 2*m
    · apply Nat.le_trans (Nat.min_le_left _ _)
      apply Nat.le_trans (Nat.pow_le_pow_left zx 40)
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right mp (by decide))
    have me : m=x.p := by unfold m at *;omega
    have d : s ≤ 2*m^2 := by rw [me];omega
    apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.le_trans (Nat.pow_le_pow_left d 23)
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have p : m^30 ≤ 2^320*W t^4 := by
    have v := Nat.pow_le_pow_left (growth3 h.move (by simp;omega)) 2
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at v
    exact v
  have y : m^16 ≤ weight x^4 := by
    rw [weight,xa,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.min_le_right _ _) 16
  change _ ≤ 2^416*(weight x*W t)^4
  calc
    _ ≤ 2^40*m^46 := r
    _ = 2^40*(m^16*m^30) := by rw [←Nat.pow_add]
    _ ≤ 2^40*(weight x^4*(2^320*W t^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul y p)
    _ = (2^40*2^320)*(weight x*W t)^4 := by
      rw [Nat.mul_pow,Nat.mul_assoc (2^40),Nat.mul_left_comm (weight x^4)]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Lemma 6.3, (6.4), eighth powers. The inside set is u::a, and
s may be any lower bound for the members of a. -/
theorem lemma63_minima {a t u s} (h : Frame (u::a) t u.p) (ha : a ≠ [])
    (len : (u::a).length ≤ 6) (lo : Lower s a) :
    min (u.p^40) (s^23) ≤ 2^416*W t^4 := by
  have ok := h.perfect.good _ (List.mem_append_left _ (List.mem_cons_self (a:=u) (l:=a)))
  have zp : 0 < u.p := by have := ok.2.1;omega
  by_cases small : u.p < 5
  · have wp := Nat.pow_pos (W_pos h.good) (n:=4)
    apply Nat.le_trans (Nat.min_le_left _ _)
    apply Nat.le_trans (Nat.pow_le_pow_left (show u.p ≤ 4 by omega) 40)
    exact Nat.le_trans (by decide : 4^40 ≤ 2^416*1) (Nat.mul_le_mul_left _ wp)
  by_cases near : s < 16*u.p
  · have v := Nat.pow_le_pow_left (growth3 h (by omega)) 2
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at v
    calc
      _ ≤ s^23 := Nat.min_le_right _ _
      _ ≤ (16*u.p)^23 := Nat.pow_le_pow_left (Nat.le_of_lt near) 23
      _ = 16^23*u.p^23 := Nat.mul_pow _ _ _
      _ ≤ 16^23*(2^320*W t^4) := Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.pow_le_pow_right zp (by decide : 23 ≤ 15*2)) v)
      _ ≤ _ := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide)
  have gap : (∃ r ∈ a, r.p ∣ S t) ∨ u.p^2 ∣ S t := by
    cases u
    exact separated_minimum h.perfect (by omega) ha (h.outside (by omega))
      (by simp at len;omega) (fun x m => Nat.le_trans (by omega : _ ≤ s) (lo _ m)) h.special
  rcases gap with ⟨r,m,d⟩ | d
  · have rp := (h.perfect.good r (List.mem_append_left _ (List.mem_cons_of_mem _ m))).1
    obtain ⟨x,hx,xd⟩ := row_supplier rp d
    have p := List.perm_cons_erase hx
    have f := h.perm p
    rw [show W t = W (x::t.erase x) from prod_perm _ p]
    have sa := lo r m
    have xe := f.ordinary _ List.mem_cons_self
    have xp := f.good.head.2.2.2
    by_cases xa : x.a=2
    · have xs := Nat.le_trans sa (supply_size f.good.head xd)
      rw [xa] at xs
      exact square_minimum f len zp xa (.inr xs)
    have e := weight_cost (j:=15) f.good.head xd (by omega)
    have e1 := Nat.pow_le_pow_left (Nat.le_trans e (Nat.mul_le_mul_left _ (W_take f))) 2
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e1
    have rp' := Nat.lt_trans (by decide : 0 < 1) rp.1
    calc
      _ ≤ s^23 := Nat.min_le_right _ _
      _ ≤ r.p^23 := Nat.pow_le_pow_left sa _
      _ ≤ r.p^(15*2) := Nat.pow_le_pow_right rp' (by decide)
      _ ≤ _ := Nat.le_trans e1 (Nat.mul_le_mul_right _ (by decide))
  · rcases lemma63_two h ok.1 (Nat.le_refl _) d with ⟨x,hx,xa,_,xl⟩|b
    · have p := List.perm_cons_erase hx
      rw [show W t = W (x::t.erase x) from prod_perm _ p]
      exact square_minimum (h.perm p) len zp xa (.inl xl)
    rw [←Nat.pow_add] at b
    have b1 := Nat.pow_le_pow_left b 2
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at b1
    exact Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (Nat.pow_le_pow_right zp (by decide : 40 ≤ (19+2)*2))
        (Nat.le_trans b1 (Nat.mul_le_mul_right _ (by decide))))

end OPN
