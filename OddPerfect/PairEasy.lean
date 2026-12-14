import OddPerfect.PairSupply

namespace OPN

set_option exponentiation.threshold 5000

theorem pair_close {a t p u v A} (h : Frame a t (min p u))
    (n : a.length ≤ 7) (ap : 0 < A) (pp : 0 < p) (uv : u < v) (small : p ≤ 8*u) :
    Target p A ((u*v)^4*W t) := by
  let m := min p u
  have mp : 0 < m := by unfold m;omega
  have x : p ≤ 8*m := by unfold m;omega
  have y : m^16 ≤ (u*v)^8 := by
    rw [show 16=8+8 by decide,Nat.pow_add,Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.min_le_right _ _) _)
      (Nat.pow_le_pow_left (by unfold m;omega) _)
  have z : m^12 ≤ 2^160*W t^2 := Nat.le_trans
    (Nat.pow_le_pow_right mp (by decide : 12 ≤ 15)) (growth3 h n)
  unfold Target
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  calc
    _ ≤ (8*m)^28 := Nat.pow_le_pow_left x _
    _ = 8^28*(m^16*m^12) := by rw [Nat.mul_pow,←Nat.pow_add m]
    _ ≤ 8^28*((u*v)^8*(2^160*W t^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul y z)
    _ ≤ _ := by
      rw [Nat.mul_left_comm ((u*v)^8),←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 8^28*2^160 ≤ 2^400*1)
        (Nat.mul_le_mul_left _ (Nat.pow_pos ap)))

private theorem no_return_square {a t p u v y} (h : Frame a (⟨u,2⟩::⟨v,2⟩::y::t) p)
    (n : a.length ≤ 2) (pp : 0 < p) (pu : p ≤ 2*u^2) (pv : p ≤ 2*v)
    (ya : y.a=2) (yl : v ≤ 2*y.p) : p^16 ≤ 2^256 * W (y::t)^2 := by
  have perm : List.Perm (⟨u,2⟩::⟨v,2⟩::y::t) (⟨v,2⟩::y::⟨u,2⟩::t) :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  have f := (h.perm perm).move.move
  let b := min (min p v) y.p
  have pb : p ≤ 4*b := by unfold b;omega
  have bp : 0 < b := by omega
  have r := minima_or_growth f.move (by simp) (by simp;omega : (y::⟨v,2⟩::a).length ≤ 5) f.low bp
  have tail : p^16 ≤ 2^480*W t^4 := by
    rcases r with e|e
    · change u^40 ≤ _ at e
      have up : 0 < u := by
        by_cases z : u=0
        · subst u;simp at pu;omega
        omega
      apply Nat.le_trans (Nat.pow_le_pow_left pu 16)
      rw [Nat.mul_pow,←Nat.pow_mul]
      apply Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.pow_le_pow_right up (by decide : 2*16 ≤ 40)) e))
      rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide)
    · apply Nat.le_trans (Nat.pow_le_pow_left pb 16)
      rw [Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.pow_le_pow_right bp (by decide : 16 ≤ 23)) e))
      rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide)
  have a8 : p^8 ≤ 2^240*W t^2 := by
    apply pow_compare (n:=2) (by decide)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
    exact tail
  change p^16 ≤ 2^256*(weight y*W t)^2
  rw [Nat.mul_pow,show weight y^2=y.p^8 by rw [weight,ya,←Nat.pow_mul]]
  have g := Nat.pow_le_pow_left (by omega : p ≤ 4*y.p) 8
  rw [Nat.mul_pow] at g
  have k := Nat.mul_le_mul g a8
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm] at k
  exact k

theorem pair_no_return {a t p u v A} (h : Frame a (⟨u,2⟩::⟨v,2⟩::t) p)
    (n : a.length ≤ 2) (hv : Prime v) (pp : 0 < p) (ap : 0 < A)
    (pu : p ≤ 2*u^2) (pv : p ≤ 2*v) (up : 0 < u)
    (x : v^2 ∣ S t) : Target p A ((u*v)^4*W t) := by
  have g := h.move.move
  have r : p^16 ≤ 2^256*W t^2 := by
    have mp : 0 < min (min p u) v := by omega
    rcases lemma63_two g hv (by change min (min p u) v ≤ v;omega) x with ⟨y,m,ya,_,yl⟩|b
    · have e := List.perm_cons_erase m
      rw [show W t = W (y::t.erase y) from prod_perm _ e]
      exact no_return_square (h.perm ((e.cons _).cons _)) n pp pu pv ya yl
    have vp := Nat.lt_trans (by decide : 0 < 1) hv.1
    have d : v^16 ≤ 2^48*W t^2 :=
      Nat.le_trans (Nat.pow_le_pow_right vp (by decide : 16 ≤ 19))
        (Nat.le_trans (by simpa using Nat.mul_le_mul_left (v^19) (Nat.pow_pos mp (n:=2))) b)
    apply Nat.le_trans (Nat.pow_le_pow_left pv 16)
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ d)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have e : p^12 ≤ 2^12*(u*v)^8 := by
    have b := Nat.mul_le_mul (Nat.pow_le_pow_left pu 4) (Nat.pow_le_pow_left pv 8)
    rw [←Nat.pow_add,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.mul_pow] at b
    exact b
  unfold Target
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  have k := Nat.mul_le_mul e r
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm] at k
  exact Nat.le_trans k (Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2^12*2^256 ≤ 2^400*1)
    (Nat.mul_le_mul_left _ (Nat.pow_pos ap))))

private theorem small_v {p A u v : Nat} (l : p^2 ≤ 2^8*A*(u*v)) (e : v^8 ≤ p^9)
    (pp : 0 < p) (up : 0 < u) : p^16 ≤ 2^160*A^20*u^23 := by
  have t : p^7 ≤ 2^64*A^8*u^8 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pp (n:=9))
    calc
      _ = (p^2)^8 := by rw [←Nat.pow_add,←Nat.pow_mul]
      _ ≤ (2^8*A*(u*v))^8 := Nat.pow_le_pow_left l _
      _ = 2^64*A^8*u^8*v^8 := by rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc (2^(8*8)*A^8)]
      _ ≤ _ := Nat.mul_le_mul_left _ e
  apply pow_compare (n:=2) (by decide)
  have s := Nat.pow_le_pow_left t 5
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at s
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right pp (by decide : 16*2 ≤ 7*5))
    (Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up (by decide))))

private theorem pair_mod_square {a l y p u v A} (f : Frame a (y::l) u)
    (n : a.length ≤ 4) (pp : 0 < p) (up : 0 < u) (ap : 0 < A)
    (pu : p ≤ 2*u^2) (pv : p ≤ 2*v) (ya : y.a=2) (vy : v ≤ 2*y.p^2)
    (d : p^2 ≤ 2^8*A*(u*v)) :
    p^12 ≤ 2^336*A^10*W (y::l)^2 := by
  have py : p ≤ 4*y.p^2 := by omega
  have yp : 0 < y.p := by have := f.good.head.2.1;omega
  have a1 : 1 ≤ A^20 := Nat.pow_pos ap
  change p^12 ≤ 2^336*A^10*(weight y*W l)^2
  rw [Nat.mul_pow,show weight y^2=y.p^8 by rw [weight,ya,←Nat.pow_mul]]
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  change p^24 ≤ 2^672*A^20*(y.p^16*W l^4)
  by_cases e : v^8 ≤ p^9
  · have v1 : p^16 ≤ 2^576*A^20*W l^4 := by
      rcases minima_or_growth f.move f.nonempty (by omega) f.low up with r|r
      · apply Nat.le_trans (Nat.pow_le_pow_left py 16)
        rw [Nat.mul_pow,←Nat.pow_mul]
        apply Nat.le_trans (Nat.mul_le_mul_left _
          (Nat.le_trans (Nat.pow_le_pow_right yp (by decide : 2*16 ≤ 40)) r))
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 4^16*2^416 ≤ 2^576*1)
          (Nat.mul_le_mul_left _ a1))
      apply Nat.le_trans (small_v d e pp up)
      apply Nat.le_trans (Nat.mul_le_mul_left _ r)
      rw [←Nat.mul_assoc,Nat.mul_right_comm (2^160)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have r := Nat.mul_le_mul (Nat.pow_le_pow_left py 8) v1
    rw [←Nat.pow_add,Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm (4^8),←Nat.mul_assoc (4^8)] at r
    exact Nat.le_trans r (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  let m := min u y.p
  have h : p ≤ 4*m^2 := by unfold m;rw [Nat.min_def];split <;> omega
  have r : p^15 ≤ 2^350*W l^4 := by
    have s := Nat.pow_le_pow_left (growth3 f.move (by simp;omega)) 2
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at s
    apply Nat.le_trans (Nat.pow_le_pow_left h 15)
    rw [Nat.mul_pow,←Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ s)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have b := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge e)) (Nat.pow_le_pow_left vy 8)) r
  rw [←Nat.pow_add,Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm (2^8)] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2^8*2^350 ≤ 2^672*1)
    (Nat.mul_le_mul_left _ a1)))

theorem pair_moderate {a t p u v A} (h : Frame a t u) (n : a.length ≤ 4)
    (pp : 0 < p) (up : 0 < u) (ap : 0 < A) (hv : Prime v)
    (pu : p ≤ 2*u^2) (pv : p ≤ 2*v) (d : p^2 ≤ 2^8*A*(u*v))
    (ext : v ∣ S t) : Target p A ((u*v)^4*W t) := by
  have v1 : p^12 ≤ 2^336*A^10*W t^2 := by
    obtain ⟨y,my,dy⟩ := row_supplier hv ext
    have e := List.perm_cons_erase my
    have f := h.perm e
    rw [show W t = W (y::t.erase y) from prod_perm _ e]
    by_cases ya : y.a=2
    · have vy := supply_size f.good.head dy
      rw [ya] at vy
      exact pair_mod_square f n pp up ap pu pv ya vy d
    have he := h.ordinary _ my
    have hp := f.good.head.2.2.2
    have c := weight_cost (j:=12) f.good.head dy (by omega)
    apply Nat.le_trans (Nat.pow_le_pow_left pv 12)
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ c)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans (by decide : 2^12*2^12 ≤ 2^336*1)
      (Nat.mul_le_mul_left _ (Nat.pow_pos ap))) (W_take f)
  unfold Target
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  have z := Nat.pow_le_pow_left d 8
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at z
  have r := Nat.mul_le_mul z v1
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm (2^(8*8)*A^8),Nat.mul_mul_mul_comm (2^(8*8)),
    ←Nat.pow_add 2,←Nat.pow_add A] at r
  exact r

end OPN
