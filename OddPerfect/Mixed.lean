import OddPerfect.Minima

namespace OPN

set_option exponentiation.threshold 5000

/-- A convenient form of (6.4) with the possibly small row listed first.
When it is not smallest, step 3 is already sufficient. -/
theorem minima_or_growth {a t y b} (h : Frame (y::a) t (min b y.p))
    (ha : a ≠ []) (n : a.length ≤ 5) (lo : Lower b a) (bp : 0 < b) :
    y.p^40 ≤ 2^416*W t^4 ∨ b^23 ≤ 2^416*W t^4 := by
  by_cases d : y.p ≤ b
  · rw [Nat.min_eq_right d] at h
    have r := lemma63_minima h ha (by simp;omega) lo
    omega
  rw [Nat.min_eq_left (by omega : b ≤ y.p)] at h
  have e := Nat.pow_le_pow_left (growth3 h (by simp;omega)) 2
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at e
  exact .inr (Nat.le_trans (Nat.pow_le_pow_right bp (by decide : 23 ≤ 15*2))
    (Nat.le_trans e (Nat.mul_le_mul_right _ (by decide))))

def Band (c d : Nat) : Prop := (c=4 ∧ d=9) ∨ (c=6 ∧ d=6) ∨ (8 ≤ c ∧ d=4)

theorem Band.small {c d} (hc : Band c d) : d ≤ 9 := by unfold Band at hc;omega

private theorem fourth_min {p c : Nat} (pp : 0 < p) (h : p ≤ 2*c^4) :
    p^8 ≤ 2^8*c^40 := by
  have cp : 0 < c := by
    by_cases e : c=0
    · subst c;simp at h;omega
    omega
  have t := Nat.pow_le_pow_left h 8
  rw [Nat.mul_pow,←Nat.pow_mul] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by decide)))

private theorem return_min {p A b : Nat} (ap : 0 < A) (bp : 0 < b)
    (h : p^3 ≤ 2^14*A^2*b^8) : p^8 ≤ 2^40*A^6*b^23 := by
  apply pow_compare (n:=3) (by decide)
  have t := Nat.pow_le_pow_left h 8
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at t
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.le_trans t (Nat.mul_le_mul (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right ap (by decide))) (Nat.pow_le_pow_right bp (by decide)))

private theorem post_square {a l y b p A d} (f : Frame (y::a) l (min b y.p))
    (ha : a ≠ []) (n : a.length ≤ 5) (lo : Lower b a) (bp : 0 < b)
    (hc : Band y.a d) (pp : 0 < p) (ap : 0 < A)
    (py : p ≤ 2*y.p^y.a) (pb : p ≤ 8*b^4)
    :
    (p ≤ 8*b^2 → p^(d-4) ≤ 2^240*W l^2) ∧
    (p^3 ≤ 2^14*A^2*b^8 → p^(d-5) ≤ 2^240*A^12*W l^2) := by
  have one : 1 ≤ W l^2 := Nat.pow_pos (W_pos f.good)
  have a12 : 1 ≤ A^12 := Nat.pow_pos ap
  have c0 : 2^240*W l^2 ≤ 2^240*A^12*W l^2 := Nat.mul_le_mul_right _
    (by simpa using Nat.mul_le_mul_left (2^240) a12)
  rcases hc with ⟨c4,rfl⟩|⟨c6,rfl⟩|⟨_,rfl⟩
  · rw [c4] at py
    have minb := minima_or_growth f ha n lo bp
    constructor
    · intro pb2
      apply pow_compare (n:=2) (by decide)
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
      change p^10 ≤ 2^480*W l^4
      rcases minb with e|e
      · have t := Nat.pow_le_pow_left py 10
        rw [Nat.mul_pow,←Nat.pow_mul] at t
        exact Nat.le_trans t (Nat.le_trans (Nat.mul_le_mul_left _ e)
          (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide)))
      · have t := Nat.pow_le_pow_left pb2 10
        rw [Nat.mul_pow,←Nat.pow_mul] at t
        apply Nat.le_trans t
        apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right bp
          (by decide : 2*10 ≤ 23)) e))
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
    · intro pb3
      apply pow_compare (n:=2) (by decide)
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
      change p^8 ≤ 2^480*A^24*W l^4
      rcases minb with e|e
      · apply Nat.le_trans (fourth_min pp py)
        apply Nat.le_trans (Nat.mul_le_mul_left _ e)
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2^8*2^416 ≤ 2^480*1)
          (Nat.mul_le_mul_left _ (Nat.pow_pos ap)))
      · apply Nat.le_trans (return_min ap bp pb3)
        apply Nat.le_trans (Nat.mul_le_mul_left _ e)
        rw [←Nat.mul_assoc,Nat.mul_right_comm (2^40)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ap (by decide)))
  · rw [c6] at py
    have y1 : 0 < y.p := by have := (f.perfect.good.head).2.1;omega
    have m : 0 < min b y.p := by omega
    have r : p ≤ 8*(min b y.p)^6 := by
      have b6 := Nat.pow_le_pow_right bp (by decide : 4 ≤ 6)
      rw [Nat.min_def]
      split <;> omega
    have s := Nat.pow_le_pow_left r 2
    rw [Nat.mul_pow,←Nat.pow_mul] at s
    have e := growth3 f (by simp;omega)
    have v : p^2 ≤ 2^240*W l^2 := by
      apply Nat.le_trans s
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right m
        (by decide : 6*2 ≤ 15)) e))
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    exact ⟨fun _ => v,fun _ => Nat.le_trans (Nat.pow_le_pow_right pp (by decide)) (Nat.le_trans v c0)⟩
  · exact ⟨fun _ => Nat.le_trans (by decide : 1 ≤ 2^240*1) (Nat.mul_le_mul_left _ one),fun _ =>
      Nat.le_trans (show p^(4-5) ≤ 2^240*W l^2 from
      Nat.le_trans (by decide : 1 ≤ 2^240*1) (Nat.mul_le_mul_left _ one)) c0⟩

private theorem meets_p {p u w A : Nat} (pp : 0 < p) (pu : p ≤ 2*u^2)
    (uw : u ≤ 2*w^2) (ap : 0 < A) (r : p^3 ≤ 5^4*A^2*u^4) :
    p^3 ≤ 2^14*A^2*(min (min p u) w)^8 := by
  have up : 0 < u := by
    by_cases e : u=0
    · subst u;simp at pu;omega
    omega
  have p1 : p^3 ≤ 2^14*A^2*p^8 :=
    Nat.le_trans (Nat.pow_le_pow_right pp (by decide : 3 ≤ 8)) (by
      have v : 1 ≤ 2^14*A^2 := Nat.mul_pos (by decide) (Nat.pow_pos ap)
      simpa using Nat.mul_le_mul_right (p^8) v)
  have p2 : p^3 ≤ 2^14*A^2*u^8 := Nat.le_trans r
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.pow_le_pow_right up (by decide)))
  have p3 : p^3 ≤ 2^14*A^2*w^8 := by
    apply Nat.le_trans r
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uw 4))
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_right_comm (5^4)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  simp only [Nat.min_def]
  split <;> split <;> assumption

/-- After adding a square that supplies u, keep the smaller of the
remaining bases separate from the fourth-power row. -/
private theorem mixed_square {a l y w p u A B d}
    (h : Frame a (y::w::l) (min p u)) (len : a.length ≤ 4)
    (hc : Band y.a d) (pp : 0 < p) (ap : 0 < A) (bp : 0 < B)
    (py : p ≤ 2*y.p^y.a) (pu : p ≤ 2*u^2)
    (wa : w.a=2) (uw : u ≤ 2*w.p^2)
    (e : u ≤ 2*w.p ∨ (p^3 ≤ 5^4*A^2*u^4 ∧ p^5 ≤ 50^4*A^6*(B*u)^4)) :
    p^d ≤ 2^300*A^18*B^4*W (w::l)^2 := by
  let b := min (min p u) w.p
  have f : Frame (w::a) (y::l) b := (h.perm (List.Perm.swap _ _ _)).move
  have wp : 0 < w.p := by have := h.good.tail.head.2.1;omega
  have up : 0 < u := by
    by_cases t : u=0
    · subst u;simp at pu;omega
    omega
  have m : 0 < b := by unfold b;omega
  have pb : p ≤ 8*b^4 := by
    have r := Nat.le_trans pu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uw 2))
    rw [Nat.mul_pow,←Nat.pow_mul,show 2*2=4 by decide] at r
    have x : p ≤ p^4 := by simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 4)
    have z := Nat.pow_le_pow_right up (by decide : 2 ≤ 4)
    unfold b
    simp only [Nat.min_def]
    split <;> split <;> omega
  obtain ⟨no,ret⟩ := post_square f.move (by simp) (by simp;omega) f.low m hc pp ap py pb
  change p^d ≤ 2^300*A^18*B^4*(weight w*W l)^2
  rw [Nat.mul_pow,show weight w ^ 2 = w.p^8 by rw [weight,wa,←Nat.pow_mul]]
  rcases e with xl | ⟨x1,x2⟩
  · have pb2 : p ≤ 8*b^2 := by
      have r := Nat.le_trans pu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl 2))
      rw [Nat.mul_pow] at r
      have x : p ≤ p^2 := by simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 2)
      unfold b
      simp only [Nat.min_def]
      split <;> split <;> omega
    have pw : p ≤ 8*w.p^2 := Nat.le_trans pb2
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.min_le_right _ _) _))
    have c : 8^4*2^240 ≤ 2^300*A^18*B^4 := by
      have v : 1 ≤ A^18*B^4 := Nat.mul_pos (Nat.pow_pos ap) (Nat.pow_pos bp)
      rw [Nat.mul_assoc]
      exact Nat.le_trans (by decide : 8^4*2^240 ≤ 2^300*1) (Nat.mul_le_mul_left _ v)
    calc
      _ ≤ p^(4+(d-4)) := Nat.pow_le_pow_right pp (by omega)
      _ = p^4*p^(d-4) := Nat.pow_add _ _ _
      _ ≤ (8*w.p^2)^4*(2^240*W l^2) := Nat.mul_le_mul (Nat.pow_le_pow_left pw _) (no pb2)
      _ ≤ _ := by
        rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm]
        exact Nat.mul_le_mul_right _ c
  have rb := ret (meets_p pp pu uw ap x1)
  have xb : p^5 ≤ 2^27*A^6*B^4*w.p^8 := by
    rw [Nat.mul_pow] at x2
    apply Nat.le_trans x2
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uw 4)))
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_assoc,
      Nat.mul_right_comm (50^4*A^6),Nat.mul_right_comm (50^4)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  calc
    _ ≤ p^(5+(d-5)) := Nat.pow_le_pow_right pp (by omega)
    _ = p^5*p^(d-5) := Nat.pow_add _ _ _
    _ ≤ (2^27*A^6*B^4*w.p^8)*(2^240*A^12*W l^2) := Nat.mul_le_mul xb rb
    _ = (2^27*2^240)*A^18*B^4*(w.p^8*W l^2) := by
      rw [show A^18 = A^6*A^12 from Nat.pow_add _ 6 12];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- Section 6.5, the two external-supply alternatives. -/
theorem mixed_tail {a t y p u q A B d}
    (h : Frame a (y::t) (min p u)) (len : a.length ≤ 4)
    (hc : Band y.a d) (pp : 0 < p) (ap : 0 < A) (bp : 0 < B)
    (py : p ≤ 2*y.p^y.a) (pu : p ≤ 2*u^2) (hu : Prime u)
    (fu : F u=B*p) (fp : F p=A*q)
    (e : u^2 ∣ S t ∨ (u ∣ q+1 ∧ u ∣ S t)) :
    p^d ≤ 2^300*A^18*B^4*W t^2 := by
  have up := Nat.lt_trans (by decide : 0 < 1) hu.1
  have kp := hc.small
  have factor : 1 ≤ A^18*B^4 := Nat.mul_pos (Nat.pow_pos ap) (Nat.pow_pos bp)
  have g := h.move
  rcases e with dd|⟨ret,du⟩
  · have m : 0 < min (min p u) y.p := by have := h.good.head.2.1;omega
    rcases lemma63_two g hu (by omega) dd with ⟨w,mw,wa,dw,wl⟩|b
    · have perm := List.perm_cons_erase mw
      rw [show W t = W (w::t.erase w) from prod_perm _ perm]
      have uw := supply_size (g.good _ mw) dw
      rw [wa] at uw
      exact mixed_square (h.perm (perm.cons y)) len hc pp ap bp py pu wa uw (.inl wl)
    have b1 : u^18 ≤ 2^48*W t^2 :=
      Nat.le_trans (Nat.pow_le_pow_right up (by decide : 18 ≤ 19))
        (Nat.le_trans (by simpa using Nat.mul_le_mul_left (u^19) (Nat.pow_pos m (n:=2))) b)
    calc
      _ ≤ p^9 := Nat.pow_le_pow_right pp kp
      _ ≤ (2*u^2)^9 := Nat.pow_le_pow_left pu _
      _ = 2^9*u^18 := by rw [Nat.mul_pow,←Nat.pow_mul]
      _ ≤ 2^9*(2^48*W t^2) := Nat.mul_le_mul_left _ b1
      _ ≤ _ := by
        rw [←Nat.mul_assoc,Nat.mul_assoc (2^300) (A^18)]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2^9*2^48 ≤ 2^300*1)
          (Nat.mul_le_mul_left _ factor))
  obtain ⟨_,x1,x2⟩ := short_return_estimates hu.1 fu fp ret
  obtain ⟨w,mw,dw⟩ := row_supplier hu du
  have perm := List.perm_cons_erase mw
  rw [show W t = W (w::t.erase w) from prod_perm _ perm]
  by_cases wa : w.a=2
  · have uw := supply_size (g.good _ mw) dw
    rw [wa] at uw
    exact mixed_square (h.perm (perm.cons y)) len hc pp ap bp py pu wa uw (.inr ⟨x1,x2⟩)
  have even := g.ordinary _ mw
  have wp := (g.good _ mw).2.2.2
  have w1 := weight_cost (j:=12) (g.good _ mw) dw (by omega)
  have w2 := Nat.le_trans w1 (Nat.mul_le_mul_left _ (W_take (g.perm perm)))
  calc
    _ ≤ p^9 := Nat.pow_le_pow_right pp kp
    _ = p^5*p^4 := Nat.pow_add _ 5 4
    _ ≤ 50^4*A^6*(B*u)^4*(2*u^2)^4 := Nat.mul_le_mul x2 (Nat.pow_le_pow_left pu 4)
    _ = (50^4*2^4)*A^6*B^4*u^12 := by
      rw [Nat.mul_pow B,Nat.mul_pow 2,←Nat.pow_mul,show u^12 = u^4*u^(2*4) from Nat.pow_add _ 4 8]
      ac_rfl
    _ ≤ (50^4*2^4)*A^6*B^4*(2^12*W (w::t.erase w)^2) := Nat.mul_le_mul_left _ w2
    _ = (50^4*2^4*2^12)*A^6*B^4*W (w::t.erase w)^2 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ap (by decide))))

end OPN
