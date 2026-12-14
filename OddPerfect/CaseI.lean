import OddPerfect.Minima

namespace OPN

set_option exponentiation.threshold 5000

/-- Section 6.4, the return branch. The identity for j²-B gives the bound
using only x ≤ Bp, with all constants kept integral. -/
theorem caseI_return {x p q A B : Nat} (xp : 2 ≤ x) (pp : 0 < p) (ap : 0 < A)
    (fx : F x = B*p^2) (fp : F p = A*q) (ret : x ∣ q+1) :
    p^3 ≤ 128*A*x^2 := by
  have bp := pos_factor (fx ▸ F_pos x : 0 < B*p^2)
  let C := 1+B*(1+A)
  have cb : C ≤ 3*A*B := by
    have a := Nat.mul_le_mul_right B ap
    have b := Nat.mul_pos ap bp
    unfold C
    rw [Nat.mul_add B,Nat.mul_one,Nat.mul_comm B A,Nat.mul_assoc 3]
    omega
  have db : x ∣ B*p+C := by
    apply dvd_cut (a:=x*(x+1)) _ (Nat.dvd_mul_right _ _)
    have ex : x*(x+1)+(B*p+C) = B*(F p+A) := by
      calc
        _ = F x+B*p+B*(1+A) := by unfold F C;grind
        _ = _ := by rw [fx];unfold F;grind
    rw [ex,fp,←Nat.mul_succ]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ret _) _
  obtain ⟨j,hj⟩ := db
  let R := B*(x+1)+2*B*p*C+C^2
  have eq : j^2*x^2 = B*x^2+R := by
    calc
      _ = (B*p+C)^2 := by rw [hj,Nat.mul_pow,Nat.mul_comm]
      _ = B*(B*p^2)+2*B*p*C+C^2 := by grind
      _ = _ := by rw [←fx];unfold F R;grind
  have rp : 0 < R := by have := Nat.mul_pos bp (show 0 < x+1 by omega);unfold R;omega
  have jg : B < j^2 := Nat.lt_of_mul_lt_mul_right (a:=x^2) (by omega)
  have x2 : x^2 ≤ R := by
    have v := Nat.mul_le_mul_right (x^2) (show B+1 ≤ j^2 by omega)
    rw [Nat.add_mul,Nat.one_mul] at v
    omega
  have xb : x ≤ B*p := by
    apply pow_compare (n:=2) (by decide)
    have b2 : B ≤ B^2 := by simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 2)
    rw [Nat.mul_pow]
    exact Nat.le_trans (by unfold F at fx;omega : x^2 ≤ B*p^2) (Nat.mul_le_mul_right _ b2)
  suffices aux : p ≤ 64*A*B by
    calc
      _ = p*p^2 := by grind
      _ ≤ 64*A*B*p^2 := Nat.mul_le_mul_right _ aux
      _ = 64*A*F x := by rw [fx];ac_rfl
      _ ≤ 64*A*(2*x^2) := Nat.mul_le_mul_left _ (F_upper xp)
      _ = _ := by grind
  by_cases pa : p ≤ A
  · have := Nat.mul_le_mul_left A bp
    rw [Nat.mul_assoc]
    omega
  have r1 : B*(x+1) ≤ 2*(A*B^2*p) := by
    calc
      _ ≤ B*(2*(B*p)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(1*B^2*p) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ap))
  have r2 : 2*B*p*C ≤ 6*(A*B^2*p) := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ cb) (Nat.le_of_eq (by grind))
  have r3 : C^2 ≤ 9*(A*B^2*p) := by
    calc
      _ ≤ (3*A*B)^2 := Nat.pow_le_pow_left cb _
      _ = 9*(A*B^2*A) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have f := F_upper xp
  rw [fx] at f
  unfold R at x2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos bp pp)
  rw [show p*(B*p) = B*p^2 by grind,show 64*A*B*(B*p) = 64*(A*B^2*p) by grind]
  omega

private theorem caseI_square {a t p y} (h : Frame a (y::t) p)
    (len : a.length ≤ 6) (yp : y.a=2) :
    (min p y.p)^23 ≤ 2^160 * W (y::t)^2 := by
  have e := growth3 h.move (by simp;omega)
  have u : (min p y.p)^8 ≤ weight y^2 := by
    rw [weight,yp,←Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.min_le_right _ _) 8
  change _ ≤ 2^160*(weight y*W t)^2
  rw [Nat.mul_pow,Nat.mul_left_comm (2^160),show 23=8+15 by decide,Nat.pow_add (min p y.p)]
  exact Nat.mul_le_mul u e

private theorem caseI_external {a t x p A} (h : Frame a t p)
    (len : a.length ≤ 6) (px : p ≤ x) (pp : 0 < p) (hx : Prime x)
    (d : x ∣ S t) (re : ¬x^2 ∣ S t → p^3 ≤ 128*A*x^2) :
    p^20 ≤ 2^200 * W t^2 ∨ (p^3 ≤ 128*A*x^2 ∧ x^11 ≤ 2^200*W t^2) := by
  have v : ∀ y ∈ t, y.a=2 → p ≤ 2*y.p → p^20 ≤ 2^200*W t^2 := by
    intro y hy ya yl
    have e := List.perm_cons_erase hy
    rw [show W t = W (y::t.erase y) from prod_perm _ e]
    have s := caseI_square (h.perm e) len ya
    calc
      _ ≤ p^23 := Nat.pow_le_pow_right pp (by decide)
      _ ≤ (2*min p y.p)^23 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [Nat.mul_pow]
        apply Nat.le_trans (Nat.mul_le_mul_left _ s)
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  by_cases dd : x^2 ∣ S t
  · left
    rcases lemma63_two h hx px dd with ⟨y,m,ya,_,yl⟩|b
    · exact v y m ya (by omega)
    calc
      _ ≤ p^(19+2) := Nat.pow_le_pow_right pp (by decide)
      _ ≤ x^19*p^2 := by rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left px _)
      _ ≤ _ := Nat.le_trans b (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨y,m,dy⟩ := row_supplier hx d
  by_cases l : y.a=2 ∧ p ≤ 2*y.p
  · exact .inl (v y m l.1 l.2)
  right
  refine ⟨re dd,?_⟩
  have e := List.perm_cons_erase m
  rw [show W t = W (y::t.erase y) from prod_perm _ e]
  have g := h.perm e
  by_cases ya : y.a=2
  · have yl : y.p ≤ p := by omega
    have yp : 0 < y.p := by have := g.good.head.2.1;omega
    have s := caseI_square g len ya
    rw [Nat.min_eq_right yl] at s
    have x1 := supply_size g.good.head dy
    rw [ya] at x1
    calc
      _ ≤ (2*y.p^2)^11 := Nat.pow_le_pow_left x1 _
      _ = 2^11*y.p^22 := by rw [Nat.mul_pow,←Nat.pow_mul]
      _ ≤ 2^11*(2^160*W (y::t.erase y)^2) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right yp (by decide)) s)
      _ ≤ _ := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide)
  have even := h.ordinary _ m
  have pos := g.good.head.2.2.2
  exact Nat.le_trans (weight_cost (j:=11) g.good.head dy (by omega))
    (Nat.mul_le_mul (by decide) (W_take g))

private theorem caseI_finish {x p A w : Nat} (px : p ≤ x) (ap : 0 < A)
    (h : p^20 ≤ 2^200*w^2 ∨ (p^3 ≤ 128*A*x^2 ∧ x^11 ≤ 2^200*w^2)) :
    Target p A (x^4*w) := by
  have a1 : 1 ≤ A^18 := Nat.pow_pos ap
  unfold Target
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  change p^28 ≤ 2^400*A^18*(x^8*w^2)
  rcases h with h|⟨h,t⟩
  · calc
      _ = p^8*p^20 := Nat.pow_add p 8 20
      _ ≤ x^8*(2^200*w^2) := Nat.mul_le_mul (Nat.pow_le_pow_left px _) h
      _ = 2^200*(x^8*w^2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2^200 ≤ 2^400*1)
        (Nat.mul_le_mul_left _ a1))
  calc
    _ = (p^3)^9*p := by rw [←Nat.pow_mul,←Nat.pow_succ]
    _ ≤ (128*A*x^2)^9*x := Nat.mul_le_mul (Nat.pow_le_pow_left h 9) px
    _ = 128^9*A^9*(x^8*x^11) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_add x,Nat.mul_assoc (128^9*A^9),←Nat.pow_succ]
    _ ≤ 128^9*A^9*(x^8*(2^200*w^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t)
    _ = (128^9*2^200)*A^9*(x^8*w^2) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ap (by decide)))

/-- Section 6.4, Case I, including both return possibilities. -/
theorem caseI {q p x A : Nat} {t}
    (h : Frame [⟨q,1⟩,⟨p,2⟩] (⟨x,2⟩::t) p) (fp : F p=A*q)
    (al : A < p) (d : p^2 ∣ F x) : Target p A (W (⟨x,2⟩::t)) := by
  have hp : Prime p := h.perfect.good.tail.head.1
  have hq : Prime q := h.perfect.good.head.1
  have hx : Prime x := h.good.head.1
  have pp := Nat.lt_trans (by decide : 0 < 1) hp.1
  have x3 : 3 ≤ x := h.good.head.2.1
  have xo : x%2=1 := h.good.head.2.2.1
  have qo : q%2=1 := h.perfect.good.head.2.2.1
  have px := double_root (by omega : 0 < x) d
  have ap := pos_factor (fp ▸ F_pos p : 0 < A*q)
  have no : ¬x^2 ∣ q+1 := no_double_return x3 xo hp hq qo
    (Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) d)
    (by rw [fp];exact Nat.dvd_mul_left _ _)
  have bal : (q+1)*(F p*(F x*S t)) = 2*(q^1*(p^2*(x^2*N t))) := by
    have b := h.perfect.balance
    change geo q 1*(geo p 2*(geo x 2*S t)) = _ at b
    rw [geo_two,geo_two,show geo q 1 = q+1 by simp [geo,Nat.add_comm]] at b
    exact b
  have xd : x^2 ∣ (q+1)*S t := by
    have dv : x^2 ∣ (q+1)*(F p*(F x*S t)) := by
      rw [bal]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _) _
    rw [fp,show (q+1)*(A*q*(F x*S t))=A*(q*(F x*((q+1)*S t))) by ac_rfl] at dv
    have na := prime_coprime hx (Nat.not_dvd_of_pos_of_lt ap (show A < x by omega))
    have nq : ¬x ∣ q := by
      intro z
      have e := (hq.2 x z).resolve_left (by omega)
      have dist := (List.nodup_cons.mp h.perfect.distinct).1
      exact dist (by simp [e])
    have gf := geo_coprime x 2
    rw [geo_two] at gf
    exact cancel_left gf (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx nq))
      (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one na) dv))
  have xs : x ∣ S t := by
    by_cases nd : x ∣ S t
    · exact nd
    rw [Nat.mul_comm] at xd
    exact False.elim (no (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx nd)) xd))
  have f := h.move
  change Frame _ t (min p x) at f
  rw [Nat.min_eq_left px] at f
  change Target p A (x^4*W t)
  apply caseI_finish px ap
  apply caseI_external f (by simp) px pp hx xs
  intro ns
  have ret : x ∣ q+1 := by
    by_cases r : x ∣ q+1
    · exact r
    exact False.elim (ns (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx r)) xd))
  obtain ⟨B,fb⟩ := d
  rw [Nat.mul_comm] at fb
  exact caseI_return (by omega) pp ap fb fp ret

end OPN
