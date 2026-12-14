import OddPerfect.Mixed

namespace OPN

set_option exponentiation.threshold 5000

private theorem mixed_internal {a t y u p d A B G}
    (f : Frame a (y::t) (min p u)) (hc : Band y.a d)
    (pp : 0 < p) (up : 0 < u) (ap : 0 < A) (bp : 0 < B) (gp : 0 < G)
    (py : p ≤ 2*y.p^y.a) (pu : p ≤ 2*u^2) (div : u ∣ A*G) :
    p^d ≤ 2^300*A^18*B^4*G^15*W t^2 := by
  have base : p^7 ≤ 2^7*A^18*B^4*G^15 := by
    have ul := Nat.le_of_dvd (Nat.mul_pos ap gp) div
    calc
      _ ≤ (2*u^2)^7 := Nat.pow_le_pow_left pu _
      _ = 2^7*u^14 := by rw [Nat.mul_pow,←Nat.pow_mul]
      _ ≤ 2^7*(A*G)^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ul _)
      _ ≤ _ := by
        rw [Nat.mul_pow,←Nat.mul_assoc]
        have g : 2^7*A^14 ≤ 2^7*A^18*B^4 := Nat.le_trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ap (by decide : 14 ≤ 18)))
          (by simpa using Nat.mul_le_mul_left (2^7*A^18) (Nat.pow_pos bp (n:=4)))
        exact Nat.mul_le_mul g (Nat.pow_le_pow_right gp (by decide))
  have extra : p^(d-7) ≤ 2^26*W t^2 := by
    by_cases k : d ≤ 7
    · rw [show d-7=0 by omega,Nat.pow_zero]
      exact Nat.mul_pos (by decide) (Nat.pow_pos (W_pos f.good.tail))
    have c : y.a=4 ∧ d=9 := by unfold Band at hc;omega
    rw [c.1] at py
    have small : p ≤ 2*(min (min p u) y.p)^4 := by
      have p4 : p ≤ p^4 := by simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 4)
      have u4 := Nat.pow_le_pow_right up (by decide : 2 ≤ 4)
      simp only [Nat.min_def]
      split <;> split <;> omega
    have v := Nat.pow_le_pow_left small 2
    rw [Nat.mul_pow,←Nat.pow_mul] at v
    rw [c.2]
    apply Nat.le_trans v
    apply Nat.le_trans (Nat.mul_le_mul_left _ (growth0 _ f.move (Nat.le_refl _)))
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  calc
    _ ≤ p^(7+(d-7)) := Nat.pow_le_pow_right pp (by omega)
    _ = p^7*p^(d-7) := Nat.pow_add _ _ _
    _ ≤ 2^7*A^18*B^4*G^15*(2^26*W t^2) := Nat.mul_le_mul base extra
    _ = (2^7*2^26)*A^18*B^4*G^15*W t^2 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

private theorem mixed_finish {p A B G u d y w : Nat} (hc : Band y d)
    {r : Nat} (rp : 0 < r) (gp : 0 < G) (fu : B*p ≤ 2*u^2)
    (fy : G*p ≤ 2*r^y) (v : p^d ≤ 2^300*A^18*B^4*G^15*w^2) :
    Target p A (u^4*(r^(13*y-22)*w)) := by
  let j := 24-d
  have sj : 15 ≤ j ∧ j ≤ 20 := by unfold Band at hc;unfold j;omega
  have e : j+4+d = 28 := by unfold j;omega
  have gw : y*j ≤ (13*y-22)*2 := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hy,rfl⟩
    · decide
    · decide
    · change y*20 ≤ _
      omega
  have y1 : p^j*G^15 ≤ 2^j*(r^(13*y-22))^2 := by
    calc
      _ ≤ p^j*G^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right gp sj.1)
      _ = (G*p)^j := by rw [Nat.mul_pow,Nat.mul_comm]
      _ ≤ (2*r^y)^j := Nat.pow_le_pow_left fy _
      _ ≤ _ := by
        rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp gw)
  have u1 : p^4*B^4 ≤ 2^4*(u^4)^2 := by
    rw [Nat.mul_comm,←Nat.mul_pow,←Nat.pow_mul,show u^(4*2)=(u^2)^4 from Nat.pow_mul _ 2 4,←Nat.mul_pow]
    exact Nat.pow_le_pow_left fu 4
  unfold Target
  apply pow_compare (n:=2) (by decide)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  change p^28 ≤ 2^400*A^18*((u^4)^2*((r^(13*y-22))^2*w^2))
  calc
    _ = p^j*p^4*p^d := by rw [←Nat.pow_add,←Nat.pow_add,e]
    _ ≤ p^j*p^4*(2^300*A^18*B^4*G^15*w^2) := Nat.mul_le_mul_left _ v
    _ = (2^300*A^18)*((p^4*B^4)*((p^j*G^15)*w^2)) := by ac_rfl
    _ ≤ (2^300*A^18)*((2^4*(u^4)^2)*((2^j*(r^(13*y-22))^2)*w^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul u1 (Nat.mul_le_mul_right _ y1))
    _ = (2^300*2^4*2^j)*A^18*((u^4)^2*((r^(13*y-22))^2*w^2)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) sj.2)) (by decide)))

/-- Section 6.5, Case II. A square and a higher power supply p. -/
theorem caseII {q p u A : Nat} {t : List Row} {y : Row}
    (h : Frame [⟨q,1⟩,⟨p,2⟩] (⟨u,2⟩::y::t) p) (fp : F p=A*q)
    (du : p ∣ F u) (dy : p ∣ sumRow y) (high : 4 ≤ y.a) :
    Target p A (W (⟨u,2⟩::y::t)) := by
  have hp : Prime p := h.perfect.good.tail.head.1
  have hq : Prime q := h.perfect.good.head.1
  have hu : Prime u := h.good.head.1
  have pp := Nat.lt_trans (by decide : 0 < 1) hp.1
  have up := Nat.lt_trans (by decide : 0 < 1) hu.1
  have u3 : 3 ≤ u := h.good.head.2.1
  have uo : u%2=1 := h.good.head.2.2.1
  have qo : q%2=1 := h.perfect.good.head.2.2.1
  have ap := pos_factor (fp ▸ F_pos p : 0 < A*q)
  obtain ⟨B,fb⟩ := du
  rw [Nat.mul_comm] at fb
  obtain ⟨G,fg⟩ := dy
  rw [Nat.mul_comm] at fg
  have bp := pos_factor (fb ▸ F_pos u : 0 < B*p)
  have gp := pos_factor (show 0 < G*p by rw [←fg];exact geo_pos _ _)
  have u1 : B*p ≤ 2*u^2 := by rw [←fb];exact F_upper (by omega)
  have y1 : G*p ≤ 2*y.p^y.a := by
    rw [←fg]
    exact Nat.le_of_lt (geo_upper (Nat.le_trans (by decide) h.good.tail.head.2.1) _)
  have pu := Nat.le_trans (by simpa using Nat.mul_le_mul_right p bp : p ≤ B*p) u1
  have py := Nat.le_trans (by simpa using Nat.mul_le_mul_right p gp : p ≤ G*p) y1
  have even := h.move.ordinary _ List.mem_cons_self
  obtain ⟨d,hc⟩ : ∃ d, Band y.a d := by
    by_cases e : y.a=4
    · exact ⟨9,.inl ⟨e,rfl⟩⟩
    by_cases s : y.a=6
    · exact ⟨6,.inr (.inl ⟨s,rfl⟩)⟩
    exact ⟨4,.inr (.inr ⟨by omega,rfl⟩)⟩
  apply mixed_finish hc (by have := h.good.tail.head.2.1;omega : 0 < y.p) gp u1 y1
  by_cases inner : u ∣ A*G
  · exact mixed_internal h.move hc pp up ap bp gp py pu inner
  have no := no_double_return u3 uo hp hq qo
    (by rw [fb];exact Nat.dvd_mul_left _ _) (by rw [fp];exact Nat.dvd_mul_left _ _)
  have ud : u^2 ∣ (q+1)*S t := by
    have w := h.perfect.balance
    change geo q 1*(geo p 2*(geo u 2*(sumRow y*S t))) =
      2*(q^1*(p^2*(u^2*(value y*N t)))) at w
    rw [geo_two,geo_two,show geo q 1 = q+1 by simp [geo,Nat.add_comm],fg,fp] at w
    have v : u^2 ∣ (A*G)*(q*(p*(F u*((q+1)*S t)))) := by
      rw [show A*G*(q*(p*(F u*((q+1)*S t))))=(q+1)*(A*q*(F u*(G*p*S t))) by ac_rfl,w]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _) _
    have nd := h.perfect.distinct
    have nq : ¬u ∣ q := by
      intro z
      have eq := (hq.2 _ z).resolve_left (by omega)
      exact (List.nodup_cons.mp nd).1 (by simp [eq])
    have np : ¬u ∣ p := by
      intro z
      have eq := (hp.2 _ z).resolve_left (by omega)
      exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
    have uf := geo_coprime u 2
    rw [geo_two] at uf
    exact cancel_left uf (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu np))
      (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu nq))
        (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu inner)) v)))
  have alt : u^2 ∣ S t ∨ (u ∣ q+1 ∧ u ∣ S t) := by
    by_cases r : u ∣ q+1
    · refine .inr ⟨r,?_⟩
      by_cases z : u ∣ S t
      · exact z
      rw [Nat.mul_comm] at ud
      exact False.elim (no (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu z)) ud))
    exact .inl (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu r)) ud)
  have c := mixed_tail h.move (by simp) hc pp ap bp py pu hu fb fp alt
  exact Nat.le_trans c (Nat.mul_le_mul_right _
    (by simpa using Nat.mul_le_mul_left (2^300*A^18*B^4) (Nat.pow_pos gp (n:=15))))

end OPN
