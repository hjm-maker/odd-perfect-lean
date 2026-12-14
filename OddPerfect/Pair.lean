import OddPerfect.PairEasy

namespace OPN

set_option exponentiation.threshold 5000

private theorem pair_external {q p x y A G : Nat} {t : List Row}
    (h : Perfect (⟨q,1⟩::⟨p,2⟩::⟨x,2⟩::⟨y,2⟩::t))
    (fp : F p=A*q) (fy : F y=G*p) (ax : A < x) :
    x^2 ∣ (q+1)*(G*S t) := by
  have hx : Prime x := h.good.tail.tail.head.1
  have hp : Prime p := h.good.tail.head.1
  have hq : Prime q := h.good.head.1
  have ap := pos_factor (fp ▸ F_pos p : 0 < A*q)
  have b := h.balance
  change geo q 1*(geo p 2*(geo x 2*(geo y 2*S t))) =
    2*(q^1*(p^2*(x^2*(y^2*N t)))) at b
  rw [geo_two,geo_two,geo_two,show geo q 1=q+1 by simp [geo,Nat.add_comm],fp,fy] at b
  have div : x^2 ∣ A*(q*(p*(F x*((q+1)*(G*S t))))):= by
    rw [show A*(q*(p*(F x*((q+1)*(G*S t)))))=(q+1)*(A*q*(F x*(G*p*S t))) by ac_rfl,b]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _) _
  have nq : ¬x ∣ q := by
    intro d
    have e := (hq.2 _ d).resolve_left (Nat.ne_of_gt hx.1)
    exact (List.nodup_cons.mp h.distinct).1 (by simp [e])
  have np : ¬x ∣ p := by
    intro d
    have e := (hp.2 _ d).resolve_left (Nat.ne_of_gt hx.1)
    exact (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).1 (by simp [e])
  have xf := geo_coprime x 2
  rw [geo_two] at xf
  exact cancel_left xf (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx np))
    (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx nq))
    (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hx
      (Nat.not_dvd_of_pos_of_lt ap ax))) div)))

private theorem pair_hard {p q A u v B C t : Nat} {l : List Row}
    (h : Frame [⟨q,1⟩,⟨p,2⟩] (⟨u,2⟩::⟨v,2⟩::l) p)
    (f : Frame [⟨v,2⟩,⟨u,2⟩,⟨q,1⟩,⟨p,2⟩] l u)
    (uv : u < v) (pp : 0 < p) (ap : 0 < A) (tp : 0 < t)
    (fb : F u=B*p) (fc : F v=C*p) (fp : F p=A*q) (ret : v ∣ q+1)
    (off : Offset u v p t) (pv : p*t ≤ 2*v) (vp : v ≤ 2*p*t)
    (s : 128*A*t*u < p) (ext : v ∣ S l) :
    Target p A ((u*v)^4*W l) := by
  have hu : Prime u := h.good.head.1
  have hv : Prime v := h.good.tail.head.1
  have hp : Prime p := h.perfect.good.tail.head.1
  have hq : Prime q := h.perfect.good.head.1
  have u3 : 3 ≤ u := h.good.head.2.1
  have uo : u%2=1 := h.good.head.2.2.1
  have qo : q%2=1 := h.perfect.good.head.2.2.1
  have no := no_double_return u3 uo hp hq qo
    (by rw [fb];exact Nat.dvd_mul_left _ _) (by rw [fp];exact Nat.dvd_mul_left _ _)
  have pu : p ≤ 2*u^2 := Nat.le_trans (Nat.le_of_dvd (F_pos u)
    (by rw [fb];exact Nat.dvd_mul_left _ _)) (F_upper (by omega))
  have au : A < u := by
    have d : 128*A*u < 2*u^2 := by
      have v := Nat.mul_le_mul_right u (Nat.mul_le_mul_left (128*A) tp)
      rw [Nat.mul_one] at v
      omega
    rw [Nat.pow_two,←Nat.mul_assoc 2] at d
    have := Nat.lt_of_mul_lt_mul_right d
    omega
  have dv := pair_external h.perfect fp fc au
  obtain ⟨h1,h2,b⟩ := pair_reductions hu.1 ap tp fb fp ret off pv s
  have du := second_external hu hu.1 hv.1 pp ap tp fb fc fp off vp s h1 b no dv
  have p2 : p ≤ 2*v := Nat.le_trans (by simpa using Nat.mul_le_mul_left p tp) pv
  have w := pair_supply f (by simp) hu hv uv pu p2 du ext
  apply last_target pp ap h1 h2 pv
  rcases w with x|x
  · left
    calc
      _ = (u*v)^8*((u*v)^4*u^10) := by rw [←Nat.mul_assoc,←Nat.pow_add]
      _ ≤ (u*v)^8*(2^230*W l^2) := Nat.mul_le_mul_left _ x
      _ = _ := by rw [Nat.mul_pow ((u*v)^4),←Nat.pow_mul,Nat.mul_left_comm ((u*v)^8)]
  · right
    calc
      _ = (u*v)^32*((u*v)^16*p^23) := by rw [←Nat.mul_assoc,←Nat.pow_add]
      _ ≤ (u*v)^32*(2^920*W l^8) := Nat.mul_le_mul_left _ x
      _ = _ := by rw [Nat.mul_pow ((u*v)^4),←Nat.pow_mul,Nat.mul_left_comm ((u*v)^32)]

/-- Section 6.6, Case III. The full estimate from the row hypotheses. -/
theorem caseIII {p q A u v : Nat} {l : List Row}
    (h : Frame [⟨q,1⟩,⟨p,2⟩] (⟨u,2⟩::⟨v,2⟩::l) p)
    (fp : F p=A*q) (al : 2^19*A < p) (uv : u < v)
    (du : p ∣ F u) (dv : p ∣ F v) :
    Target p A (W (⟨u,2⟩::⟨v,2⟩::l)) := by
  have hp : Prime p := h.perfect.good.tail.head.1
  have hq : Prime q := h.perfect.good.head.1
  have pp := Nat.lt_trans (by decide : 0 < 1) hp.1
  have ap := pos_factor (fp ▸ F_pos p : 0 < A*q)
  have hv : Prime v := h.good.tail.head.1
  have u3 : 3 ≤ u := h.good.head.2.1
  have v3 : 3 ≤ v := h.good.tail.head.2.1
  have vo : v%2=1 := h.good.tail.head.2.2.1
  have qo : q%2=1 := h.perfect.good.head.2.2.1
  have g := h.move.move
  change Frame _ l (min (min p u) v) at g
  rw [Nat.min_eq_left (by omega : min p u ≤ v)] at g
  change Target p A (u^4*(v^4*W l))
  rw [←Nat.mul_assoc,←Nat.mul_pow]
  by_cases close : p ≤ 8*u
  · exact pair_close g (by simp) ap pp uv close
  rw [Nat.min_eq_right (by omega : u ≤ p)] at g
  obtain ⟨t,tp,off,pv,vp⟩ := pair_offset hp uv (by omega) du dv
  have p2 : p ≤ 2*v := Nat.le_trans (by simpa using Nat.mul_le_mul_left p tp) pv
  have pu : p ≤ 2*u^2 := Nat.le_trans (Nat.le_of_dvd (F_pos u) du) (F_upper (by omega))
  have no := no_double_return v3 vo hp hq qo dv (by rw [fp];exact Nat.dvd_mul_left _ _)
  obtain ⟨B,fb⟩ := du
  obtain ⟨C,fc⟩ := dv
  rw [Nat.mul_comm] at fb fc
  have bp := pos_factor (fb ▸ F_pos u : 0 < B*p)
  have bv : B < v := by
    have r := F_upper (by omega : 2 ≤ u)
    rw [fb] at r
    have e : B < u := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact Nat.lt_of_le_of_lt r (by rw [show 2*u^2 = u*(2*u) by grind]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    omega
  have vd : v^2 ∣ (q+1)*S l := by
    have s : Frame [⟨q,1⟩,⟨p,2⟩] (⟨v,2⟩::⟨u,2⟩::l) p := h.perm (List.Perm.swap _ _ _)
    have w := pair_external s.perfect fp fb (by omega)
    rw [Nat.mul_left_comm] at w
    exact cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hv
      (Nat.not_dvd_of_pos_of_lt bp bv))) w
  by_cases ret : v ∣ q+1
  case neg =>
    have d := cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hv ret)) vd
    exact pair_no_return h (by simp) hv pp ap pu p2 (by omega) d
  have ext : v ∣ S l := by
    by_cases e : v ∣ S l
    · exact e
    rw [Nat.mul_comm] at vd
    exact False.elim (no (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hv e)) vd))
  by_cases s : 128*A*t*u < p
  · exact pair_hard h g uv pp ap tp fb fc fp ret off pv vp s ext
  have m : p^2 ≤ 2^8*A*(u*v) := by
    calc
      _ ≤ p*(128*A*t*u) := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      _ = 128*A*u*(p*t) := by ac_rfl
      _ ≤ 128*A*u*(2*v) := Nat.mul_le_mul_left _ pv
      _ = _ := by grind
  exact pair_moderate g (by simp) pp (by omega) ap hv pu p2 m ext

end OPN
