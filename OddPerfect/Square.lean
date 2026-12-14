import OddPerfect.Spacing

namespace OPN

theorem geo_two (p : Nat) : geo p 2 = F p := by simp [geo,F]; grind

/-- If a single other row supplies p², use the congruence below.
The gcd divides p + (x-1)d by the identity p³ = 1 + (p-1)F(p). -/
theorem single_supplier {p x c d T U : Nat} (hp : Prime p) (hp3 : 3 ≤ p) (hx : Prime x)
    (hx3 : 3 ≤ x) (tpos : 0 < T) (eq : geo x c = p^2*d)
    (bal : F p*(geo x c*T) = 2*(p^2*(x^c*U))) : p ≤ 16*T := by
  have pp : 0 < p := by omega
  have dp : 0 < d := pos_factor (a:=d) (b:=p^2) (by rw [Nat.mul_comm,←eq]; exact geo_pos _ _)
  by_cases pl : p ≤ 16*T
  · exact pl
  have xT : x ≤ 16*T := by
    apply Or.resolve_left (spacing (x:=x) (a:=c) (r:=p) (c:=0) hp hx hp hp3 tpos ?_) pl
    rw [Nat.pow_zero,Nat.one_mul,geo, Nat.one_mul,geo_two]
    refine ⟨2*U, ?_⟩
    calc
      _ = F p*(geo x c*T) := by ac_rfl
      _ = _ := by rw [bal]; ac_rfl
  have v : x^c ∣ d*(F p*T) := by
    refine ⟨2*U, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pp : 0 < p^2) ?_⟩
    calc
      _ = F p*((p^2*d)*T) := by ac_rfl
      _ = _ := by rw [←eq,bal]; ac_rfl
  have vd := geo_cancel eq v
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul] at vd
  let g := Nat.gcd (x^c) (F p)
  let z := (x-1)*d
  have gx : g ∣ x^c := Nat.gcd_dvd_left _ _
  have gf : g ∣ F p := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (Nat.ne_of_gt (F_pos _)))
  have zz : g ∣ p+z := by
    have gi : z*p^2+1 = x*x^c := by
      rw [← geo_id (by omega : 1 ≤ x), eq]
      unfold z; ac_rfl
    have u : g ∣ p*(z*p^2+1) := by
      rw [gi]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd gx _) _
    have e : p*(z*p^2+1) = (z*(p-1))*F p + (p+z) := by
      have e1 : (p-1)*F p + 1 = p^3 := by
        have w := geo_id pp 2
        rw [geo_two] at w
        rw [w]; grind
      calc
        _ = z*p^3+p := by grind
        _ = _ := by rw [←e1]; grind
    rw [e] at u
    exact dvd_cut u (Nat.dvd_mul_left_of_dvd gf _)
  have gl := Nat.le_of_dvd (by omega : 0 < p+z) zz
  have zbound : z ≤ p*d := Nat.mul_le_mul_right _ (by omega)
  have pbound : p ≤ p*d := by simpa using Nat.mul_le_mul_left p dp
  have gl' : g ≤ 2*(p*d) := by omega
  have a : x^c ≤ g*T := Nat.le_of_dvd (Nat.mul_pos gp tpos) vd
  have b : p < 4*T := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p*d)
    calc
      _ = geo x c := by rw [eq]; grind
      _ < 2*x^c := geo_upper (by omega) _
      _ ≤ 2*(g*T) := Nat.mul_le_mul_left _ a
      _ ≤ 2*(2*(p*d)*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gl')
      _ = _ := by grind
  omega

/-- A two-supplier estimate at x. Remove a factor L of T coprime to x. -/
private theorem remove_factor {p x c d e T L : Nat}
    (hp : Prime p) (hx : Prime x) (hx3 : 3 ≤ x) (hs : geo x c = p*d)
    (ep : 0 < e) (tp : 0 < T) (cop : Nat.gcd x L = 1)
    (h : x^c ∣ d*(L*(F p*(e*T)))) :
    p ≤ 2*x*d*e*T := by
  have dp := pos_factor (a:=d) (b:=p) (by rw [Nat.mul_comm,←hs]; exact geo_pos _ _)
  have v := cancel_left (Nat.gcd_pow_left_of_gcd_eq_one cop) (geo_cancel hs h)
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul] at v
  have gp := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (m:=x^c) (Nat.ne_of_gt (F_pos p)))
  have b := Nat.le_of_dvd (Nat.mul_pos gp (Nat.mul_pos ep tp)) v
  have g := square_local hp hx hx3 hs
  apply Nat.le_of_mul_le_mul_right _ dp
  calc
    _ = geo x c := hs.symm
    _ ≤ 2*x^c := Nat.le_of_lt (geo_upper (by omega) _)
    _ ≤ 2*(Nat.gcd (x^c) (F p)*(e*T)) := Nat.mul_le_mul_left _ b
    _ ≤ 2*(x*d^2*(e*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)
    _ = _ := by grind

private theorem ordered_pair {p x y a b d e T U : Nat}
    (hp : Prime p) (hx : Prime x) (hx3 : 3 ≤ x)
    (hy : Prime y) (hy3 : 3 ≤ y) (lt : x < y)
    (tp : 0 < T) (hs : geo x a = p*d) (ht : geo y b = p*e)
    (bal : F p*(geo x a*(geo y b*T)) = 2*(p^2*(x^a*(y^b*U)))) :
    p ≤ 32*d*e*T := by
  have dp := pos_factor (a:=d) (b:=p) (by rw [Nat.mul_comm,←hs]; exact geo_pos _ _)
  have ep := pos_factor (a:=e) (b:=p) (by rw [Nat.mul_comm,←ht]; exact geo_pos _ _)
  have w : T ≤ d*e*T := by simpa using Nat.mul_le_mul_right T (Nat.mul_pos dp ep)
  have sp : p ≤ 16*T ∨ y ≤ 16*T := by
    apply spacing (r:=x) (a:=b) (c:=a) hp hy hx hx3 tp
    rw [geo_two]
    refine ⟨2*U,?_⟩
    calc
      _ = F p*(geo x a*(geo y b*T)) := by ac_rfl
      _ = _ := by rw [bal]; ac_rfl
  have div : x^a*y^b ∣ d*(F p*(e*T)) := by
    refine ⟨2*U, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.lt_trans (by decide) hp.1) : 0 < p^2) ?_⟩
    calc
      _ = F p*((p*d)*((p*e)*T)) := by rw [Nat.pow_two]; ac_rfl
      _ = _ := by rw [←hs,←ht,bal]; ac_rfl
  by_cases yt : y ∣ T
  · obtain ⟨v,hv⟩ := yt
    have vp := pos_factor (a:=v) (b:=y) (by rw [Nat.mul_comm,←hv]; exact tp)
    have nd : ¬x ∣ y := by
      intro h
      have := hy.2 x h
      omega
    have h : x^a ∣ d*(y*(F p*(e*v))) := by
      rw [hv] at div
      have div1 := Nat.dvd_trans (Nat.dvd_mul_right _ _) div
      rwa [show d*(y*(F p*(e*v))) = d*(F p*(e*(y*v))) by ac_rfl]
    have a1 := remove_factor hp hx hx3 hs ep vp (prime_coprime hx nd) h
    calc
      _ ≤ 2*x*d*e*v := a1
      _ ≤ 32*y*d*e*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by rw [hv]; ac_rfl
  · rcases sp with k|k
    · rw [Nat.mul_assoc 32 d, Nat.mul_assoc 32]; omega
    have h : y^b ∣ e*(T*(F p*(d*1))) := by
      rw [Nat.mul_one,show e*(T*(F p*d)) = d*(F p*(e*T)) by ac_rfl]
      exact Nat.dvd_trans (Nat.dvd_mul_left _ _) div
    have a1 := remove_factor hp hy hy3 ht dp (by decide : 0 < 1) (prime_coprime hy yt) h
    calc
      _ ≤ 2*y*e*d*1 := a1
      _ ≤ 2*(16*T)*e*d*1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)))
      _ = _ := by rw [Nat.mul_one,show 32 = 2*16 by decide]; ac_rfl

theorem two_suppliers {p x y a b d e T U : Nat}
    (hp : Prime p) (hx : Prime x) (hx3 : 3 ≤ x)
    (hy : Prime y) (hy3 : 3 ≤ y) (ne : x ≠ y)
    (tp : 0 < T) (hs : geo x a = p*d) (ht : geo y b = p*e)
    (bal : F p*(geo x a*(geo y b*T)) = 2*(p^2*(x^a*(y^b*U)))) :
    p ≤ 32*d*e*T := by
  by_cases lt : x < y
  · exact ordered_pair hp hx hx3 hy hy3 lt tp hs ht bal
  · rw [show 32*d*e*T = 32*e*d*T by ac_rfl]
    refine ordered_pair (U:=U) hp hy hy3 hx hx3 (by omega) tp ht hs ?_
    rw [Nat.mul_left_comm (geo y b), Nat.mul_left_comm (y^b)]
    exact bal

private theorem finish_square {p Q M : Nat} (pp : 0 < p)
    (cp : p ≤ 32*Q) (h : F p*(p^2*Q) = 2*M) : p^5 < 64*M := by
  have a : 0 < Q := by omega
  have t : p^2 < F p := by unfold F; omega
  calc
    _ = p*(p^2*p^2) := by grind
    _ ≤ 32*Q*(p^2*p^2) := Nat.mul_le_mul_right _ cp
    _ = p^2*(32*Q*p^2) := by ac_rfl
    _ < F p*(32*Q*p^2) := Nat.mul_lt_mul_of_pos_right t
      (Nat.mul_pos (Nat.mul_pos (by decide) a) (Nat.pow_pos pp))
    _ = 32*(F p*(p^2*Q)) := by ac_rfl
    _ = _ := by rw [h]; omega

theorem square_component
    {l : List Row} (h : Perfect l) {p : Nat} (hm : (⟨p,2⟩ : Row) ∈ l) : p^5 < 64*N l := by
  let t := l.erase (⟨p,2⟩ : Row)
  have perm : l.Perm (⟨p,2⟩::t) := List.perm_cons_erase hm
  have h1 := h.perm perm
  have hp : Prime p := h1.good.head.1
  have h3 : 3 ≤ p := h1.good.head.2.1
  have pp : 0 < p := by omega
  have e : F p*S t = 2*(p^2*N t) := by
    change F p*S t = _
    rw [←geo_two]
    exact h1.balance
  have ee : F p*S t = 2*N l := by rw [e]; exact congrArg (2*·) (prod_perm value perm).symm
  have h2 : p^2 ∣ S t := by
    apply cancel_left (b:=F p)
    · rw [←geo_two]; exact geo_coprime _ _
    rw [e]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have hp2 : p ∣ p^2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _
  obtain ⟨x,hx,dx,ex⟩ := row_supplier hp (Nat.dvd_trans hp2 h2)
  let v := t.erase x
  have ev : t.Perm (x::v) := List.perm_cons_erase hx
  have ok := h1.good.tail x hx
  have h2v := h1.perm (ev.cons _)
  have a : S t = geo x.p x.a * S v := prod_perm sumRow ev
  have b : N t = x.p^x.a * N v := prod_perm value ev
  rw [a,b] at e
  rw [a] at ee
  change geo x.p x.a = p*dx at ex
  by_cases cd : p ∣ dx
  · obtain ⟨d,ed⟩ := cd
    have xd : geo x.p x.a = p^2*d := by rw [ex,ed,Nat.pow_two]; ac_rfl
    have dp := pos_factor (a:=d) (b:=p^2) (by rw [Nat.mul_comm,←xd];exact geo_pos _ _)
    have tp := Nat.lt_of_lt_of_le (N_pos h2v.good.tail.tail) (prod_low v)
    have c := single_supplier hp h3 ok.1 ok.2.1 tp xd e
    have r : S v ≤ d*S v := by simpa using Nat.mul_le_mul_right (S v) dp
    refine finish_square (Q:=d*S v) pp (by omega) ?_
    rw [xd,Nat.mul_assoc (p^2)] at ee
    exact ee
  · have vd : p ∣ S v := by
      rw [a,ex,Nat.pow_two,Nat.mul_assoc] at h2
      exact (hp.split (Nat.dvd_of_mul_dvd_mul_left pp h2)).resolve_left cd
    obtain ⟨y,hy,dy,ey⟩ := row_supplier hp vd
    let w := v.erase y
    have ew : v.Perm (y::w) := List.perm_cons_erase hy
    have oky := h2v.good.tail.tail y hy
    have ne : x.p ≠ y.p := by
      have nd := (List.nodup_cons.mp (List.nodup_cons.mp h2v.distinct).2).1
      exact fun eq => nd (List.mem_map.mpr ⟨y,hy,eq.symm⟩)
    have g : Good w := (h2v.perm ((ew.cons x).cons _)).good.tail.tail.tail
    have tp := Nat.lt_of_lt_of_le (N_pos g) (prod_low w)
    have s : S v = geo y.p y.a*S w := prod_perm sumRow ew
    have n : N v = y.p^y.a*N w := prod_perm value ew
    rw [s,n] at e
    have z := two_suppliers hp ok.1 ok.2.1 oky.1 oky.2.1 ne tp ex ey e
    refine finish_square (Q:=dx*dy*S w) pp (by rw [←Nat.mul_assoc, ←Nat.mul_assoc]; exact z) ?_
    change geo y.p y.a = p*dy at ey
    rw [s,ex,ey] at ee
    rw [←ee,Nat.pow_two]
    ac_rfl

end OPN
