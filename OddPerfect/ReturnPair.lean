import OddPerfect.CaseIII
import OddPerfect.Supply

namespace OPN

def Offset (u v p t : Nat) : Prop := v=t*p+u ∨ t*p=v+u+1

theorem pair_offset {u v p : Nat} (hp : Prime p) (uv : u < v) (small : 8*u < p)
    (du : p ∣ F u) (dv : p ∣ F v) :
    ∃ t, 0 < t ∧ Offset u v p t ∧ p*t ≤ 2*v ∧ v ≤ 2*p*t := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uv)
  have d : p ∣ k*(u+v+1) := by
    apply dvd_cut (a:=F u) _ du
    rw [show F u+k*(u+v+1)=F v by rw [hk];unfold F;grind]
    exact dv
  rcases hp.split d with ⟨t,e⟩|⟨t,e⟩
  · have tp := pos_factor (a:=t) (b:=p) (by rw [Nat.mul_comm,←e];omega)
    refine ⟨t,tp,.inl (by rw [Nat.mul_comm t];omega),by omega,?_⟩
    have := Nat.mul_le_mul_left p tp
    rw [Nat.mul_assoc]
    omega
  · have tp := pos_factor (a:=t) (b:=p) (by rw [Nat.mul_comm,←e];omega)
    exact ⟨t,tp,.inr (by rw [Nat.mul_comm t];omega),by omega,by rw [Nat.mul_assoc];omega⟩

/-- A positive quotient w replaces the signed quotient in (6.11).
Kp+D is divisible by v, where K=B+t+t² and D=(1+A)t²-1. -/
private theorem quotient {u v p A B t K L : Nat}
    (fb : F u=B*p) (ret : v ∣ F p+A) (off : Offset u v p t)
    (ek : K=B+t+t^2) (el : L+1=(1+A)*t^2) : v ∣ K*p+L := by
  have div := Nat.dvd_mul_left_of_dvd ret (t^2)
  have base : K*p+L+(t*p)^2+1 = t^2*(F p+A)+t*p+B*p := by
    rw [ek]
    unfold F
    grind
  rcases off with d|d
  · have e : B*p+t*p+v*(t*p)=(t*p)^2+1+v*(u+1) := by
      rw [←fb,d];unfold F;grind
    have a : K*p+L+v*(t*p) = t^2*(F p+A)+v*(u+1) := by omega
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right v (t*p))).mpr
    rw [a]
    exact Nat.dvd_add div (Nat.dvd_mul_right _ _)
  · have e : (t*p)^2+1=B*p+t*p+v*(t*p+u) := by
      rw [←fb,d];unfold F;grind
    have a : K*p+L+v*(t*p+u) = t^2*(F p+A) := by omega
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right v (t*p+u))).mpr
    rw [a]
    exact div

private theorem quotient_remainder {u v p B t K L w : Nat}
    (fb : F u=B*p) (off : Offset u v p t) (e : K*p+L=v*w)
    (nz : t*L < K*u) :
    ∃ j, 0 < j ∧ j*v ≤ K*(u+1)+t*L ∧
      (u ∣ B*L+j ∨ u+1 ∣ B*L-j) := by
  have ew : K*F u+B*L = w*B*v := by
    rw [fb,show K*(B*p)+B*L = B*(K*p+L) by grind,e]
    ac_rfl
  rcases off with d|d
  · have eq : K*v+t*L = t*w*v+K*u := by
      calc
        _ = t*(K*p+L)+K*u := by rw [d];grind
        _ = _ := by rw [e];grind
    have kt : t*w < K := Nat.lt_of_mul_lt_mul_right (a:=v) (by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt kt)
    have eq1 : j*v+t*L=K*u := by
      rw [hj,Nat.add_mul] at eq
      rw [hj];omega
    refine ⟨j,by omega,by rw [Nat.mul_add K,Nat.mul_one];omega,.inl ?_⟩
    have q : j*F u+B*L=w*B*u := by
      have e1 : w*B*v=t*w*F u+w*B*u := by rw [d,fb];grind
      rw [hj,Nat.add_mul,e1] at ew
      omega
    apply dvd_cut (a:=u*(j*(u+1)))
    · rw [show u*(j*(u+1))+(B*L+j)=j*F u+B*L by unfold F;grind,q]
      exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right _ _
  · have eq : t*w*v = K*v+K*(u+1)+t*L := by
      calc
        _ = t*(K*p+L) := by rw [e];ac_rfl
        _ = _ := by rw [show t*(K*p+L) = K*(t*p)+t*L by grind,d];grind
    have kt : K < t*w := Nat.lt_of_mul_lt_mul_right (a:=v) (by rw [Nat.mul_add K,Nat.mul_one] at eq;omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt kt)
    rw [hj,Nat.add_mul] at eq
    refine ⟨j,by omega,by omega,.inr ?_⟩
    have q : B*L+w*B*(u+1)=j*F u := by
      have e1 : w*B*v+w*B*(u+1)=t*w*F u := by
        rw [fb,show t*w*(B*p) = w*B*(t*p) by ac_rfl,d];grind
      rw [hj,Nat.add_mul] at e1
      omega
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left (u+1) (w*B))).mpr
    by_cases jl : j ≤ B*L
    · rw [show B*L-j+w*B*(u+1)=(j*u)*(u+1) by
        rw [show F u = u*(u+1)+1 by unfold F;grind,Nat.mul_add j,Nat.mul_one,←Nat.mul_assoc] at q
        omega]
      exact Nat.dvd_mul_left _ _
    · rw [show B*L-j=0 by omega,Nat.zero_add]
      exact Nat.dvd_mul_left _ _

private theorem small_offset {p u A t : Nat}
    (pu : p ≤ 2*u^2) (s : 128*A*t*u < p) : 64*(A*t) < u := by
  apply Nat.lt_of_mul_lt_mul_right (a:=2*u)
  rw [show 64*(A*t)*(2*u)=128*A*t*u by grind,show u*(2*u)=2*u^2 by grind]
  omega

private theorem short_quotient {u v p A B t K L j : Nat}
    (up : 0 < u) (ap : 0 < A) (tp : 0 < t) (jp : 0 < j)
    (ek : K=B+t+t^2) (el : L+1=(1+A)*t^2)
    (pv : p*t ≤ 2*v) (s : 128*A*t*u < p) (ua : 64*(A*t) < u)
    (jl : j*v ≤ K*(u+1)+t*L) :
    j*v ≤ 4*B*u ∧ j < B ∧ t^2 < B := by
  have l1 : t*L ≤ t^2*u := by
    calc
      _ ≤ t*((1+A)*t^2) := Nat.mul_le_mul_left _ (by omega)
      _ = t^2*((1+A)*t) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right t ap
        rw [Nat.add_mul,Nat.one_mul]
        omega)
  have l2 : K*(u+1) ≤ 2*(B*u)+4*(t^2*u) := by
    calc
      _ ≤ (B+2*t^2)*(2*u) := Nat.mul_le_mul
        (by have r : t ≤ t^2 := by simpa using Nat.pow_le_pow_right tp (by decide : 1 ≤ 2)
            omega) (by omega)
      _ = _ := by grind
  have l3 : 64*(t^2*u) < v := by
    have t1 : 128*(t^2*u) ≤ 128*A*t*u*t := by
      rw [show 128*A*t*u*t=128*((t^2*u)*A) by grind]
      exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left (t^2*u) ap)
    have := Nat.mul_lt_mul_of_pos_right s tp
    omega
  have v1 : v ≤ j*v := by simpa using Nat.mul_le_mul_right v jp
  have js : j*v ≤ 4*B*u := by rw [Nat.mul_assoc];omega
  have t1 : u ≤ t^2*u := by simpa using Nat.mul_le_mul_right u (Nat.pow_pos tp (n:=2))
  have j1 : j < B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=4*u)
    rw [←Nat.mul_assoc B,Nat.mul_comm B 4]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 4*u < v) jp) js
  have b1 : t^2 < B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=u)
    rw [Nat.mul_assoc] at js
    omega
  exact ⟨js,j1,b1⟩

/-- The two size restrictions in the hard return branch of §6.6. -/
theorem pair_reductions {u v p q A B t : Nat}
    (hu : 2 ≤ u) (ap : 0 < A) (tp : 0 < t)
    (fb : F u=B*p) (fp : F p=A*q) (ret : v ∣ q+1) (off : Offset u v p t)
    (pv : p*t ≤ 2*v) (s : 128*A*t*u < p) :
    p^2*t ≤ 16*u^3 ∧ p ≤ 6*A*t^2*u ∧ t^2 < B := by
  have up : 0 < u := by omega
  have ub : B*p ≤ 2*u^2 := by rw [←fb];exact F_upper hu
  have bp := pos_factor (fb ▸ F_pos u : 0 < B*p)
  have pu := Nat.le_trans (by simpa using Nat.mul_le_mul_right p bp : p ≤ B*p) ub
  have ua := small_offset pu s
  let K := B+t+t^2
  let L := (1+A)*t^2-1
  have la : 2 ≤ (1+A)*t^2 := Nat.le_trans (by omega : 2 ≤ 1+A)
    (by simpa using Nat.mul_le_mul_left (1+A) (Nat.pow_pos tp (n:=2)))
  have el : L+1=(1+A)*t^2 := Nat.sub_add_cancel (by omega)
  have rd : v ∣ F p+A := by rw [fp,←Nat.mul_succ];exact Nat.dvd_mul_left_of_dvd ret _
  obtain ⟨w,ew⟩ := quotient (K:=K) fb rd off rfl el
  have nz : t*L < K*u := by
    calc
      _ ≤ t*((1+A)*t^2) := Nat.mul_le_mul_left _ (by omega)
      _ = t^2*((1+A)*t) := by ac_rfl
      _ < t^2*u := Nat.mul_lt_mul_of_pos_left (by
        have := Nat.mul_le_mul_right t ap
        rw [Nat.add_mul,Nat.one_mul];omega) (Nat.pow_pos tp)
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold K;omega)
  obtain ⟨j,jp,jv,jd⟩ := quotient_remainder fb off ew nz
  obtain ⟨js,j1,b1⟩ := short_quotient up ap tp jp rfl el pv s ua jv
  have r : p^2*t ≤ 16*u^3 := by
    have v1 : v ≤ j*v := by simpa using Nat.mul_le_mul_right v jp
    calc
      _ = (p*t)*p := by grind
      _ ≤ (8*B*u)*p := Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc 8];rw [Nat.mul_assoc 4] at js;omega)
      _ = 8*(B*p)*u := by grind
      _ ≤ 8*(2*u^2)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ub)
      _ = _ := by grind
  have bl : B ≤ B*L := by simpa using Nat.mul_le_mul_left B (show 1 ≤ L by omega)
  have l : u ≤ B*(L+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    rcases jd with a|a
    · have := Nat.le_of_dvd (by omega : 0 < B*L+j) a;omega
    have := Nat.le_of_dvd (by omega : 0 < B*L-j) a;omega
  refine ⟨r,?_,b1⟩
  apply Nat.le_of_mul_le_mul_right _ up
  calc
    _ ≤ p*(B*(L+1)) := Nat.mul_le_mul_left _ l
    _ = (B*p)*((1+A)*t^2) := by rw [el];ac_rfl
    _ ≤ (2*u^2)*((3*A)*t^2) := Nat.mul_le_mul ub (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by grind

private theorem pair_congruence {p u v B C t : Nat} (pp : 0 < p)
    (fb : F u=B*p) (fc : F v=C*p) (d : u ∣ C) (off : Offset u v p t) :
    (u ∣ B^2+t^2+t*B) ∨ (∃ m, u ∣ m ∧ m+t*B=B^2+t^2) := by
  have ux := Nat.dvd_mul_left_of_dvd d B
  have f : B*p=u*(u+1)+1 := by rw [←fb];unfold F;grind
  rcases off with h|h
  · have c : C=B+t^2*p+t+2*t*u := by
      apply Nat.eq_of_mul_eq_mul_right pp
      rw [←fc,h,show (B+t^2*p+t+2*t*u)*p=B*p+(t^2*p+t+2*t*u)*p by grind,←fb]
      unfold F;grind
    have e : B*C = u*(t^2*(u+1)+2*B*t)+(B^2+t^2+t*B) := by
      rw [c,show B*(B+t^2*p+t+2*t*u)=B^2+t^2*(B*p)+t*B+2*t*B*u by grind,f]
      grind
    rw [e] at ux
    exact .inl (dvd_cut ux (Nat.dvd_mul_right _ _))
  · have c : C+t+2*t*u=B+t^2*p := by
      apply Nat.eq_of_mul_eq_mul_right pp
      rw [show (C+t+2*t*u)*p=C*p+t*p+2*(t*p)*u by grind,←fc,
        show (B+t^2*p)*p=B*p+(t*p)^2 by grind,←fb,h]
      unfold F;grind
    have e : B*C+t*B+2*t*B*u=B^2+t^2+u*(t^2*(u+1)) := by
      calc
        _ = B*(C+t+2*t*u) := by grind
        _ = B^2+t^2*(B*p) := by rw [c];grind
        _ = _ := by rw [f];grind
    have d2 : t*B ≤ B^2+t^2 := by
      by_cases bt : t ≤ B
      · have := Nat.mul_le_mul_right B bt;rw [←Nat.pow_two] at this;omega
      have := Nat.mul_le_mul_left t (show B ≤ t by omega);rw [←Nat.pow_two] at this;omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le d2
    have z : u ∣ u*(t^2*(u+1))+m := by
      rw [show u*(t^2*(u+1))+m=B*C+2*t*B*u by omega]
      exact Nat.dvd_add ux (Nat.dvd_mul_left _ _)
    exact .inr ⟨m,dvd_cut z (Nat.dvd_mul_right _ _),by omega⟩

private theorem small_K {u A t B : Nat} (ap : 0 < A) (tp : 0 < t) (bt : t^2 < B)
    (d : u ∣ D A B)
    (e : (u ∣ B^2+t^2+t*B) ∨ (∃ m, u ∣ m ∧ m+t*B=B^2+t^2)) :
    u ≤ 6*A*t*B := by
  have t2 : t ≤ t^2 := by simpa using Nat.pow_le_pow_right tp (by decide : 1 ≤ 2)
  have tB : B ≤ t*B := by simpa using Nat.mul_le_mul_right B tp
  have a1 := Nat.mul_le_mul_right (t*B) ap
  have v1 := Nat.mul_le_mul_left (1+A) (show t^2 ≤ t*B by omega)
  have v2 := Nat.mul_le_mul_right (t*B) (show 2 ≤ 1+A by omega)
  have v3 := Nat.mul_le_mul_right (t*B) (show 1+A ≤ 2*A by omega)
  have c : D A B = 1+B+(1+A)*B^2 := rfl
  rw [Nat.mul_assoc 2] at v3
  rw [Nat.mul_assoc 6,Nat.mul_assoc 6,Nat.mul_assoc A]
  rcases e with g|⟨m,gm,em⟩
  · have a := Nat.dvd_mul_left_of_dvd g (1+A)
    have n : D A B < (1+A)*(B^2+t^2+t*B) := by
      rw [Nat.mul_add,Nat.mul_add];omega
    obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt n)
    rw [ex] at a
    have xl := Nat.le_of_dvd (by omega : 0 < x) (dvd_cut a d)
    rw [Nat.mul_add,Nat.mul_add] at ex
    omega
  · have a := Nat.dvd_mul_left_of_dvd gm (1+A)
    have z := congrArg ((1+A)*·) em
    simp only [Nat.mul_add] at z
    have n : (1+A)*m < D A B := by omega
    obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt n)
    rw [ex] at d
    have xl := Nat.le_of_dvd (by omega : 0 < x) (dvd_cut d a)
    omega

/-- Section 6.6. The smaller square also needs an external prime factor. -/
theorem second_external {u v p q A B C t R : Nat}
    (hu : Prime u) (u2 : 2 ≤ u) (v2 : 2 ≤ v) (pp : 0 < p) (ap : 0 < A) (tp : 0 < t)
    (fb : F u=B*p) (fc : F v=C*p) (fp : F p=A*q) (off : Offset u v p t)
    (pv : v ≤ 2*p*t) (s : 128*A*t*u < p) (h1 : p^2*t ≤ 16*u^3) (bt : t^2 < B)
    (no : ¬u^2 ∣ q+1) (d : u^2 ∣ (q+1)*(C*R)) : u ∣ R := by
  have non : ¬u^2 ∣ C := by
    intro dv
    have cp := pos_factor (fc ▸ F_pos v : 0 < C*p)
    have x : u^2 ≤ 8*t^2*p := by
      apply Nat.le_trans (Nat.le_of_dvd cp dv)
      apply Nat.le_of_mul_le_mul_right _ pp
      rw [←fc]
      exact Nat.le_trans (F_upper v2) (Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pv 2)) (Nat.le_of_eq (by grind)))
    have low : p ≤ 128*t*u := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pp tp)
      calc
        _ = p^2*t := by grind
        _ ≤ 16*u^3 := h1
        _ = 16*u^2*u := by grind
        _ ≤ 16*(8*t^2*p)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x)
        _ = _ := by grind
    exact (Nat.not_le_of_lt s) (Nat.le_trans low (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simpa using Nat.mul_le_mul_left 128 ap))))
  by_cases done : u ∣ R
  · exact done
  rw [←Nat.mul_assoc,Nat.mul_comm _ R] at d
  have z := cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu done)) d
  have uc : u ∣ C := by
    by_cases b : u ∣ C
    · exact b
    rw [Nat.mul_comm] at z
    exact False.elim (no (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu b)) z))
  have uq : u ∣ q+1 := by
    by_cases b : u ∣ q+1
    · exact b
    exact False.elim (non (cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hu b)) z))
  have dd : u ∣ D A B := by
    have w := Nat.dvd_mul_left_of_dvd uq (B^2*A)
    rw [expansion fb fp] at w
    have z1 := dvd_cut w (Nat.dvd_mul_right_of_dvd
      (show u ∣ u^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) _)
    rw [Nat.add_comm] at z1
    exact dvd_cut z1 (Nat.dvd_mul_left _ _)
  have a := small_K ap tp bt dd (pair_congruence pp fb fc uc off)
  have low : p ≤ 12*A*t*u := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < u)
    calc
      _ ≤ p*(6*A*t*B) := Nat.mul_le_mul_left _ a
      _ = 6*A*t*F u := by rw [fb];ac_rfl
      _ ≤ 6*A*t*(2*u^2) := Nat.mul_le_mul_left _ (F_upper u2)
      _ = _ := by grind
  rw [Nat.mul_assoc 12,Nat.mul_assoc 12] at low
  rw [Nat.mul_assoc 128,Nat.mul_assoc 128] at s
  omega

end OPN
