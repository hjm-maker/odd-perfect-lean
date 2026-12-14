import OddPerfect.SquareLocal
/-! Bridge from prime-power rows to definitions on natural numbers.
The definition of σ here is literally the sum of divisors up to n. -/
namespace OPN

def divisors (n : Nat) := (List.range (n+1)).filter (fun d => decide (d ∣ n))
def sigma (n : Nat) := (divisors n).sum
def OddPerfect (n : Nat) : Prop := 0 < n ∧ n%2=1 ∧ sigma n = 2*n

def primeTest (n : Nat) : Bool := decide (1 < n) &&
  (divisors n).all (fun d => decide (d = 1 ∨ d = n))
def primeList (n : Nat) := (divisors n).filter primeTest
def mulList : List Nat → Nat
  | [] => 1
  | x::l => x * mulList l
def rad (n : Nat) := mulList (primeList n)

theorem mem_div {n d : Nat} (h : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun a => a.2,fun a => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd h a),a⟩⟩

theorem primeTest_spec (p : Nat) : primeTest p = true ↔ Prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨h,f⟩
    exact ⟨h,fun d hd => f d ((mem_div (by omega : 0 < p)).mpr hd)⟩
  · rintro ⟨h,f⟩
    exact ⟨h,fun d hd => f d ((mem_div (by omega : 0 < p)).mp hd)⟩

theorem div_nodup (n : Nat) : (divisors n).Nodup := List.nodup_range.sublist List.filter_sublist

private theorem same_elements {a b : List Nat} (na : a.Nodup) (nb : b.Nodup)
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons x t => have z := (h x).mpr List.mem_cons_self; simp at z
  | cons x t ih =>
    have perm := List.perm_cons_erase ((h x).mp List.mem_cons_self)
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp na
    obtain ⟨ny,nr⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nb)
    refine (List.Perm.cons x (ih nt nr ?_)).trans perm.symm
    intro y
    have e := (h y).trans perm.mem_iff
    simp only [List.mem_cons] at e
    by_cases eq : y=x
    · subst y; simp [nx,ny]
    · simpa [eq] using e

private theorem sum_perm {a b : List Nat} (e : a.Perm b) : a.sum = b.sum := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ i j => exact i.trans j

private theorem mul_perm {a b : List Nat} (e : a.Perm b) : mulList a = mulList b := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [mulList,mulList,ih]
  | swap => simp only [mulList];ac_rfl
  | trans _ _ i j => exact i.trans j

private theorem sum_append (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem sum_scale (p : Nat) (a : List Nat) : (a.map (p*·)).sum = p*a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.mul_add]

theorem split_divisors {p n : Nat} (hp : Prime p) (np : 0 < n)
    (nd : ¬p ∣ n) (a : Nat) :
    (divisors (p^(a+1)*n)).Perm (divisors n ++ (divisors (p^a*n)).map (p*·)) := by
  have pp : 0 < p := Nat.lt_trans (by decide) hp.1
  have mp := Nat.mul_pos (Nat.pow_pos pp (n:=a)) np
  have eq : p^(a+1)*n = p*(p^a*n) := by rw [Nat.pow_succ]; ac_rfl
  rw [eq]
  apply same_elements (div_nodup _)
  · apply List.nodup_append.mpr
    refine ⟨div_nodup _,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {i j} ne he => ne (Nat.eq_of_mul_eq_mul_left pp he)) (div_nodup _)
    · intro i hi j hj ee
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      exact nd (Nat.dvd_trans (show p ∣ i from ⟨k,ee⟩) ((mem_div np).mp hi))
  intro d
  rw [mem_div (Nat.mul_pos pp mp),List.mem_append,mem_div np,List.mem_map]
  constructor
  · intro h
    by_cases dd : p ∣ d
    · obtain ⟨k,hk⟩ := dd
      rw [hk] at h
      exact .inr ⟨k,(mem_div mp).mpr (Nat.dvd_of_mul_dvd_mul_left pp h),hk.symm⟩
    · have g := Nat.gcd_pow_right_of_gcd_eq_one (k:=a+1)
        (show Nat.gcd d p=1 by rw [Nat.gcd_comm]; exact prime_coprime hp dd)
      rw [←eq] at h
      exact .inl (cancel_left g h)
  · rintro (h|⟨k,hk,rfl⟩)
    · rw [←eq]; exact Nat.dvd_mul_left_of_dvd h _
    exact Nat.mul_dvd_mul_left p ((mem_div mp).mp hk)

theorem sigma_mul {p n : Nat} (hp : Prime p) (np : 0 < n)
    (nd : ¬p ∣ n) (a : Nat) : sigma (p^a*n) = geo p a * sigma n := by
  induction a with
  | zero => simp [geo]
  | succ a ih =>
    unfold sigma at *
    rw [sum_perm (split_divisors hp np nd a),sum_append,sum_scale,ih,geo,Nat.add_mul,
      Nat.one_mul,Nat.mul_assoc]

theorem Prime.dvd_pow {p x a : Nat} (hp : Prime p) (h : p ∣ x^a) : p ∣ x := by
  induction a with
  | zero => have := Nat.eq_one_of_dvd_one h; have := hp.1; omega
  | succ a ih =>
    rw [Nat.pow_succ] at h
    exact (hp.split h).elim ih id

theorem prime_in_rows {p : Nat} (hp : Prime p) {l : List Row} (g : Good l) :
    p ∣ N l ↔ p ∈ l.map Row.p := by
  induction l with
  | nil => simp [N,prod,Nat.ne_of_gt hp.1]
  | cons x l ih =>
    change p ∣ x.p^x.a*N l ↔ _
    rw [List.map_cons,List.mem_cons]
    constructor
    · intro d
      rcases hp.split d with a|a
      · exact .inl ((g.head.1.2 p (hp.dvd_pow a)).resolve_left (Nat.ne_of_gt hp.1))
      exact .inr ((ih g.tail).mp a)
    · rintro (a|a)
      · rw [a]
        have v := Nat.pow_dvd_pow x.p g.head.2.2.2
        rw [Nat.pow_one] at v
        exact Nat.dvd_mul_right_of_dvd v _
      exact Nat.dvd_mul_left_of_dvd ((ih g.tail).mpr a) _

theorem sigma_as_product {l} (g : Good l) (nd : (l.map Row.p).Nodup) : sigma (N l) = S l := by
  induction l with
  | nil => decide
  | cons r l ih =>
    obtain ⟨n,nt⟩ := List.nodup_cons.mp nd
    have c := mt (prime_in_rows g.head.1 g.tail).mp n
    change sigma (r.p^r.a*N l) = geo r.p r.a*S l
    rw [sigma_mul g.head.1 (N_pos g.tail) c, ih g.tail nt]

theorem primeList_perm {l} (g : Good l) (nd : (l.map Row.p).Nodup) :
    (primeList (N l)).Perm (l.map Row.p) := by
    apply same_elements ((div_nodup _).sublist List.filter_sublist) nd
    intro x
    rw [List.mem_filter,mem_div (N_pos g),primeTest_spec]
    constructor
    · rintro ⟨d,p⟩
      exact (prime_in_rows p g).mp d
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact ⟨(prime_in_rows (g _ hr).1 g).mpr h,(g _ hr).1⟩

theorem rad_as_product {l} (g : Good l) (nd : (l.map Row.p).Nodup) : rad (N l) = P l := by
  rw [rad,mul_perm (primeList_perm g nd)]
  clear nd g
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,mulList,ih]; rfl

theorem perfect_iff {l} (g : Good l) (nd : (l.map Row.p).Nodup) :
    OddPerfect (N l) ↔ Perfect l := by
  unfold OddPerfect
  rw [sigma_as_product g nd]
  exact ⟨fun h => ⟨g,nd,h.2.2⟩,fun h => ⟨N_pos g,N_odd g,h.balance⟩⟩

theorem exists_prime (n : Nat) : 1 < n → ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases e : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d,dd,d1,dn⟩ := e
      have b := Nat.le_of_dvd (by omega : 0 < n) dd
      have a : d ≠ 0 := by intro h; subst d; simp at dd;omega
      obtain ⟨p,hp,pd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans pd dd⟩
    refine ⟨n,⟨hn,?_⟩,Nat.dvd_refl _⟩
    intro d hd
    by_cases t : d=1
    · exact .inl t
    exact .inr (Classical.byContradiction fun ne => e ⟨d,hd,t,ne⟩)

private theorem strip {p : Nat} (hp : Prime p) (n : Nat) :
    0 < n → p ∣ n → ∃ a t, 0 < a ∧ 0 < t ∧ t < n ∧ ¬p ∣ t ∧ n = p^a*t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro np ⟨m,hm⟩
    have mp := pos_factor (a:=m) (b:=p) (by rw [Nat.mul_comm,←hm];exact np)
    have lt : m < n := by
      have r := Nat.mul_lt_mul_of_pos_right hp.1 mp
      rw [Nat.one_mul,←hm] at r
      exact r
    by_cases d : p ∣ m
    · obtain ⟨a,t,_,tp,tm,h,e⟩ := ih m lt mp d
      exact ⟨a+1,t,by omega,tp,by omega,h,by rw [hm,e,Nat.pow_succ];ac_rfl⟩
    exact ⟨1,m,by decide,mp,lt,d,by rw [Nat.pow_one,hm]⟩

private theorem odd_factor {p n : Nat} (h : p ∣ n) (ho : n%2=1) : p%2=1 := by
  by_cases e : p%2=0
  · have v := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) h
    omega
  omega

theorem factor_odd (n : Nat) :
    0 < n → n%2=1 → ∃ l, Good l ∧ (l.map Row.p).Nodup ∧ N l = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro np no
    by_cases h : n=1
    · exact ⟨[], by simp [Good], by simp, h.symm⟩
    obtain ⟨p,hp,d⟩ := exists_prime n (by omega)
    obtain ⟨a,t,ap,tp,lt,nt,eq⟩ := strip hp n np d
    have po := odd_factor d no
    have ot := odd_factor (show t ∣ n by rw [eq];exact Nat.dvd_mul_left _ _) no
    obtain ⟨l,g,nd,z⟩ := ih t lt tp ot
    have r : (⟨p,a⟩ : Row).ok := ⟨hp,by change 3 ≤ p;have := hp.1;omega,po,ap⟩
    refine ⟨⟨p,a⟩::l, ?_, List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · exact e.symm ▸ r
      exact g _ e
    · intro m
      exact nt (z ▸ (prime_in_rows hp g).mpr m)
    · change p^a*N l = n
      rw [z,←eq]

theorem OddPerfect.rows {n : Nat} (h : OddPerfect n) : ∃ l, Perfect l ∧ N l = n := by
  obtain ⟨l,g,d,eq⟩ := factor_odd n h.1 h.2.1
  exact ⟨l,(perfect_iff g d).mp (eq.symm ▸ h),eq⟩

def Exact (p a n : Nat) := p^a ∣ n ∧ ¬p^(a+1) ∣ n

theorem exact_in_rows {l} (h : Perfect l) {p a : Nat} (hp : Prime p)
    (ap : 0 < a) (d : Exact p a (N l)) : (⟨p,a⟩ : Row) ∈ l := by
  have dp := Nat.dvd_trans (show p ∣ p^a by simpa using Nat.pow_dvd_pow p ap) d.1
  obtain ⟨⟨x,c⟩,hx,e⟩ := List.mem_map.mp ((prime_in_rows hp h.good).mp dp)
  change x=p at e
  subst x
  let t := l.erase (⟨p,c⟩ : Row)
  have perm : l.Perm (⟨p,c⟩::t) := List.perm_cons_erase hx
  have ht := h.perm perm
  have eq : N l = p^c*N t := prod_perm value perm
  have nt : ¬p ∣ N t := mt (prime_in_rows hp ht.good.tail).mp (List.nodup_cons.mp ht.distinct).1
  have c1 : c ≤ a := by
    by_cases b : a+1 ≤ c
    · exact False.elim (d.2 (eq.symm ▸ Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p b) (N t)))
    omega
  have c2 : a ≤ c := by
    by_cases b : c+1 ≤ a
    · have v := Nat.dvd_trans (Nat.pow_dvd_pow p b) d.1
      rw [eq,Nat.pow_succ] at v
      exact False.elim (nt (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) v))
    omega
  rwa [show a=c by omega]

/-- The support of any positive divisor s of a factored integer. -/
def supportOf (s : Nat) (r : Row) : Nat := if r.p ∣ s then r.p else 1

theorem rad_of_divisor {s : Nat} {l : List Row} (g : Good l)
    (nd : (l.map Row.p).Nodup) (sp : 0 < s) (d : s ∣ N l) :
    rad s = prod (supportOf s) l := by
  let f : Nat → Bool := fun p => decide (p ∣ s)
  have e : (primeList s).Perm ((l.map Row.p).filter f) := by
    apply same_elements ((div_nodup _).sublist List.filter_sublist) (nd.sublist List.filter_sublist)
    intro x
    simp only [List.mem_filter, mem_div sp, primeTest_spec, f, decide_eq_true_eq]
    constructor
    · rintro ⟨h,p⟩
      exact ⟨(prime_in_rows p g).mp (Nat.dvd_trans h d),h⟩
    · rintro ⟨h,dv⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact ⟨dv,(g _ hr).1⟩
  rw [rad,mul_perm e]
  clear e nd d g
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.filter_cons,prod]
    by_cases b : x.p ∣ s
    · simp [supportOf,f,b,mulList] at ih ⊢
      exact congrArg (x.p*·) ih
    · simp [supportOf,f,b] at ih ⊢
      exact ih

theorem exists_exact {q n : Nat} (hp : Prime q) (np : 0 < n) : ∃ b, Exact q b n := by
  by_cases d : q ∣ n
  · obtain ⟨b,u,_,_,_,nu,e⟩ := strip hp n np d
    refine ⟨b,⟨u,e⟩,?_⟩
    intro a
    rw [e,Nat.pow_succ] at a
    exact nu (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) a)
  exact ⟨0,by simp [Exact,d]⟩

theorem exact_unique {q n a b : Nat} (e : Exact q a n) (f : Exact q b n) : a = b := by
  by_cases w : a < b
  · exact False.elim (e.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ w) f.1))
  by_cases v : b < a
  · exact False.elim (f.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ v) e.1))
  omega

theorem Exact.mul {q m n a b : Nat} (hp : Prime q) (x : Exact q a m) (y : Exact q b n) :
    Exact q (a+b) (m*n) := by
  obtain ⟨⟨u,e⟩,nu⟩ := x
  obtain ⟨⟨v,f⟩,nv⟩ := y
  rw [e,f,show q^a*u*(q^b*v) = q^(a+b)*(u*v) by rw [Nat.pow_add];ac_rfl]
  refine ⟨Nat.dvd_mul_right _ _,?_⟩
  intro d
  rw [Nat.pow_succ] at d
  rcases hp.split (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) d) with h|h
  · exact nu (by rw [e,Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ h)
  · exact nv (by rw [f,Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ h)

open Classical in
noncomputable def vp (q n : Nat) : Nat :=
  if h : Prime q ∧ 0 < n then Classical.choose (exists_exact h.1 h.2) else 0

theorem vp_spec {q n : Nat} (hp : Prime q) (np : 0 < n) : Exact q (vp q n) n := by
  rw [vp,dif_pos (show Prime q ∧ 0 < n from ⟨hp,np⟩)]
  exact Classical.choose_spec (exists_exact hp np)

end OPN
