import OddPerfect.Gap

namespace OPN

/-- The inside list a contains the special component. No order of the
lists is required. z is a lower bound, and need not be attained. -/
structure Frame (a t : List Row) (z : Nat) : Prop where
  perfect : Perfect (a++t)
  special : 2 ∣ S a
  three : 3 ∣ N (a++t)
  low : Lower z a
  ordinary : ∀ r ∈ t, r.a%2=0

theorem Frame.nonempty {a t z} (h : Frame a t z) : a ≠ [] := by
  intro e
  have b := h.special
  rw [e] at b
  exact (by decide : ¬2 ∣ 1) b

theorem Frame.good {a t z} (h : Frame a t z) : Good t :=
  fun r hr => h.perfect.good r (List.mem_append_right _ hr)

theorem Frame.thick {a t z} (h : Frame a t z) : Thick t := by
  intro r hr
  have := h.ordinary _ hr
  have := (h.good _ hr).2.2.2
  omega

theorem Frame.perm {a t v z} (h : Frame a t z) (p : t.Perm v) : Frame a v z := by
  have pp := p.append_left a
  refine ⟨h.perfect.perm pp,h.special,?_,h.low,fun x hx => h.ordinary x (p.mem_iff.mpr hx)⟩
  unfold N
  rw [←prod_perm value pp]
  exact h.three

theorem Frame.move {a t z r} (h : Frame a (r::t) z) : Frame (r::a) t (min z r.p) := by
  have p : (a++r::t).Perm ((r::a)++t) := List.perm_middle
  refine ⟨h.perfect.perm p, Nat.dvd_mul_left_of_dvd h.special _, ?_, ?_,
    fun x hx => h.ordinary x (List.mem_cons_of_mem _ hx)⟩
  · unfold N
    rw [←prod_perm value p]
    exact h.three
  · intro x hx
    rcases List.mem_cons.mp hx with e|e
    · subst x; exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (h.low x e)

theorem Frame.outside {a t z} (h : Frame a t z) (big : 3 < z) : t ≠ [] := by
  intro e
  subst t
  have g := h.perfect.good
  have d := h.three
  rw [List.append_nil] at g d
  have p3 : Prime 3 := (primeTest_spec 3).mp (by decide)
  obtain ⟨r,hr,er⟩ := List.mem_map.mp ((prime_in_rows p3 g).mp d)
  have := h.low _ hr
  omega

theorem Frame.distinct {a t z x y} (h : Frame a (x::y::t) z) : x.p ≠ y.p := by
  have v := (List.nodup_append.mp (by simpa only [List.map_append] using h.perfect.distinct)).2.1
  exact fun e => (List.nodup_cons.mp v).1 (List.mem_cons.mpr (.inl e))

/-- Equation (6.2). The two positive roots cannot both be below r/2. -/
theorem two_roots {r x y : Nat} (hr : Prime r) (ne : x ≠ y)
    (dx : r ∣ F x) (dy : r ∣ F y) : r ≤ 2*x ∨ r ≤ 2*y := by
  have step : ∀ u v : Nat, u < v → r ∣ F u → r ∣ F v → r ≤ 2*v := by
    intro u v uv du dv
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uv)
    have a : r ∣ k*(u+v+1) := by
      apply dvd_cut (a:=F u) _ du
      rw [show F u+k*(u+v+1) = F v by rw [hk];unfold F;grind]
      exact dv
    rcases hr.split a with dk|ds
    · have := Nat.le_of_dvd (by omega : 0 < k) dk;omega
    have := Nat.le_of_dvd (by omega : 0 < u+v+1) ds;omega
  by_cases lt : x < y
  · exact .inr (step _ _ lt dx dy)
  exact .inl (step _ _ (by omega) dy dx)

theorem double_root {r x : Nat} (xp : 0 < x) (d : r^2 ∣ F x) : r ≤ x := by
  have b := Nat.le_of_dvd (F_pos x) d
  have c : F x < (x+1)^2 := by
    rw [show (x+1)^2=F x+x by unfold F;grind]
    omega
  have := pow_compare_lt (Nat.lt_of_le_of_lt b c)
  omega

theorem split_supply {r : Nat} {t : List Row} (hp : Prime r) (d : r^2 ∣ S t) :
    (∃ u l, t.Perm (u::l) ∧ r^2 ∣ sumRow u) ∨
    (∃ u v l, t.Perm (u::v::l) ∧ r ∣ sumRow u ∧ r ∣ sumRow v) := by
  have dr := Nat.dvd_trans (show r ∣ r^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) d
  obtain ⟨u,m,du⟩ := row_supplier hp dr
  let s := t.erase u
  have p : t.Perm (u::s) := List.perm_cons_erase m
  by_cases e : r^2 ∣ sumRow u
  · exact .inl ⟨u,s,p,e⟩
  obtain ⟨b,hb⟩ := du
  have nb : ¬r ∣ b := fun h => e (by rw [hb,Nat.pow_two];exact Nat.mul_dvd_mul_left _ h)
  unfold S at d
  rw [prod_perm _ p,prod,hb,Nat.pow_two,Nat.mul_assoc] at d
  have ds := (hp.split (Nat.dvd_of_mul_dvd_mul_left (Nat.lt_trans (by decide) hp.1) d)).resolve_left nb
  obtain ⟨v,n,dv⟩ := row_supplier hp ds
  exact .inr ⟨u,v,s.erase v,p.trans ((List.perm_cons_erase n).cons _),⟨b,hb⟩,dv⟩

end OPN
