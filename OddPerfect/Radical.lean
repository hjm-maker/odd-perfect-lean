import OddPerfect.Square
import OddPerfect.Return

namespace OPN

abbrev Thick (l : List Row) := ∀ x ∈ l, 2 ≤ x.a

/-- Squared weight from §6. Applies to ordinary rows. -/
def weight (x : Row) := x.p^(13*x.a-22)
abbrev W := prod weight

def RadicalBound (l : List Row) : Prop := P l^22 ≤ 2^220 * N l^13

theorem W_pos {l} (g : Good l) : 0 < W l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons r t ih =>
    have := g.head.2.1
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < r.p)) (ih g.tail)

theorem thick_low {l} (g : Good l) (a : Thick l) :
    P l^2 ≤ N l ∧ N l^2 ≤ W l ∧ P l^22*W l = N l^13 := by
  induction l with
  | nil => simp [P,N,W,prod]
  | cons r t ih =>
    obtain ⟨h1,h2,h3⟩ := ih g.tail (fun x hx => a x (List.mem_cons_of_mem _ hx))
    have ar := a r List.mem_cons_self
    have rp : 0 < r.p := by have := g.head.2.1; omega
    change (r.p*P t)^2 ≤ r.p^r.a*N t ∧ (r.p^r.a*N t)^2 ≤ r.p^(13*r.a-22)*W t ∧
      (r.p*P t)^22*(r.p^(13*r.a-22)*W t) = (r.p^r.a*N t)^13
    simp only [Nat.mul_pow,←Nat.pow_mul]
    refine ⟨Nat.mul_le_mul (Nat.pow_le_pow_right rp ar) h1,
      Nat.mul_le_mul (Nat.pow_le_pow_right rp (by omega)) h2, ?_⟩
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add,h3,show 22+(13*r.a-22)=r.a*13 by omega]

theorem large_euler {q e : Nat} {l} (h : Perfect (⟨q,e⟩::l)) (he : 5 ≤ e) (ho : e%2=1) :
    RadicalBound (⟨q,e⟩::l) := by
  have th : Thick (⟨q,e⟩::l) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x; exact Nat.le_trans (by decide) he
    · have a := (h.good.tail x hx).2.2.2
      have := other_even h ho x hx
      omega
  have b := (thick_low h.good th).1
  have np := N_pos h.good
  unfold RadicalBound
  calc
    _ = (P (⟨q,e⟩::l)^2)^11 := (Nat.pow_mul _ 2 11)
    _ ≤ N (⟨q,e⟩::l)^11 := Nat.pow_le_pow_left b _
    _ ≤ N (⟨q,e⟩::l)^13 := Nat.pow_le_pow_right np (by decide)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (N (⟨q,e⟩::l)^13) (show 1 ≤ 2^220 by decide)

/-- Identity (6.1), squared to stay in the natural numbers. -/
theorem weight_identity {q : Nat} {l} (h : Perfect (⟨q,1⟩::l)) :
    P (⟨q,1⟩::l)^22*W l = q^9*N (⟨q,1⟩::l)^13 := by
  have t : Thick l := by
    intro x hx
    have := other_even h rfl x hx
    have := (h.good.tail x hx).2.2.2
    omega
  have s := (thick_low h.good.tail t).2.2
  change (q*P l)^22*W l = q^9*(q^1*N l)^13
  rw [Nat.mul_pow,Nat.mul_assoc,s,Nat.pow_one,Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_add]

theorem weight_suffices {q : Nat} {l} (h : Perfect (⟨q,1⟩::l))
    (b : q^9 ≤ 2^220*W l) : RadicalBound (⟨q,1⟩::l) := by
  apply Nat.le_of_mul_le_mul_right _ (W_pos h.good.tail)
  rw [weight_identity h, Nat.mul_right_comm (2^220)]
  exact Nat.mul_le_mul_right _ b

theorem high_supplier {p a q : Nat} {u : List Row}
    (h : Perfect (⟨q,1⟩::⟨p,a⟩::u)) (ha : 4 ≤ a) (d : q ∣ geo p a) :
    RadicalBound (⟨q,1⟩::⟨p,a⟩::u) := by
  have op := h.good.tail.head
  have pp : 3 ≤ p := op.2.1
  have qp : 3 ≤ q := h.good.head.2.1
  have bl := h.balance
  change geo q 1*(geo p a*S u) = 2*(q^1*(p^a*N u)) at bl
  simp only [geo, Nat.pow_one, Nat.mul_one,Nat.add_comm 1 q] at bl
  obtain ⟨k,hk⟩ := d
  have sp := Nat.lt_of_lt_of_le (N_pos h.good.tail.tail) (prod_low u)
  obtain ⟨lb,ub⟩ := linear_rest (by omega : 0 < q) op.1 pp hk sp bl
  have th : Thick u := by
    intro r hr
    have := other_even h rfl r (List.mem_cons_of_mem _ hr)
    have := (h.good.tail.tail r hr).2.2.2
    omega
  have y := (thick_low h.good.tail.tail th).2.1
  have x : (p^a)^15 ≤ (p^(13*a-22))^2 := by
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have z : N u^3 ≤ W u^2 := by
    have t := Nat.pow_le_pow_left y 2
    rw [←Nat.pow_mul] at t
    exact Nat.le_trans (Nat.pow_le_pow_right (N_pos h.good.tail.tail) (by decide)) t
  apply weight_suffices h
  change q^9 ≤ 2^220*(p^(13*a-22)*W u)
  apply pow_compare (n:=2) (by decide)
  calc
    _ = q^15*q^3 := by rw [←Nat.pow_mul,←Nat.pow_add]
    _ ≤ (2*p^a)^15*(8*N u)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left lb _) (Nat.pow_le_pow_left ub _)
    _ = (2^15*8^3)*((p^a)^15*N u^3) := by rw [Nat.mul_pow,Nat.mul_pow, Nat.mul_mul_mul_comm]
    _ ≤ (2^220)^2*((p^(13*a-22))^2*W u^2) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul x z)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_pow (p^(13*a-22))]

/-- Equation (6.7) with fractions cleared. -/
def Target (p A w : Nat) : Prop := p^14 ≤ 2^200*A^9*w

theorem reduced_weight {q p A w : Nat} (hp : 2 ≤ p) (hq : F p = A*q)
    (h : Target p A w) : q^9 ≤ 2^220*(p^4*w) := by
  have ap := pos_factor (hq ▸ F_pos p : 0 < A*q)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ap : 0 < A^9)
  calc
    _ = (F p)^9 := by rw [hq,Nat.mul_pow]
    _ ≤ (2*p^2)^9 := Nat.pow_le_pow_left (F_upper hp) _
    _ = 2^9*p^4*p^14 := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
    _ ≤ 2^9*p^4*(2^200*A^9*w) := Nat.mul_le_mul_left _ h
    _ = (2^9*2^200)*(A^9*(p^4*w)) := by ac_rfl
    _ ≤ 2^220*(A^9*(p^4*w)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ac_rfl

private theorem odd_multiple {r t : Nat} (ro : r%2=1) (to1 : t%2=1) (d : r ∣ t+1) :
    2*r ≤ t+1 := by
  obtain ⟨k,hk⟩ := d
  have kp : 0 < k := pos_factor (a:=k) (b:=r) (by rw [Nat.mul_comm,←hk];omega)
  have ke : k%2 = 0 := by
    have t : (r*k)%2 = 0 := by rw [←hk];omega
    rwa [Nat.mul_mod,ro,Nat.one_mul,Nat.mod_mod] at t
  rw [hk,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem no_direct_return {p q A : Nat} (hp : 3 ≤ p) (po : p%2=1) (qo : q%2=1)
    (hf : F p = A*q) : ¬p ∣ q+1 := by
  intro h
  have ao : A%2=1 := by
    have t : F p%2=1 := by rw [F_mod, po]; decide
    rwa [hf,Nat.mul_mod,qo,Nat.mul_one,Nat.mod_mod] at t
  have d : p ∣ A+1 := by
    have t := Nat.dvd_mul_left_of_dvd h A
    have eq : A*(q+1) = p*(p+1)+(A+1) := by
      rw [Nat.mul_add,←hf];unfold F;grind
    rw [eq] at t
    exact dvd_cut t (Nat.dvd_mul_right _ _)
  have z := Nat.mul_le_mul (odd_multiple po ao d) (odd_multiple po qo h)
  have e : (A+1)*(q+1) = F p + A + q + 1 := by rw [hf]; grind
  have b : A ≤ F p := Nat.le_of_dvd (F_pos p) ⟨_,hf⟩
  have c : q ≤ F p := Nat.le_of_dvd (F_pos p) (by rw [hf]; exact Nat.dvd_mul_left _ _)
  have t : 2*p*(2*p) = 4*p^2 := by grind
  have a1 := odd_multiple po ao d
  have b1 := odd_multiple po qo h
  have bh : A + q ≤ F p := by
    have r := Nat.mul_le_mul (show 2 ≤ A by omega) (show 2 ≤ q by omega)
    have r1 := Nat.mul_le_mul_left A (show 2 ≤ q by omega)
    have r2 := Nat.mul_le_mul_right q (show 2 ≤ A by omega)
    omega
  have a : 3*p ≤ p^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right p hp
  unfold F at e bh
  omega

theorem subset_ratio {l b} (h : Perfect (l++b)) : S b ≤ 2*N b := by
  have g : Good l := fun r hr => h.good _ (List.mem_append_left _ hr)
  apply Nat.le_of_mul_le_mul_left _ (N_pos g)
  calc
    _ ≤ S l*S b := Nat.mul_le_mul_right _ (prod_low l)
    _ = 2*(N l*N b) := by simpa only [S,N,prod_append] using h.balance
    _ = _ := by ac_rfl

private theorem high_weight {l} (h : Good l) (a : ∀ x ∈ l, 4 ≤ x.a) : N l^7 ≤ W l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons r l ih =>
    have t := a r List.mem_cons_self
    have := h.head.2.1
    change (r.p^r.a*N l)^7 ≤ r.p^(13*r.a-22)*W l
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (ih h.tail (fun x hx => a x (List.mem_cons_of_mem _ hx)))

/-- §6.3. A high row alone, or two high rows, supply p². -/
theorem no_square_supplier {p q A : Nat} {u : List Row}
    (h : Perfect (⟨q,1⟩::⟨p,2⟩::u)) (hp2 : p^2 ∣ S u) (ap : 0 < A)
    (na : ¬∃ x ∈ u, x.a=2 ∧ p ∣ F x.p) : Target p A (W u) := by
  let f := fun x : Row => decide (x.a = 2)
  let a := u.filter f
  let b := u.filter fun x => !f x
  have perm : (a++b).Perm u := List.filter_append_perm f u
  have ga : Good a := fun r hr => h.good.tail.tail _ (List.mem_filter.mp hr).1
  have gb : Good b := fun r hr => h.good.tail.tail _ (List.mem_filter.mp hr).1
  have w : W u = W a*W b := by unfold W; rw [←prod_perm weight perm,prod_append]
  have hw : W b ≤ W u := by rw [w]; simpa using Nat.mul_le_mul_right (W b) (W_pos ga)
  have big : ∀ x ∈ b, 4 ≤ x.a := by
    intro r hr
    obtain ⟨ru,rx⟩ := List.mem_filter.mp hr
    have ea := other_even h rfl _ (List.mem_cons_of_mem _ ru)
    have ra := (gb r hr).2.2.2
    have ne : r.a ≠ 2 := by simpa [f] using rx
    omega
  have hp : Prime p := h.good.tail.head.1
  have ax : ¬p ∣ S a := by
    intro hd
    obtain ⟨r,hr,hd⟩ := row_supplier hp hd
    obtain ⟨ru,rx⟩ := List.mem_filter.mp hr
    have ra : r.a = 2 := of_decide_eq_true rx
    unfold sumRow at hd
    rw [ra,geo_two] at hd
    exact na ⟨r,ru,ra,hd⟩
  have sb : p^2 ∣ S b := by
    change p^2 ∣ prod sumRow u at hp2
    rw [←prod_perm sumRow perm,prod_append] at hp2
    exact cancel_left (Nat.gcd_pow_left_of_gcd_eq_one (prime_coprime hp ax)) hp2
  have sp := Nat.lt_of_lt_of_le (N_pos gb) (prod_low b)
  have ra : S b ≤ 2*N b := by
    apply subset_ratio (l:=⟨q,1⟩::⟨p,2⟩::a)
    exact h.perm ((perm.symm.cons _).cons _)
  have c : 2^7 ≤ 2^200*A^9 := by
    have a0 := Nat.pow_le_pow_left ap 9
    have u1 := Nat.mul_le_mul_left (2^200) a0
    exact Nat.le_trans (by decide : 2^7 ≤ 2^200*1) u1
  unfold Target
  calc
    _ = (p^2)^7 := Nat.pow_mul p 2 7
    _ ≤ (2*N b)^7 := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_dvd sp sb) ra) _
    _ = _ := Nat.mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul c (Nat.le_trans (high_weight gb big) hw)

end OPN
