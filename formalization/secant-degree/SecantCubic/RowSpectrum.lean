import SecantCubic.RowExchange

/-!
# Central transposition sum on an extremal weight

Sum over ordered pairs in a single color. The equal-label contribution is
the row square sum, and every ordered pair of different labels subtracts
the smaller population. The diagonal is removed at the end.
-/

noncomputable section
namespace SecantCubic.Selection
open Finset Equiv
open scoped Classical
variable {κ : CubicFormat} {D : κ.Color → ℕ} {p : ℕ}

def transposeAt (w : CubicWord κ D (Fin p)) (c : κ.Color) (t j : Pos κ p c) :=
  moveCubicWord (Function.update (1 : Action κ p) c (swap t j)) w

theorem transpose_eq (w : CubicWord κ D (Fin p)) (c : κ.Color) (t j : Pos κ p c) :
    transposeAt w c t j = setAt (setAt w c t (w c j)) c j (w c t) := by
  funext d u
  by_cases hd : d = c
  · subst d
    by_cases h : u = j
    · subst u; simp [transposeAt,moveCubicWord,setAt]
    by_cases h' : u = t
    · subst u; simp [transposeAt,moveCubicWord,setAt,h]
    simp [transposeAt,moveCubicWord,setAt,h,h',swap_apply_of_ne_of_ne h' h]
  · simp [transposeAt,moveCubicWord,setAt,hd]

def rowTerm {m : ℕ} (r : Fin m → ℕ) (b a : Fin m) : ℂ :=
  if b = a then (r b : ℂ)^2 else -(min (r b) (r a) : ℕ)

def interaction (f : CubicForm κ D (Fin p)) (w : CubicWord κ D (Fin p))
    (c : κ.Color) (b a : Fin (D c)) : ℂ :=
  ∑ t with w c t = b, ∑ j with w c j = a, f (transposeAt w c t j)

theorem interaction_comm (f : CubicForm κ D (Fin p)) (w : CubicWord κ D (Fin p))
    (c : κ.Color) (b a : Fin (D c)) : interaction f w c b a = interaction f w c a b := by
  unfold interaction
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by rw [transposeAt,swap_comm]; rfl

theorem Selected.interaction_eq {f : CubicForm κ D (Fin p)}
    {n : κ.Color × ℕ → ℕ} (hs : Selected f n)
    (w : CubicWord κ D (Fin p)) (c : κ.Color) (b a : Fin (D c))
    (hrow : heights (rows w) = n) :
    interaction f w c b a = rowTerm (rows w c) b a * f w := by
  have off (x y : Fin (D c)) (h : x ≠ y) (hle : rows w c x ≤ rows w c y) :
      interaction f w c x y = -(rows w c x : ℂ) * f w := by
    refine Eq.trans ?_ (hs.row_interaction w c y x hrow h.symm hle)
    refine sum_congr rfl fun t ht => sum_congr rfl fun j hj => ?_
    rw [transpose_eq,(mem_filter.mp hj).2,(mem_filter.mp ht).2]
  unfold rowTerm
  by_cases h : b = a
  · subst a
    rw [ite_eq_left rfl]
    have diag (t : Pos κ p c) (ht : t ∈ univ.filter (fun t => w c t = b)) :
        ∑ j with w c j = b, f (transposeAt w c t j) = (rows w c b : ℂ) * f w := by
      have he (j : Pos κ p c) (hj : j ∈ univ.filter (fun j => w c j = b)) :
          transposeAt w c t j = w := by
        have eq := (mem_filter.mp hj).2.trans (mem_filter.mp ht).2.symm
        rw [transpose_eq]
        have e1 : setAt w c t (w c j) = w := by rw [eq]; simp [setAt]
        rw [e1,← eq]
        simp [setAt]
      rw [sum_congr rfl (g := fun _ => f w) (fun j hj => congrArg f (he j hj)),
        sum_const,nsmul_eq_mul]
      rfl
    unfold interaction
    rw [sum_congr rfl diag,sum_const,nsmul_eq_mul,sq,mul_assoc]
    rfl
  · rw [ite_eq_right h]
    rcases le_total (rows w c b) (rows w c a) with hle | hle
    · rw [min_eq_left hle]; exact off b a h hle
    · rw [min_eq_right hle, interaction_comm]; exact off a b (Ne.symm h) hle


def central (c : κ.Color) (f : CubicForm κ D (Fin p)) : CubicForm κ D (Fin p) :=
  fun w => ∑ t, ∑ j ∈ univ.erase t, f (transposeAt w c t j)

def eigenvalue {m : ℕ} (r : Fin m → ℕ) : ℂ :=
  (∑ b, ∑ a, rowTerm r b a) - ∑ x, (r x : ℂ)

theorem central_eq (f : CubicForm κ D (Fin p)) (w : CubicWord κ D (Fin p))
    (c : κ.Color) :
    central c f w + ((κ.mult c * p : ℕ) : ℂ) * f w =
      ∑ b, ∑ a, interaction f w c b a := by
  have he (t : Pos κ p c) : transposeAt w c t t = w := by simp [transpose_eq,setAt]
  have hcard : Fintype.card (Pos κ p c) = κ.mult c * p := by simp [Pos,mul_comm]
  have hsum : ∑ t : Pos κ p c, ∑ j, f (transposeAt w c t j) =
      central c f w + ((κ.mult c * p : ℕ) : ℂ) * f w := by
    conv_lhs =>
      arg 2
      ext t
      rw [← sum_erase_add _ _ (mem_univ t),he]
    rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,hcard]
    rfl
  rw [← hsum]
  unfold interaction
  conv_rhs =>
    arg 2
    ext b
    rw [sum_comm]
    arg 2
    ext t
    rw [sum_fiberwise]
  rw [sum_fiberwise]

/-- Every selected form is an eigenvector of the ordered central transposition
sum. The argument works coefficient by coefficient, including outside the
support of the chosen row weight. -/
theorem Selected.central_eigen {f : CubicForm κ D (Fin p)}
    {n : κ.Color × ℕ → ℕ} (hs : Selected f n) (c : κ.Color) :
    ∃ w : CubicWord κ D (Fin p), f w ≠ 0 ∧ heights (rows w) = n ∧
      central c f = eigenvalue (rows w c) • f := by
  obtain ⟨x,hxne,hx,hsupp,_⟩ := id hs
  refine ⟨x,hxne,hx.symm,?_⟩
  funext w
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hw : rows w = rows x
  · have hh : heights (rows w) = n := by rw [hw,hx]
    have he := central_eq f w c
    simp_rw [hs.interaction_eq w c _ _ hh, ← sum_mul] at he
    have hc : ∑ i, (rows x c i : ℂ) = ((κ.mult c * p : ℕ) : ℂ) := by
      rw [← Nat.cast_sum,rows_total]
    rw [hw] at he
    unfold eigenvalue
    rw [hc,sub_mul]
    exact eq_sub_of_add_eq he
  · have hz : f w = 0 := Classical.byContradiction fun h => hw (hsupp w h)
    rw [hz,mul_zero]
    refine sum_eq_zero fun t _ => sum_eq_zero fun j _ => ?_
    by_contra hn
    have hh := hsupp _ hn
    rw [transposeAt,rows_act] at hh
    exact hw hh

private theorem overlap {m : ℕ} (r : Fin m → ℕ) {N : ℕ} (h : ∀ i, r i ≤ N) :
    (∑ b, ∑ a, min (r b) (r a)) =
      ∑ j ∈ range N, (univ.filter (fun i => j < r i)).card ^ 2 := by
  have he (a b : Fin m) : min (r b) (r a) =
      ∑ j ∈ range N, (if j < r b then 1 else 0 : ℕ) * (if j < r a then 1 else 0) := by
    have eq : (range N).filter (fun j => j < min (r b) (r a)) = range (min (r b) (r a)) := by
      ext j
      simp only [mem_filter,mem_range,and_iff_right_iff_imp]
      exact fun hj => hj.trans_le ((min_le_left _ _).trans (h b))
    conv_lhs => rw [← card_range (min _ _), ← eq,card_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j < r b <;> by_cases h2 : j < r a <;> simp [lt_min_iff,h1,h2]
  simp_rw [he]
  conv_lhs => arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter,sq,sum_mul]
  exact sum_congr rfl fun b _ => (mul_sum ..).symm

theorem content_formula {m : ℕ} (r : Fin m → ℕ) {N : ℕ} (h : ∀ i, r i ≤ N) :
    eigenvalue r = (∑ x, (r x : ℂ)^2) -
      ∑ j ∈ range N, ((univ.filter (fun i => j < r i)).card : ℂ)^2 := by
  have hr (b a : Fin m) :
      rowTerm r b a = (if a = b then (r b : ℂ)^2 + (r b : ℂ) else 0) -
        (min (r b) (r a) : ℕ) := by
    by_cases he : a = b
    · subst a; simp [rowTerm]
    · simp [rowTerm,he,Ne.symm he]
  have ho := congrArg (Nat.cast : ℕ → ℂ) (overlap r h)
  simp only [Nat.cast_sum,Nat.cast_pow] at ho
  unfold eigenvalue
  simp_rw [hr,sum_sub_distrib]
  rw [ho]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_add_distrib]
  ring


/-- The eigenvalue is the sum of squared row lengths minus the sum of squared
column lengths, with no representation-theoretic premises. -/
theorem Selected.content {f : CubicForm κ D (Fin p)}
    {n : κ.Color × ℕ → ℕ} (hs : Selected f n) (c : κ.Color) :
    ∃ w : CubicWord κ D (Fin p), f w ≠ 0 ∧ heights (rows w) = n ∧
      central c f = ((∑ x, (rows w c x : ℂ)^2) -
        ∑ j ∈ range (κ.mult c * p), (n (c,j) : ℂ)^2) • f := by
  obtain ⟨w,hw,he,hf⟩ := hs.central_eigen c
  refine ⟨w,hw,he,?_⟩
  rw [hf, content_formula _ (rows_le w c), ← he]
  rfl

end SecantCubic.Selection

