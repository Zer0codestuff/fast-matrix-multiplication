import SecantCubic.Selection

/-!
# Exact exchange relation in the row model

Moving one occurrence of a less populous label into a more populous label
strictly increases the extremal score. Applying the equivariant raising operator
at that word gives the row version of the letter interaction in Section 4.
-/

noncomputable section
namespace SecantCubic.Selection
open Finset Equiv
open scoped Classical

variable {κ : CubicFormat} {D : κ.Color → ℕ} {p : ℕ}

theorem score_eq (w : CubicWord κ D (Fin p)) :
    score w = ∑ c, ∑ x, (rows w c x)^2 := by
  refine sum_congr rfl fun c _ => ?_
  have h (j : ℕ) : heights (rows w) (c,j) * (2*j+1) =
      ∑ x, if j < rows w c x then 2*j+1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  have he : (range (κ.mult c * p)).filter (fun j => j < rows w c x) = range (rows w c x) := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => lt_of_lt_of_le h (rows_le w c x)
  rw [he]
  suffices hs : ∀ n : ℕ, ∑ j ∈ range n, (2*j+1) = n^2 from hs _
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

abbrev Pos (κ : CubicFormat) (p : ℕ) (c : κ.Color) := Fin p × Fin (κ.mult c)

def setAt (w : CubicWord κ D (Fin p)) (c : κ.Color) (t : Pos κ p c) (a : Fin (D c)) :
    CubicWord κ D (Fin p) := Function.update w c (Function.update (w c) t a)

theorem setAt_move (π : Action κ p) (w : CubicWord κ D (Fin p))
    (c : κ.Color) (t : Pos κ p c) (a : Fin (D c)) :
    moveCubicWord π (setAt w c (π c t) a) = setAt (moveCubicWord π w) c t a := by
  funext d u
  by_cases hd : d = c
  · subst d
    by_cases h : u = t <;> simp [setAt, moveCubicWord, h]
  · simp [setAt, moveCubicWord, hd]

def raiseRow (p : ℕ) (c : κ.Color) (a b : Fin (D c)) : Transport κ p D D where
  map :=
    { toFun := fun f w => ∑ t with w c t = a, f (setAt w c t b)
      map_add' := by intro f g; funext w; simp [sum_add_distrib]
      map_smul' := by intro r f; funext w; simp [mul_sum] }
  equivariant := by
    intro π f
    funext w
    change (∑ t with w c t = a, f (moveCubicWord π (setAt w c t b))) =
      ∑ t with w c (π c t) = a, f (setAt (moveCubicWord π w) c t b)
    rw [sum_filter,sum_filter]
    symm
    exact Fintype.sum_equiv (π c) _ _ fun t => by simp only [setAt_move]

private theorem counts (w : CubicWord κ D (Fin p)) (c : κ.Color) (t : Pos κ p c)
    (a x : Fin (D c)) :
    rows (setAt w c t a) c x + (if w c t = x then 1 else 0) =
    rows w c x + (if a = x then 1 else 0) := by
  unfold rows
  rw [card_filter,card_filter, ← sum_erase_add _ _ (mem_univ t),
    ← sum_erase_add _ (fun j => if w c j = x then 1 else (0 : ℕ)) (mem_univ t)]
  have he : (∑ j ∈ univ.erase t, if setAt w c t a c j = x then 1 else (0 : ℕ)) =
      ∑ j ∈ univ.erase t, if w c j = x then 1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    simp [setAt,(mem_erase.mp hj).1]
  rw [he]
  simp [setAt, add_right_comm]

theorem score_raise (w : CubicWord κ D (Fin p)) (c : κ.Color) (t : Pos κ p c)
    (a : Fin (D c)) (hab : a ≠ w c t) (hle : rows w c (w c t) ≤ rows w c a) :
    score w < score (setAt w c t a) := by
  rw [score_eq,score_eq, ← add_sum_erase _ _ (mem_univ c),
    ← add_sum_erase _ (fun i => ∑ x, (rows (setAt w c t a) i x)^2) (mem_univ c)]
  apply Nat.add_lt_add_of_lt_of_le
  swap
  · refine le_of_eq (sum_congr rfl fun d hd => ?_)
    simp [rows,setAt,(mem_erase.mp hd).1]
  let b := w c t
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  let y := setAt w c t a
  have ha' : rows y c a = rows w c a + 1 := by simpa [y,hab.symm] using counts w c t a a
  have hb' : rows y c b + 1 = rows w c b := by simpa [y,b,hab] using counts w c t a b
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hb,
    ← add_sum_erase _ (fun x => (rows y c x)^2) (mem_univ a),
    ← add_sum_erase _ (fun x => (rows y c x)^2) hb, ← add_assoc, ← add_assoc]
  apply Nat.add_lt_add_of_lt_of_le
  · rw [ha', ← hb']
    change rows w c b ≤ _ at hle
    nlinarith
  · refine le_of_eq (sum_congr rfl fun x hx => ?_)
    obtain ⟨hxb,hx⟩ := mem_erase.mp hx
    have hxa := (mem_erase.mp hx).1
    have h : rows y c x = rows w c x := by
      simpa [y, hxa.symm, show w c t ≠ x from hxb.symm] using counts w c t a x
    rw [h]


/-- Slotwise interaction identity. Sum over the distinguished occurrences of
the second label to recover the factor minus its population. -/
theorem Selected.row_exchange {f : CubicForm κ D (Fin p)}
    {n : κ.Color × ℕ → ℕ} (hs : Selected f n)
    (w : CubicWord κ D (Fin p)) (c : κ.Color) (t : Pos κ p c) (a : Fin (D c))
    (hrow : heights (rows w) = n) (hab : a ≠ w c t)
    (hle : rows w c (w c t) ≤ rows w c a) :
    ∑ j with w c j = a, f (setAt (setAt w c t a) c j (w c t)) = -f w := by
  obtain ⟨x,_,hx,_,hmax⟩ := hs
  have he : score x = score w := by
    unfold score
    rw [hrow,hx]
  let y := setAt w c t a
  have hz : (raiseRow p c a (w c t)).map f y = 0 := by
    by_contra hn
    have hu := hmax D (fun _ => le_rfl) _ y hn
    rw [he] at hu
    exact (score_raise w c t a hab hle).not_ge hu
  change (∑ j with y c j = a, f (setAt y c j (w c t))) = 0 at hz
  have ht : t ∈ univ.filter (fun j => y c j = a) := by simp [y,setAt]
  have her : (univ.filter (fun j => y c j = a)).erase t =
      univ.filter (fun j => w c j = a) := by
    ext j
    by_cases h : j = t
    · subst j; simp [hab.symm]
    · simp [y,setAt,h]
  have hback : setAt y c t (w c t) = w := by simp [y,setAt]
  rw [← sum_erase_add _ _ ht, her, hback] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem Selected.row_interaction {f : CubicForm κ D (Fin p)}
    {n : κ.Color × ℕ → ℕ} (hs : Selected f n)
    (w : CubicWord κ D (Fin p)) (c : κ.Color) (a b : Fin (D c))
    (hrow : heights (rows w) = n) (hab : a ≠ b) (hle : rows w c b ≤ rows w c a) :
    (∑ t with w c t = b, ∑ j with w c j = a, f (setAt (setAt w c t a) c j b)) =
      -(rows w c b : ℂ) * f w := by
  have he (t : Pos κ p c) (ht : t ∈ univ.filter (fun t => w c t = b)) :
      (∑ j with w c j = a, f (setAt (setAt w c t a) c j b)) = -f w := by
    rw [← (mem_filter.mp ht).2] at hab hle ⊢
    exact hs.row_exchange w c t a hrow hab hle
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_neg, neg_mul]
  rfl

end SecantCubic.Selection

