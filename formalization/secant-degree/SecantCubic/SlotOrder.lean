import SecantCubic.SignedEmbedding

/-!
# Reordering odd factors from color order to slot order

One entry per slot records the number of odd positions of each color.
Strict inversions between colors are precisely the crossings introduced by
changing orders. This works for arbitrary internal multiplicities.
-/

noncomputable section
namespace SecantCubic.SignedModel.SlotOrder
open Finset
variable {C : Type} [Fintype C] [LinearOrder C]

def crossCount (u v : C → ℕ) : ℕ :=
  ∑ c, ∑ d, if d < c then u c * v d else 0

def sameCount (u v : C → ℕ) : ℕ := ∑ c, u c * v c

theorem crossing_partition (u v : C → ℕ) :
    crossCount u v + crossCount v u + sameCount u v = (∑ c, u c) * ∑ d, v d := by
  unfold crossCount sameCount
  conv_lhs => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib,Finset.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have e : u c * v c = ∑ d, if c = d then u c * v d else 0 := by simp
  rw [e,← sum_add_distrib,← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rcases lt_trichotomy c d with h | h | h
  · simp [h,h.ne,not_lt_of_ge h.le,mul_comm]
  · simp [h]
  · simp [h,h.ne',not_lt_of_ge h.le]

def inversions : List (C → ℕ) → ℕ
  | [] => 0
  | u :: us => (us.map (crossCount u)).sum + inversions us

def phase (w : List (C → ℕ)) : ℂ := (-1 : ℂ) ^ inversions w

theorem phase_sq (w : List (C → ℕ)) : phase w * phase w = 1 := by
  simp [phase,← mul_pow]

theorem adjacent_count (L R : List (C → ℕ)) (u v : C → ℕ) :
    inversions (L ++ u :: v :: R) + crossCount v u =
    inversions (L ++ v :: u :: R) + crossCount u v := by
  induction L with
  | nil => simp only [List.nil_append,inversions,List.map_cons,List.sum_cons]; omega
  | cons a L ih =>
    simp only [List.cons_append,inversions,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons]
    omega

/-- After conjugation the exponent depends only on the two total odd counts. -/
theorem adjacent_phase (L R : List (C → ℕ)) (u v : C → ℕ) :
    phase (L ++ u :: v :: R) * (-1 : ℂ) ^ sameCount u v * phase (L ++ v :: u :: R) =
      (-1 : ℂ) ^ ((∑ c, u c) * ∑ c, v c) := by
  have he : inversions (L ++ u :: v :: R) + inversions (L ++ v :: u :: R) +
      (crossCount v u + crossCount v u) =
      crossCount u v + crossCount v u + (inversions (L ++ v :: u :: R) +
        inversions (L ++ v :: u :: R)) := by
    have := adjacent_count L R u v
    omega
  have e := congrArg (fun n => (-1 : ℂ)^n) he
  have even (n : ℕ) : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  simp only [pow_add,even,mul_one] at e
  rw [← crossing_partition,pow_add,pow_add,← e]
  unfold phase
  ring


variable {B : Type}

/-- Diagonal change of coordinates on the basis of assignments. -/
def reorder (w : B → List (C → ℕ)) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) where
  toFun x b := phase (w b) * x b
  invFun x b := phase (w b) * x b
  left_inv x := by funext b; simp only [← mul_assoc,phase_sq,one_mul]
  right_inv x := by funext b; simp only [← mul_assoc,phase_sq,one_mul]
  map_add' x y := by funext b; simp [mul_add]
  map_smul' c x := by funext b; simp [mul_left_comm]

theorem reorder_unitary [Fintype B] (w : B → List (C → ℕ)) (x y : B → ℂ) :
    star (reorder w x) ⬝ᵥ reorder w y = star x ⬝ᵥ y := by
  refine sum_congr rfl fun b _ => ?_
  change star (phase (w b) * x b) * (phase (w b) * y b) = star (x b) * y b
  have he : star (phase (w b)) = phase (w b) := by simp [phase]
  rw [star_mul,he, mul_assoc, ← mul_assoc (phase (w b)),phase_sq,one_mul]

theorem reorder_adjacent (w : B → List (C → ℕ)) (L R : List (C → ℕ)) (u v : C → ℕ)
    (b b' : B) (hb : w b = L ++ u :: v :: R) (hb' : w b' = L ++ v :: u :: R)
    (A : (B → ℂ) → (B → ℂ)) (ha : ∀ x, A x b = (-1 : ℂ)^sameCount u v * x b') (x : B → ℂ) :
    reorder w (A ((reorder w).symm x)) b = (-1 : ℂ)^((∑ c, u c) * ∑ c, v c) * x b' := by
  change phase (w b) * A _ b = _
  rw [ha]
  change phase (w b) * (_ * (phase (w b') * x b')) = _
  rw [hb,hb',← mul_assoc,← mul_assoc,adjacent_phase]

end SecantCubic.SignedModel.SlotOrder
