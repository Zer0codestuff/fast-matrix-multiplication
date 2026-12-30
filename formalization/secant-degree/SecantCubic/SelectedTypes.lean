import SecantCubic.OrbitTypes
import SecantCubic.RowExchange
import SecantCubic.CubicLimit

/-!
# Extremal selection identifies the central types

Fix a color and freeze the other letters. The equivariant row-orbit transport
on that slice extends to the full tensor. Its only effect on the score is
the change in that color. Thus every nonzero Fourier coefficient of the
slice has the prescribed shape, for every ordering of its positions.
-/
noncomputable section
namespace SecantCubic
open Finset Equiv Matrix YD YoungIdem YoungOrth YoungRep Selection WordType
open scoped Classical

variable {κ : CubicFormat} {D : κ.Color → ℕ} {p : ℕ}

namespace Selection

abbrev Length (p : ℕ) (c : κ.Color) := κ.mult c * p

abbrev Order (p : ℕ) (c : κ.Color) := Pos κ p c ≃ Fin (Length p c)

def slotOrder (p : ℕ) (c : κ.Color) : Order p c :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

variable {c : κ.Color} (e : Order p c)

def strand (w : CubicWord κ D (Fin p)) := w c ∘ e.symm

def replace (w : CubicWord κ D (Fin p)) (u : Fin (Length p c) → Fin (D c)) :
    CubicWord κ D (Fin p) := Function.update w c (u ∘ e)

@[simp] theorem strand_replace (w : CubicWord κ D (Fin p)) (u : Fin (Length p c) → Fin (D c)) :
    strand e (replace e w u) = u := by funext a; simp [strand,replace]

@[simp] theorem replace_strand (w : CubicWord κ D (Fin p)) :
    replace e w (strand e w) = w := by
  funext b a
  by_cases hb : b = c
  · subst b; simp [strand,replace]
  · simp [replace,hb]

@[simp] theorem replace_twice (w : CubicWord κ D (Fin p))
    (u v : Fin (Length p c) → Fin (D c)) :
    replace e (replace e w u) v = replace e w v := by simp [replace]

def freeze (w : CubicWord κ D (Fin p)) :
    CubicForm κ D (Fin p) →ₗ[ℂ] WordType.Tensor (Length p c) (D c) where
  toFun f u := f (replace e w u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem freeze_move (w : CubicWord κ D (Fin p)) (π : Action κ p)
    (f : CubicForm κ D (Fin p)) :
    freeze e w (act π f) = tensorRep _ _ (e.permCongr (π c)) (freeze e (moveCubicWord π w) f) := by
  funext u
  change f (moveCubicWord π (replace e w u)) =
    f (replace e (moveCubicWord π w) (u ∘ e.permCongr (π c)))
  apply congrArg f
  funext b a
  by_cases hb : b = c
  · subst b; simp [moveCubicWord,replace,Equiv.permCongr]
  · simp [replace,hb,moveCubicWord]

def onStrand (M : WordType.Tensor (Length p c) (D c) →ₗ[ℂ] WordType.Tensor (Length p c) (D c))
    (he : ∀ π g, M (tensorRep _ _ π g) = tensorRep _ _ π (M g)) :
    Transport κ p D D where
  map :=
    { toFun := fun f w => M (freeze e w f) (strand e w)
      map_add' := by intro f g; funext w; simp
      map_smul' := by intro z f; funext w; simp }
  equivariant := by
    intro π f
    funext w
    change M (freeze e w (act π f)) (strand e w) =
      M (freeze e (moveCubicWord π w) f) (strand e (moveCubicWord π w))
    rw [freeze_move,he]
    change M _ (strand e w ∘ e.permCongr (π c)) = _
    apply congrArg (M (freeze e (moveCubicWord π w) f))
    funext k
    simp [strand,Equiv.permCongr,moveCubicWord]

theorem cols_strand (w : CubicWord κ D (Fin p)) :
    cols (strand e w) = fun j => heights (rows w) (c,j) :=
  cols_comp (w c) e.symm

theorem points_replace (w : CubicWord κ D (Fin p)) (u : Fin (Length p c) → Fin (D c)) :
    score (replace e w u) + points (Length p c) (cols (strand e w)) =
      score w + points (Length p c) (cols u) := by
  have he (z : CubicWord κ D (Fin p)) : score z =
      ∑ b, points (Length p b) (fun j => heights (rows z) (b,j)) := rfl
  rw [he,he,← add_sum_erase _ _ (mem_univ c),← add_sum_erase _ (fun b =>
    points (Length p b) (fun j => heights (rows w) (b,j))) (mem_univ c)]
  have heq (b) (hb : b ∈ univ.erase c) :
      (fun j => heights (rows (replace e w u)) (b,j)) =
      fun j => heights (rows w) (b,j) := by
    funext j
    simp [heights,rows,replace,(mem_erase.mp hb).1]
  rw [← cols_strand e (replace e w u),strand_replace,← cols_strand e w]
  have hsum := sum_congr (s₁ := univ.erase c) rfl (fun b hb =>
    congrArg (points (Length p b)) (heq b hb))
  rw [hsum]
  omega


theorem Selected.shape {n : κ.Color × ℕ → ℕ} {f : CubicForm κ D (Fin p)}
    (hs : Selected f n) (w : CubicWord κ D (Fin p)) (μ : YDiag (Length p c))
    (hμ : packet μ (strand e w) (freeze e w f) ≠ 0) :
    μ.1.colLen = fun j => n (c,j) := by
  obtain ⟨z,_,hn,hsupp,hmax⟩ := hs
  obtain ⟨π,hπ⟩ := packet_orbit μ (strand e w) (freeze e w f) hμ
  let τ : Action κ p := Function.update (1 : Action κ p) c (e.symm.permCongr π)
  have heq : replace e w (strand e w ∘ π) = moveCubicWord τ w := by
    funext b a
    by_cases hb : b = c
    · subst b; simp [replace,strand,moveCubicWord,τ,Equiv.permCongr]
    · simp [replace,moveCubicWord,τ,hb]
  have hw : rows w = rows z := by
    change f (replace e w (strand e w ∘ π)) ≠ 0 at hπ
    rw [heq] at hπ
    exact (rows_act τ w).symm.trans (hsupp _ hπ)
  have hs : score w = score z := by simp only [score,hw]
  rw [hn,← hw,← cols_strand e w]
  apply packet_shape μ _ _ hμ
  intro M he u hu
  have hh : (onStrand e M he).map f (replace e w u) ≠ 0 := by
    change M (freeze e (replace e w u) f) (strand e (replace e w u)) ≠ 0
    rw [strand_replace]
    have h : freeze e (replace e w u) f = freeze e w f := by
      funext a
      exact congrArg f (replace_twice e w u a)
    rwa [h]
  have := hmax D (fun _ => le_rfl) _ _ hh
  have := points_replace e w u
  omega

/-- Position permutations on just one strand. -/
def singleAction (π : Perm (Fin (Length p c))) : Action κ p :=
  Function.update (1 : Action κ p) c (e.symm.permCongr π)

theorem strand_move (π : Action κ p) (w : CubicWord κ D (Fin p)) :
    strand e (moveCubicWord π w) = strand e w ∘ e.permCongr (π c) := by
  funext k
  simp [strand,moveCubicWord,Equiv.permCongr]

theorem single_move (π : Perm (Fin (Length p c))) (w : CubicWord κ D (Fin p)) :
    moveCubicWord (singleAction e π) w = replace e w (strand e w ∘ π) := by
  funext b a
  by_cases hb : b = c
  · subst b; simp [replace,strand,moveCubicWord,singleAction,Equiv.permCongr]
  · simp [replace,moveCubicWord,singleAction,hb]

def strandRep (D : κ.Color → ℕ) :
    Perm (Fin (Length p c)) →* Module.End ℂ (CubicForm κ D (Fin p)) where
  toFun π :=
    { toFun := act (singleAction e π)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext w
    change f (moveCubicWord (singleAction e 1) w) = f w
    rw [single_move]
    exact congrArg f (replace_strand e w)
  map_mul' σ π := by
    apply LinearMap.ext
    intro f
    funext w
    change f (moveCubicWord (singleAction e (σ * π)) w) =
        f (moveCubicWord (singleAction e π) (moveCubicWord (singleAction e σ) w))
    rw [single_move,single_move,single_move,strand_replace,replace_twice]
    rfl

theorem central_slice (μ : YDiag (Length p c)) (f : CubicForm κ D (Fin p))
    (w : CubicWord κ D (Fin p)) :
    centralIdem (strandRep e D) μ f w =
      centralIdem (tensorRep _ _) μ (freeze e w f) (strand e w) := by
  simp only [centralIdem,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  change _ * f (moveCubicWord (singleAction e π) w) = _
  rw [single_move]
  rfl


theorem Selected.central_shape {n : κ.Color × ℕ → ℕ} {f : CubicForm κ D (Fin p)}
    (hs : Selected f n) (μ : YDiag (Length p c)) (h : centralIdem (strandRep e D) μ f ≠ 0) :
    μ.1.colLen = fun j => n (c,j) := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp h
  change centralIdem (strandRep e D) μ f w ≠ 0 at hw
  rw [central_slice,packet_trace] at hw
  apply hs.shape e w μ
  intro hz
  simp [hz] at hw

theorem colLen_injective {N : ℕ} {μ ν : YDiag N} (h : μ.1.colLen = ν.1.colLen) : μ = ν := by
  apply Subtype.ext
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,h]

theorem Selected.central_fixed {n : κ.Color × ℕ → ℕ} {f : CubicForm κ D (Fin p)}
    (hs : Selected f n) (μ : YDiag (Length p c)) (h : μ.1.colLen = fun j => n (c,j)) :
    centralIdem (strandRep e D) μ f = f := by
  have hsum := congrArg (fun M => M f) (sum_centralIdem (strandRep e D))
  simp only [LinearMap.sum_apply,one_apply_eq_self] at hsum
  rw [sum_eq_single μ] at hsum
  · exact hsum
  · intro ν _ hne
    by_contra hn
    exact hne (colLen_injective ((hs.central_shape e ν hn).trans h.symm))
  · simp

theorem Transport.central {E : κ.Color → ℕ} (M : Transport κ p D E)
    (μ : YDiag (Length p c)) (f : CubicForm κ D (Fin p)) :
    M.map (centralIdem (strandRep e D) μ f) = centralIdem (strandRep e E) μ (M.map f) := by
  simp only [centralIdem,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  exact congrArg (fun x => _ • x) (M.equivariant (singleAction e π) f)

end Selection

namespace CubicState

variable (u : CubicState κ)

/-- The selected Young diagram, independent of the order on the strand. -/
def diagram (c : κ.Color) : YDiag (Length u.p c) :=
  ⟨ofColFn (fun j => u.n (c,j)) (u.sorted c) (Length u.p c) (u.outside c),
    ofColFn_card.trans (u.total c)⟩

theorem diagram_cols (c : κ.Color) : (u.diagram c).1.colLen = fun j => u.n (c,j) := by
  funext j
  exact ofColFn_colLen (hanti := u.sorted c) (hout := u.outside c) j

theorem selected_type (h : u.Selected) {c : κ.Color} (e : Order u.p c) :
    centralIdem (strandRep e _) (u.diagram c) u.f = u.f :=
  Selection.Selected.central_fixed e h _ (u.diagram_cols c)

end CubicState
end SecantCubic
