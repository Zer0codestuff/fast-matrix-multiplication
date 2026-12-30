import SecantCubic.ColorWord

/-!
# Extracting a joint Young component from a selected form

Evaluation on the orbit of one nonzero word suffices. Retain a single
nonzero Fourier row, with its entire tuple of column indices variable.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Matrix Selection YoungIdem YoungRep YoungOrth YD
open scoped Classical

variable {κ : CubicFormat} {p : ℕ} {D : κ.Color → ℕ} {ι : Type}

def positionsOf (σ : Labels κ p) : Action κ p :=
  fun c => (Selection.slotOrder p c).symm.permCongr (σ c)

def regular (z : CubicWord κ D (Fin p)) : Model κ p D Unit where
  map :=
    { toFun := fun f σ _ => f (moveCubicWord (positionsOf σ) z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  equivariant := by
    intro c π f
    funext σ i
    change f (moveCubicWord (singleAction (Selection.slotOrder p c) π)
      (moveCubicWord (positionsOf σ) z)) = f (moveCubicWord (positionsOf (σ * shift c π)) z)
    rw [moveCubicWord_mul]
    congr 2
    funext d
    by_cases hd : d = c
    · subst d; simp [positionsOf,singleAction,shift,Equiv.permCongr_mul]
    · simp [positionsOf,singleAction,shift,hd]

theorem regular_nonzero (f : CubicForm κ D (Fin p)) (hf : f ≠ 0) :
    ∃ z b, transform κ p Unit ((regular z).map f) (b,()) ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hf
  refine ⟨z,?_⟩
  by_contra! h
  have he := transform_mass ((regular z).map f)
  have hz' : (regular z).map f 1 () ≠ 0 := by
    have e : moveCubicWord (positionsOf (1 : Labels κ p)) z = z := by
      funext c a
      simp [positionsOf,moveCubicWord,permCongr_apply]
    change f _ ≠ 0
    rw [e]; exact hz
  simp only [Fintype.sum_unique,h,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,massSq] at he
  have hp : 0 < ∑ σ, ‖(regular z).map f σ ()‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz')⟩
  exact hp.ne he

abbrev Tabs (μ : Shapes κ p) := (c : κ.Color) → SYT (μ c).1

structure Packet (μ : Shapes κ p) (D : κ.Color → ℕ) where
  map : CubicForm κ D (Fin p) →ₗ[ℂ] (Tabs μ → ℂ)
  equivariant : ∀ c π f T,
    map (strandRep (Selection.slotOrder p c) D π f) T =
      ∑ U, yMatN (μ c) π (T c) U * map f (Function.update T c U)

abbrev shapesOf (b : Basis κ p) : Shapes κ p := fun c => (b c).1

def columns (b : Basis κ p) (T : Tabs (shapesOf b)) : Basis κ p :=
  fun c => ⟨(b c).1,(b c).2.1,T c⟩

theorem columns_update (b : Basis κ p) (T : Tabs (shapesOf b)) (c : κ.Color)
    (U : SYT (b c).1.1) :
    changeColumn (columns b T) c U = columns b (Function.update T c U) := by
  funext d
  by_cases hd : d = c
  · subst d
    unfold changeColumn columns
    rw [Function.update_self,Function.update_self]
  · unfold changeColumn columns
    rw [Function.update_of_ne hd,Function.update_of_ne hd]

def Model.packet (M : Model κ p D ι) (b : Basis κ p) (i : ι) : Packet (shapesOf b) D where
  map :=
    { toFun := fun f T => transform κ p ι (M.map f) (columns b T,i)
      map_add' := by intro f g; funext T; simp
      map_smul' := by intro z f; funext T; simp }
  equivariant := by
    intro c π f T
    simp only [LinearMap.coe_mk,AddHom.coe_mk,M.equivariant,transform_translate]
    refine sum_congr rfl fun U _ => ?_
    rw [show changeColumn (columns b T) c U = _ from columns_update b T c U]
    rfl

theorem exists_packet (u : CubicState κ) (hu : u.Selected) :
    ∃ J : Packet u.diagram (fun c => u.n (c,0)), J.map u.f ≠ 0 := by
  obtain ⟨z,b,hb⟩ := regular_nonzero u.f u.ne
  have hs : u.diagram = shapesOf b := by
    funext c
    apply colLen_injective
    rw [u.diagram_cols]
    symm
    apply Selection.Selected.central_shape (Selection.slotOrder u.p c) hu
    intro hz
    apply hb
    rw [← (regular z).central b () c]
    change centralIdem _ (b c).1 _ = 0 at hz
    rw [hz,map_zero,map_zero]; rfl
  rw [hs]
  refine ⟨(regular z).packet b (),fun h => hb ?_⟩
  exact congrFun h (fun c => (b c).2.2)

end SecantCubic.Cut
