import SymbolicLowGroupCount
import SymbolicAnnihilatorProbe
import RationalSevenGroupExclusion

/-! Any remaining zero-station chart is genuinely moving, has
at most four low directions and at least eight active directions.
This is the exact starting data for the remaining high-fibre proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_high_group_spec
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (sigma:I→SourceField K)
    (hsigma:∀ i,S.w i≠0→sigma i≠0)
    (hA:∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
      sigma i • S.A (affineQuad (S.t (S.g i)))) :
    ∀ j∉symbolicLowGroups S,∃ U:MatThree (SourceField K),∀ i,S.g i=j→S.w i≠0→(symbolicTape T).U i=sigma i • U := by
  intro j hj
  rcases symbolic_group_low_high_scaled T S.A S.g S.w sigma S.t hsigma hA j with h|h
  · obtain ⟨i,hi0,hi1⟩:=S.hact j
    exact False.elim (hj ((symbolicLowGroups_spec S j).mpr ⟨i,hi0,hi1,h i hi0 hi1⟩))
  · exact h

theorem symbolic_moving_ge_eight
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (S:RationalZeroStationData T) (sigma:I→SourceField K)
    (hA:∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
      sigma i • S.A (affineQuad (S.t (S.g i))))
    (hLc:(symbolicLowGroups S).card≤4)
    (hHigh:∀ j∉symbolicLowGroups S,∃ U:MatThree (SourceField K),∀ i,S.g i=j→S.w i≠0→(symbolicTape T).U i=sigma i • U):8≤S.n := by
  by_contra! hn
  obtain ⟨f,theta,hfe,hft⟩:=symbolic_annihilator_exists (K:=K)
  exact field_seven_group_moving_quartic_exclusion (symbolicTape T) (symbolicTape_exact h)
    (symbolicSource K) f theta hfe hft S.A S.g S.w sigma S.t S.ht (by omega)
    hA S.C S.hC S.hCI (symbolicLowGroups S) hLc hHigh

set_option pp.fullNames true
#print axioms symbolic_high_group_spec
#print axioms symbolic_moving_ge_eight
end M3Integration
