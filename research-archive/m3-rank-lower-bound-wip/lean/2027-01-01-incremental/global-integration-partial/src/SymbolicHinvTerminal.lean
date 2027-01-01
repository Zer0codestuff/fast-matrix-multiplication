import HinvMappedSmallFrame
import HinvMappedLargeFrame

/-! Invertible short Hankel branch of the genuinely moving
zero-station d3/e5 chart. The effective pair compression,
rank-two response geometry and common-row exception are all
derived from the literal tape. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_hinv_rank_six_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (hd:P.d=3) (S:RationalMovingZeroStation T P hd)
    (hRank:(movingHankel6 S.S.r).rank=6):False := by
  let L:=SourceClosure K
  have hmin:T.IsMinimal:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hV(i:I):T.V i≠0:=(fun he=>hmin.no_zero_product i (by intro p q q' s s' p';simp [he]))
  obtain ⟨D⟩:=hinv_mapped_frame hm hi hAtoms S.S hRank
  let R:=Submodule.span L (Set.range D.b)
  by_cases hsmall:Module.finrank L R≤1
  · exact mapped_hinv_small_frame_impossible S D hV hsmall
  have hB:LinearIndependent L D.b:=by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    change 2≤Module.finrank L R
    omega
  exact mapped_hinv_large_frame_impossible S D hm.1 hi hV hB

set_option pp.fullNames true
#print axioms symbolic_hinv_rank_six_impossible
end M3Integration
