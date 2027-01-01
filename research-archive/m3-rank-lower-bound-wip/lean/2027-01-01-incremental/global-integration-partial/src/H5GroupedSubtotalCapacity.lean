import WeightedDyadSylvester
import PolynomialDyadFrameOpen
import LiteralTwoCapacity
import LiteralThreeCapacityTerminal
import LiteralWeakFourExact

/-! Capacity for a genuine grouped subtotal AFTER disjoint common-factor
rebases have made the chosen aggregates literal terms of an exact tape.
No capacity statement is made for virtual aggregate families. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped BigOperators Matrix
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]

def weightedLiteralUV (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (J:Finset I) (w:I→F):Matrix (Fin 3×Fin 3) (Fin 3×Fin 3) F:=
  ∑j:J,w j.val • Matrix.vecMulVec (flattenThreeDyad (T.U j.val)) (flattenThreeDyad (T.V j.val))

theorem weighted_literal_UV_rank_sum
    {T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I} (J:Finset I) (w:I→F)
    (hw:∀i∈J,w i≠0):
    Module.finrank F (labelSpan (K:=F) T.U J)+Module.finrank F (labelSpan (K:=F) T.V J)≤
      J.card+(weightedLiteralUV T J w).rank := by
  have h:=weighted_dyad_sylvester (fun i:J=>flattenThreeDyad (T.U i.val))
    (fun i:J=>flattenThreeDyad (T.V i.val)) (fun i=>w i.val) (fun i=>hw i.val i.property)
  rw [flattenThreeDyad_span_rank,flattenThreeDyad_span_rank,Fintype.card_coe] at h
  exact h

/-- The precise two small-bank profiles used by passive-root absorption.
The tape must be exact at the field where the aggregates were made literal. -/
theorem small_grouped_subtotal_not_rank_one
    {T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (J:Finset I) (w:I→F) (hw:∀i∈J,w i≠0)
    (hCase:(J.card=5∧4≤Module.finrank F (labelSpan (K:=F) T.V J))∨
      (6≤J.card∧J.card≤8∧5≤Module.finrank F (labelSpan (K:=F) T.V J))):
    2≤(weightedLiteralUV T J w).rank := by
  by_contra! hRank
  have hSum:=weighted_literal_UV_rank_sum (T:=T) J w hw
  rcases hCase with ⟨h5,hV⟩|⟨h6,h8,hV⟩
  · have hc:=literalTwoCapacity_U h hi J (by omega)
    omega
  · by_cases hJ6:J.card=6
    · have hc:=literalTwoCapacity_U h hi J (by omega)
      omega
    by_cases hJ7:J.card=7
    · have hc:=literalThreeCapacity_U h hi J (by omega)
      omega
    have hc:=literalWeakFourCapacity_W h.rotate hi J (by
      change Module.finrank F (labelSpan (K:=F) T.U J)≤4
      omega)
    omega

set_option pp.fullNames true
#print axioms weighted_literal_UV_rank_sum
#print axioms small_grouped_subtotal_not_rank_one
end M3Integration
