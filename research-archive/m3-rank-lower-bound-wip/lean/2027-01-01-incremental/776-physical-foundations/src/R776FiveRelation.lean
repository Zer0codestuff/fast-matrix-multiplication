import R776FiveStationData
import PlaneFiveOldRelations730

noncomputable section
namespace M3Critical776
open M3Single222 M3OneMiss M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => Tape730 (K:=K)

theorem FiveStation776.shared_relation_zero {T:Tape} (D:FiveStation776 T)
    (v:{i//i∈Finset.univ\D.I₀}→K)
    (hv:v∈exteriorRelations T (Finset.univ\D.I₀))
    (i:{j//j∈Finset.univ\D.I₀}) (hi:i.val∈D.S.C) (hne:i.val≠D.X):v i=0:=by
  classical
  obtain ⟨j,hj,honly⟩:=D.shared i.val hi hne
  apply relation_zero_single_support730 T (Finset.univ\D.I₀) i
    (Matrix.vecMulVec (D.S.q j) (D.S.p j)) _ _ v hv
  · have hh:i.val∈activeSlice T.rotate (Matrix.vecMulVec (D.S.q j) (D.S.p j)):=by rwa [D.S.Aeq]
    simpa [activeSlice,MatrixTape.alpha] using hh
  · intro l hl
    by_contra hn
    have hh:l.val∈D.S.A j:=by
      rw [←D.S.Aeq]
      simpa [activeSlice,MatrixTape.alpha] using hn
    exact hl (Subtype.ext (honly l.val hh (Finset.mem_sdiff.mp l.property).2))


#print axioms FiveStation776.shared_relation_zero
end M3Critical776
