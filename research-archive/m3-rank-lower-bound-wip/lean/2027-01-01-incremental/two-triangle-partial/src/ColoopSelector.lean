import NormalizedCorners
import ProductRankClassification

/-! A zero Gale coordinate lifts to the exact normalized one-label
physical selector. Its native outer matrix is a nonzero dyad.
Both incoming products are literally inactive on the label, and
if their top factors vanish, the corrected double-top equations
are exact. No rank-three hypothesis or nonzero-shear assumption. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def VColoop (i:Fin 10):Prop:=∀d∈relationSpace D.R.V,d i=0

structure VColoopData (i:Fin 10) where
  B:D.normalV.normalSpace
  coeff:D.normalV.normalMap B=Pi.single i (1:K)
  outer:B.val=dyad ((D.R.W i).col 2) ((D.R.U i).row 2)

theorem VColoop_selector (i:Fin 10) (h:D.VColoop i):Nonempty (D.VColoopData i):=by
  classical
  have hw:Pi.single i (1:K)∈laneAnnihilator (relationSpace D.R.V):=by
    apply (laneAnnihilator_iff _ _).mpr
    intro d hd
    rw [single_dotProduct,one_mul]
    exact h d hd
  have hr:Pi.single i (1:K)∈D.normalV.normalMap.range:=by
    rw [D.normalV.normalMap_range,betaLin_range_annihilator]
    exact hw
  obtain ⟨B,hB⟩:=hr
  have hs:D.normalV.normalMap B∈coordinateSupport ({i}:Finset (Fin 10)):=by
    rw [hB]
    exact (coordinateSupport_iff _ _).mpr (by intro j hj;simp [Pi.single_apply,Ne.symm (by simpa using hj)])
  refine ⟨⟨B,hB,?_⟩⟩
  rw [D.normalized_V_outer_sum B {i} hs]
  have he:D.R.beta B.val i=1:=by
    have hb:=congrFun hB i
    change D.R.beta B.val i=(Pi.single i (1:K):Fin 10→K) i at hb
    simpa using hb
  simp [he,betaOuter]

theorem VColoop_forward_inactive (i:Fin 10) (h:D.VColoop i):
    maskEval (TFwd (D.C.x 5)) (D.R.U i)=0∨maskEval TPlus (D.R.W i)=0:=by
  apply (dyad2_zero_iff _ _).mp
  ext p q
  have hm:productWord (wordsOf (TFwd (D.C.x 5)) D.R.U) (wordsOf TPlus D.R.W) (p,q)∈D.codeVf:=
    Submodule.subset_span ⟨(p,q),rfl⟩
  exact h _ (D.codeVf_le hm)

theorem VColoop_reverse_inactive (i:Fin 10) (h:D.VColoop i):
    maskEval (TRev (D.C.x 1)) (D.R.W i)=0∨maskEval TMinus (D.R.U i)=0:=by
  apply (dyad2_zero_iff _ _).mp
  ext p q
  have hm:productWord (wordsOf (TRev (D.C.x 1)) D.R.W) (wordsOf TMinus D.R.U) (p,q)∈D.codeVr:=
    Submodule.subset_span ⟨(p,q),rfl⟩
  exact h _ (D.codeVr_le hm)

namespace VColoopData
variable {D} {i:Fin 10} (P:D.VColoopData i)

theorem beta_eval (j:Fin 10):D.R.beta P.B.val j=if j=i then 1 else 0:=by
  have he:=congrFun P.coeff j
  change D.R.beta P.B.val j=(Pi.single i (1:K):Fin 10→K) j at he
  simpa [Pi.single_apply,eq_comm] using he

theorem B_nonzero:P.B.val≠0:=by
  intro he
  have hh:=P.beta_eval i
  change D.R.betaLin P.B.val i=_ at hh
  rw [he,map_zero] at hh
  simp at hh

include P in
theorem coloop_outer_left_nonzero:(D.R.W i).col 2≠0:=by
  intro he
  apply P.B_nonzero
  rw [P.outer,he]
  simp [dyad]

include P in
theorem coloop_outer_right_nonzero:(D.R.U i).row 2≠0:=by
  intro he
  apply P.B_nonzero
  rw [P.outer,he]
  simp [dyad]

theorem doubleTop_eq_single:
    M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) P.B.val=
    dyad2 (maskEval (TFwd (D.C.x 5)) (D.R.U i)) (maskEval (TRev (D.C.x 1)) (D.R.W i)):=by
  rw [←D.normalized_doubleTop P.B]
  simp_rw [residualCoeffV,P.beta_eval]
  simp [dyad2,ite_smul]

theorem doubleTop_zero_of_topzero
    (h:maskEval (TFwd (D.C.x 5)) (D.R.U i)=0∨maskEval (TRev (D.C.x 1)) (D.R.W i)=0):
    M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) P.B.val=0:=by
  rw [P.doubleTop_eq_single]
  exact (dyad2_zero_iff _ _).mpr h

end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoop_selector
#print axioms ExactTriangleChart.VColoop_forward_inactive
#print axioms ExactTriangleChart.VColoop_reverse_inactive
#print axioms ExactTriangleChart.VColoopData.doubleTop_zero_of_topzero
end M3TwoTriangle
