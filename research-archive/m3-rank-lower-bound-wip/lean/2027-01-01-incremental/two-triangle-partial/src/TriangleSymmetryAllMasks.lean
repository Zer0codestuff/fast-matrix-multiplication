import TriangleSymmetryMasks

/-! All six literal critical codes transport through the exact
transpose chart. Generic word equalities confine the coordinate
calculation to the already verified per-factor masks. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

theorem triRef_words_forward (v:Fin 10→Mat3 K) (h:∀i,v i 0 0=-v i 1 0 ∧ v i 1 1=0) (x:K):
    wordsOf (TFwd x) (fun i=>triRef (v i))=wordsOf (TRev x) v:=by
  funext j i
  exact congrFun (triRef_forward _ (h i).1 (h i).2 _) j

theorem triRef_words_reverse (v:Fin 10→Mat3 K) (h:∀i,v i 0 0=-v i 1 0 ∧ v i 1 1=0) (x:K):
    wordsOf (TRev x) (fun i=>triRef (v i))=wordsOf (TFwd x) v:=by
  funext j i
  exact congrFun (triRef_reverse _ (h i).1 (h i).2 _) j

theorem triRef_words_plus (v:Fin 10→Mat3 K) (h:∀i,v i 0 0=-v i 1 0 ∧ v i 1 1=0):
    wordsOf TPlus (fun i=>triRef (v i))=fun j i=>negFirst2 (fun p=>wordsOf TMinus v p i) j:=by
  funext j i
  exact congrFun (triRef_plus _ (h i).1 (h i).2) j

theorem triRef_words_minus (v:Fin 10→Mat3 K) (h:∀i,v i 0 0=-v i 1 0 ∧ v i 1 1=0):
    wordsOf TMinus (fun i=>triRef (v i))=fun j i=>negFirst2 (fun p=>wordsOf TPlus v p i) j:=by
  funext j i
  exact congrFun (triRef_minus _ (h i).1 (h i).2) j

namespace ExactTriangleChart
variable (D:ExactTriangleChart K) (hmax:AtomBound6 (K:=K))

theorem trans_codeVr:(D.transChart hmax).codeVr=D.codeVf:=by
  change productCode (wordsOf (TRev (D.C.x 5)) (fun i=>triRef (D.R.U i)))
    (wordsOf TMinus (fun i=>triRef (D.R.W i)))=_
  rw [triRef_words_reverse _ D.residual_U_constraints,triRef_words_minus _ D.residual_W_constraints,productCode_neg_second_first] <;>rfl

theorem trans_codeWf:(D.transChart hmax).codeWf=D.codeUr:=by
  change productCode (wordsOf (TFwd (D.C.x 4)) (fun i=>triRef (D.R.V i)))
    (wordsOf TPlus (fun i=>triRef (D.R.W i)))=_
  rw [triRef_words_forward _ D.residual_V_constraints,triRef_words_plus _ D.residual_W_constraints,productCode_neg_second_first] <;>rfl

theorem trans_codeWr:(D.transChart hmax).codeWr=D.codeUf:=by
  change productCode (wordsOf (TRev (D.C.x 3)) (fun i=>triRef (D.R.W i)))
    (wordsOf TMinus (fun i=>triRef (D.R.V i)))=_
  rw [triRef_words_reverse _ D.residual_W_constraints,triRef_words_minus _ D.residual_V_constraints,productCode_neg_second_first] <;>rfl

theorem trans_codeUf:(D.transChart hmax).codeUf=D.codeWr:=by
  change productCode (wordsOf (TFwd (D.C.x 2)) (fun i=>triRef (D.R.U i)))
    (wordsOf TPlus (fun i=>triRef (D.R.V i)))=_
  rw [triRef_words_forward _ D.residual_U_constraints,triRef_words_plus _ D.residual_V_constraints,productCode_neg_second_first] <;>rfl

theorem trans_codeUr:(D.transChart hmax).codeUr=D.codeWf:=by
  change productCode (wordsOf (TRev (D.C.x 0)) (fun i=>triRef (D.R.V i)))
    (wordsOf TMinus (fun i=>triRef (D.R.U i)))=_
  rw [triRef_words_reverse _ D.residual_V_constraints,triRef_words_minus _ D.residual_U_constraints,productCode_neg_second_first] <;>rfl

end ExactTriangleChart
#print axioms ExactTriangleChart.trans_codeVr
#print axioms ExactTriangleChart.trans_codeWf
#print axioms ExactTriangleChart.trans_codeWr
#print axioms ExactTriangleChart.trans_codeUf
#print axioms ExactTriangleChart.trans_codeUr
end M3TwoTriangle
