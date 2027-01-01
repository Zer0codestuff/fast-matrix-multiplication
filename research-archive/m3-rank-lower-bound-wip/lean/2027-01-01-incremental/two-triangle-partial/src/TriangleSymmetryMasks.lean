import TriangleSymmetryExact
import TriangleRefEntries
import TwoTriangleProductCodes

/-! Mask transport is literal: conjugated transpose fixes p,q and
c, exchanges a,b with signs. Thus forward/reverse exchange and
star first coordinates change sign; zero masks, product-code ranks
and projective fixed directions transport in every characteristic. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def negFirst2 (v:Fin 2→K):Fin 2→K:=![-v 0,v 1]

theorem triRef_core (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0):
    M3Foundation.TwoTriangle.coreRead (triRef M)=
      ![M 1 0,M 0 1,-(M 2 0-M 2 1),-M 0 2,M 2 2]:=by
  rw [triRef_formula]
  funext j
  fin_cases j <;>simp [M3Foundation.TwoTriangle.coreRead,triRef,triConj,triJ,triJi,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_succ,h0,h1] <;>ring

theorem triRef_forward (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0) (x:K):
    maskEval (M3Foundation.TwoTriangle.forward x) (triRef M)=maskEval (M3Foundation.TwoTriangle.reverse x) M:=by
  rw [triRef_formula]
  funext j
  fin_cases j <;>simp [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.reverse,M3Foundation.TwoTriangle.ev_add,
    M3Foundation.TwoTriangle.ev_sub,M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord,
    triRef,triConj,triJ,triJi,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,h0,h1] <;>ring

theorem triRef_reverse (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0) (x:K):
    maskEval (M3Foundation.TwoTriangle.reverse x) (triRef M)=maskEval (M3Foundation.TwoTriangle.forward x) M:=by
  rw [triRef_formula]
  funext j
  fin_cases j <;>simp [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.reverse,M3Foundation.TwoTriangle.ev_add,
    M3Foundation.TwoTriangle.ev_sub,M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord,
    triRef,triConj,triJ,triJi,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,h0,h1] <;>ring

theorem triRef_plus (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0):
    maskEval M3Foundation.TwoTriangle.plusStar (triRef M)=negFirst2 (maskEval M3Foundation.TwoTriangle.minusStar M):=by
  rw [triRef_formula]
  funext j
  fin_cases j <;>simp [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_sub,
    M3Foundation.TwoTriangle.ev_coord,negFirst2,triRef,triConj,triJ,triJi,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_succ,h0,h1] <;>ring

theorem triRef_minus (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0):
    maskEval M3Foundation.TwoTriangle.minusStar (triRef M)=negFirst2 (maskEval M3Foundation.TwoTriangle.plusStar M):=by
  rw [triRef_formula]
  funext j
  fin_cases j <;>simp [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_sub,
    M3Foundation.TwoTriangle.ev_coord,negFirst2,triRef,triConj,triJ,triJi,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_succ,h0,h1] <;>ring

theorem productCode_neg_second_first (u v:Fin 2→Fin 10→K):
    productCode u (fun j i=>negFirst2 (fun p=>v p i) j)=productCode u v:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨pq,rfl⟩
    rcases pq with ⟨p,q⟩
    fin_cases q
    · have he:productWord u (fun j i=>negFirst2 (fun p=>v p i) j) (p,0)=-(productWord u v (p,0)):=by
        funext i;simp [productWord,negFirst2]
      change productWord u (fun j i=>negFirst2 (fun p=>v p i) j) (p,0)∈productCode u v
      rw [he];exact Submodule.neg_mem _ (Submodule.subset_span ⟨(p,0),rfl⟩)
    · exact Submodule.subset_span ⟨(p,1),rfl⟩
  · apply Submodule.span_le.mpr
    rintro w ⟨pq,rfl⟩
    rcases pq with ⟨p,q⟩
    fin_cases q
    · have he:productWord u v (p,0)=-(productWord u (fun j i=>negFirst2 (fun p=>v p i) j) (p,0)):=by
        funext i;simp [productWord,negFirst2]
      change productWord u v (p,0)∈productCode u (fun j i=>negFirst2 (fun p=>v p i) j)
      rw [he];exact Submodule.neg_mem _ (Submodule.subset_span ⟨(p,0),rfl⟩)
    · exact Submodule.subset_span ⟨(p,1),rfl⟩

namespace ExactTriangleChart
variable (D:ExactTriangleChart K) (hmax:AtomBound6 (K:=K))

theorem cycle_codeVf:(D.cycleChart hmax).codeVf=D.codeWf:=rfl
theorem cycle_codeVr:(D.cycleChart hmax).codeVr=D.codeWr:=rfl
theorem cycle_codeWf:(D.cycleChart hmax).codeWf=D.codeUf:=rfl
theorem cycle_codeWr:(D.cycleChart hmax).codeWr=D.codeUr:=rfl
theorem cycle_codeUf:(D.cycleChart hmax).codeUf=D.codeVf:=rfl
theorem cycle_codeUr:(D.cycleChart hmax).codeUr=D.codeVr:=rfl

theorem trans_codeVf:(D.transChart hmax).codeVf=D.codeVr:=by
  change productCode (wordsOf (M3Foundation.TwoTriangle.forward (D.C.x 1)) (fun i=>triRef (D.R.W i)))
    (wordsOf M3Foundation.TwoTriangle.plusStar (fun i=>triRef (D.R.U i)))=_
  have htop:wordsOf (M3Foundation.TwoTriangle.forward (D.C.x 1)) (fun i=>triRef (D.R.W i))=
      wordsOf (M3Foundation.TwoTriangle.reverse (D.C.x 1)) D.R.W:=by
    funext j i
    exact congrFun (triRef_forward _ (D.residual_W_constraints i).1 (D.residual_W_constraints i).2 _) j
  have hstar:wordsOf M3Foundation.TwoTriangle.plusStar (fun i=>triRef (D.R.U i))=
      fun j i=>negFirst2 (fun p=>wordsOf M3Foundation.TwoTriangle.minusStar D.R.U p i) j:=by
    funext j i
    exact congrFun (triRef_plus _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2) j
  rw [htop,hstar,productCode_neg_second_first] <;>rfl

end ExactTriangleChart
#print axioms triRef_core
#print axioms triRef_forward
#print axioms triRef_reverse
#print axioms triRef_plus
#print axioms triRef_minus
#print axioms productCode_neg_second_first
#print axioms ExactTriangleChart.trans_codeVf
end M3TwoTriangle
