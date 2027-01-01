import BMixedSliceChecks0Pack
import BMixedSliceChecks1Pack
import BMixedSliceChecks2Pack


/- SOURCE R09MixedSliceCert.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
theorem mixedCell_all (t:Fin 3) (a b c:Fin 6):mixedCellCheck t a b c=true:=by
  fin_cases t
  · fin_cases a
    · exact mixedCell0_0 b c
    · exact mixedCell0_1 b c
    · exact mixedCell0_2 b c
    · exact mixedCell0_3 b c
    · exact mixedCell0_4 b c
    · exact mixedCell0_5 b c
  · fin_cases a
    · exact mixedCell1_0 b c
    · exact mixedCell1_1 b c
    · exact mixedCell1_2 b c
    · exact mixedCell1_3 b c
    · exact mixedCell1_4 b c
    · exact mixedCell1_5 b c
  · fin_cases a
    · exact mixedCell2_0 b c
    · exact mixedCell2_1 b c
    · exact mixedCell2_2 b c
    · exact mixedCell2_3 b c
    · exact mixedCell2_4 b c
    · exact mixedCell2_5 b c

def mixedSliceAt (q r:K) (t:Fin 3):Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K:=
  if t=0 then mixedSliceA q r else if t=1 then mixedSliceB q r else mixedSliceC r q

def mixedNativePoint (x:Fin 6→K):Fin 6→K:=![1,x 1,x 2,0,0,1-x 2]
theorem mixedAtVars_eval (x:Fin 6→K) (i:Fin 6):evalP x (mixedAtVars i)=mixedNativePoint x i:=by
  fin_cases i <;>simp [mixedAtVars,mixedNativePoint]

def mixedParamField (q r:K):Fin 3→K:=![1,q,r]
theorem mixedParam_eval (x:Fin 6→K) (i:Fin 3):evalP x (mixedParam i)=mixedParamField (x 1) (x 2) i:=by
  fin_cases i <;>simp [mixedParam,mixedParamField]

/-- Evaluate the unchanged matrix syntactically once for arbitrary
nine expressions. This avoids repeating the 36-cell expansion in all
three mixed banks. -/
theorem zeroExprMatrix_args_eval (x:Fin 9→K) (p q r a b c d e f:SliceExpr) (i j:Fin 6):
    exprEval x (zeroExprMatrix p q r a b c d e f i j)=
    zeroMatrix (exprEval x p) (exprEval x q) (exprEval x r) (exprEval x a)
      (exprEval x b) (exprEval x c) (exprEval x d) (exprEval x e) (exprEval x f) i j:=by
  fin_cases i <;>fin_cases j <;>rfl

theorem mixedExpr_eval_sub (x:Fin 9→K) (a b:SliceExpr):
    exprEval x (a-b)=exprEval x a-exprEval x b:=rfl
theorem mixedExpr_eval_one (x:Fin 9→K):exprEval x (1:SliceExpr)=1:=rfl

theorem mixedExpr_eval (x:Fin 9→K) (t:Fin 3) (i j:Fin 6):
    exprEval x (mixedExpr t i j)=
    (if t=0 then mixedMatrixA (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    else if t=1 then mixedMatrixB (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    else mixedMatrixC (x 0) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)) i j:=by
  fin_cases t
  · by_cases h:j=1
    · by_cases h3:i=3 <;>by_cases h0:i=0 <;>
        simp [mixedExpr,mixedMatrixA,h,h3,h0,exprEval,mixedExpr_eval_sub,mixedExpr_eval_one,zeroExprMatrix_args_eval] <;>ring
    · simp [mixedExpr,mixedMatrixA,h,exprEval,mixedExpr_eval_sub,mixedExpr_eval_one,zeroExprMatrix_args_eval] <;>ring
  · by_cases h:i=1∧(j=2∨j=5) <;>
      simp [mixedExpr,mixedMatrixB,h,exprEval,mixedExpr_eval_sub,mixedExpr_eval_one,zeroExprMatrix_args_eval] <;>ring
  · by_cases h:i=2∨i=5
    · by_cases h3:j=3 <;>by_cases h0:j=0 <;>
        simp [mixedExpr,mixedMatrixC,h,h3,h0,exprEval,mixedExpr_eval_sub,mixedExpr_eval_one,zeroExprMatrix_args_eval] <;>ring
    · simp [mixedExpr,mixedMatrixC,h,exprEval,mixedExpr_eval_sub,mixedExpr_eval_one,zeroExprMatrix_args_eval] <;>ring

theorem mixedCoeffPoly_eval (x:Fin 6→K) (t:Fin 3) (a b c:Fin 6):
    evalP x (mixedCoeffPoly t a b c)=mixedSliceAt (x 1) (x 2) t (e6 a) b c:=by
  unfold mixedCoeffPoly
  rw [exprPoly_eval,mixedExpr_eval]
  fin_cases t <;>fin_cases a <;>
    simp [mixedCoeffVars,mixedParam_eval,mixedParamField,mixedSliceAt,mixedSliceA,mixedSliceB,mixedSliceC,e6]

def mixedTransformed (x:Fin 6→K) (t:Fin 3) (a b c:Fin 6):K:=
  basisAction (mixedParamField (x 1) (x 2) t) a fun i=>
  basisAction (mixedParamField (x 1) (x 2) (t+1)) b fun j=>
  basisAction (mixedParamField (x 1) (x 2) (t+2)) c fun k=>
    evalTensor (mixedNativePoint x) (rotatedTensor canonicalBase t) i j k

theorem mixedTransformed_eq_coeff (x:Fin 6→K) (t:Fin 3) (a b c:Fin 6):
    mixedTransformed x t a b c=mixedSliceAt (x 1) (x 2) t (e6 a) b c:=by
  have h:=eqCheck_correct nilBase x (mixedCell_all t a b c)
  change evalP x (mixedTransformedP t a b c)=evalP x (mixedCoeffPoly t a b c) at h
  rw [mixedCoeffPoly_eval] at h
  unfold mixedTransformedP at h
  simp only [basisActionP_eval,mixedParam_eval] at h
  have he (i j k:Fin 6):evalP x (rotatedTensor (fun a b c=>substitute mixedAtVars (canonicalBase a b c)) t i j k)=
      evalTensor (mixedNativePoint x) (rotatedTensor canonicalBase t) i j k:=by
    fin_cases t <;>simp [rotatedTensor,substitute_eval,mixedAtVars_eval,evalTensor]
  simp_rw [he] at h
  exact h

theorem e6_sum_repr (x:Test6 K): (∑a:Fin 6,x a•e6 a)=x:=by
  funext j
  change (∑a:Fin 6,x a*e6 a j)=x j
  rw [Finset.sum_eq_single j]
  · simp [e6]
  · intro a _ ha; simp [e6,ha]
  · simp

theorem mixedSlice_linear (q r:K) (t:Fin 3) (x:Test6 K) (i j:Fin 6):
    (∑a:Fin 6,x a*mixedSliceAt q r t (e6 a) i j)=mixedSliceAt q r t x i j:=by
  have hh:=congrArg (mixedSliceAt q r t) (e6_sum_repr x)
  simp only [map_sum,map_smul] at hh
  have hcell:=congrArg (fun A:Matrix (Fin 6) (Fin 6) K=>A i j) hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hcell
  exact hcell
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedTransformed_eq_coeff
