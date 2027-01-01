import BZeroModelPack
import BR09ZeroSliceChecks0Pack
import BR09ZeroSliceChecks1Pack


/- SOURCE R09ZeroSliceCert.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroCell_all (a b c:Fin 6):zeroCellCheck a b c=true:=by
  fin_cases a
  · exact zeroCell0 b c
  · exact zeroCell1 b c
  · exact zeroCell2 b c
  · exact zeroCell3 b c
  · exact zeroCell4 b c
  · exact zeroCell5 b c

def basisAction (p:K) (a:Fin 6) (g:Fin 6→K):K:=
  if ha:a.val<3 then (p-1)*g a-g ⟨a.val+3,by omega⟩ else g ⟨a.val-3,by omega⟩
theorem basisActionP_eval (x:Fin 6→K) (p:P) (a:Fin 6) (g:Fin 6→P):
    evalP x (basisActionP p a g)=basisAction (evalP x p) a (fun i=>evalP x (g i)):=by
  unfold basisActionP basisAction
  split <;>simp

def zeroSpecialPoint (x:Fin 6→K):Fin 6→K:=![x 0,x 1,x 2,0,0,0]
theorem eval_zeroSpecialize (x:Fin 6→K) (i:Fin 6):evalP x (zeroSpecialize i)=zeroSpecialPoint x i:=by
  fin_cases i <;>simp [zeroSpecialize,zeroSpecialPoint]

def zeroTransformed (x:Fin 6→K) (a b c:Fin 6):K:=
  basisAction (x 0) a fun i=>basisAction (x 1) b fun j=>basisAction (x 2) c fun k=>
    evalTensor (zeroSpecialPoint x) canonicalBase i j k

theorem zeroTransformed_eq_coeff (x:Fin 6→K) (a b c:Fin 6):
    zeroTransformed x a b c=zeroMatrix (x 0) (x 1) (x 2) (e6 a 0) (e6 a 1) (e6 a 2) (e6 a 3) (e6 a 4) (e6 a 5) b c:=by
  have h:=eqCheck_correct nilBase x (zeroCell_all a b c)
  change evalP x (zeroTransformedP a b c)=evalP x (zeroCoeffPoly a b c) at h
  rw [zeroCoeffPoly_eval] at h
  unfold zeroTransformedP at h
  simp only [basisActionP_eval,evalP_var,substitute_eval,eval_zeroSpecialize] at h
  simpa [zeroTransformed,evalTensor] using h

theorem zeroMatrix_linear (p q r:K) (u:Fin 6→K) (i j:Fin 6):
    (∑a:Fin 6,u a*zeroMatrix p q r (e6 a 0) (e6 a 1) (e6 a 2) (e6 a 3) (e6 a 4) (e6 a 5) i j)=
      zeroMatrix p q r (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) i j:=by
  have he:(∑a:Fin 6,u a • e6 a)=u:=by
    funext j
    change (∑a:Fin 6,u a*e6 a j)=u j
    rw [Finset.sum_eq_single j]
    · simp [e6]
    · intro a _ ha; simp [e6,ha]
    · simp
  have hh:=congrArg (zeroSliceLM p q r) he
  simp only [map_sum,map_smul] at hh
  have hcell:=congrArg (fun A:Matrix (Fin 6) (Fin 6) K=>A i j) hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hcell
  exact hcell
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroTransformed_eq_coeff
#print axioms M3Graph.R09Loc.zeroMatrix_linear
