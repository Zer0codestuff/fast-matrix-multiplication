import H5HomogeneousLinearBank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Every linear functional on the homogeneous linear polynomial
space is evaluation at a unique ground vector. This is simply the
three-variable basis identity, and provides an exact fixed-plane
separation proof without algebraic geometry. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def sourceLinearEval (x:Fin 3→K):SourceLinearPolys K→ₗ[K]K where
  toFun p:=MvPolynomial.eval x p.val
  map_add' p q:=map_add _ _ _
  map_smul' c p:=by
    change eval x (c • p.val)=c • eval x p.val
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,smul_eq_mul]

theorem sourceLinearEval_dual (f:SourceLinearPolys K→ₗ[K]K):
    ∀p:SourceLinearPolys K,MvPolynomial.eval (fun i=>f (sourceLinearVariable i)) p.val=f p := by
  let x:Fin 3→K:=fun i=>f (sourceLinearVariable i)
  let L:=sourceLinearEval x-f
  have hh:Submodule.span K (Set.range (sourceLinearVariable (K:=K)))≤L.ker:=by
    apply Submodule.span_le.mpr
    rintro p ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change eval x (MvPolynomial.X i)-x i=0
    rw [eval_X,sub_self]
  rw [sourceLinearVariable_span K] at hh
  intro p
  have he:=LinearMap.mem_ker.mp (hh (Submodule.mem_top: p∈(⊤:Submodule K (SourceLinearPolys K))))
  change eval x p.val-f p=0 at he
  exact sub_eq_zero.mp he

theorem sourceLinearEval_nonzero_point (f:SourceLinearPolys K→ₗ[K]K) (hf:f≠0):
    ∃i:Fin 3,f (sourceLinearVariable i)≠0 := by
  by_contra! h
  have hh:Submodule.span K (Set.range (sourceLinearVariable (K:=K)))≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro p ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (h i)
  rw [sourceLinearVariable_span K] at hh
  apply hf
  ext p
  exact LinearMap.mem_ker.mp (hh (Submodule.mem_top:p∈(⊤:Submodule K (SourceLinearPolys K))))

end M3Integration
#print axioms M3Integration.sourceLinearEval_dual
#print axioms M3Integration.sourceLinearEval_nonzero_point
