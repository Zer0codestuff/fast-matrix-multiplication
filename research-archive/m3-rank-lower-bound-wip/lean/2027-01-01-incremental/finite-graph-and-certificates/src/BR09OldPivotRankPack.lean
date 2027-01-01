import SymbolicPivotDet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/- SOURCE SymbolicPivotRank.lean -/
namespace M3Graph
open scoped Matrix
variable {K:Type*} [Field K]

/-- Deleting the pivot's output direction while graph-subtracting its
first coordinate. Its restricted image contains the Schur image, and its
restricted kernel contains the nonzero pivot column. -/
def pivotProject {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) K):
    (Fin (n+1)→K) →ₗ[K] (Fin n→K) where
  toFun x i:=x i.succ-(A i.succ 0/A 0 0)*x 0
  map_add' x y:=by funext i;simp;ring
  map_smul' c x:=by funext i;simp [smul_eq_mul];ring

theorem pivot_rank_lower {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) K) (hp:A 0 0≠0):
    1+(pivotSchur A).rank≤A.rank:=by
  let P:=(pivotProject A).domRestrict A.mulVecLin.range
  have hcol (j:Fin (n+1)):A.col j∈A.mulVecLin.range:=by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  let v:A.mulVecLin.range:=⟨A.col 0,hcol 0⟩
  have hv:v≠0:=by
    intro he
    have hh:=congrArg (fun z:A.mulVecLin.range=>z.val 0) he
    exact hp hh
  have hv0:v∈P.ker:=by
    apply LinearMap.mem_ker.mpr
    funext j
    change A j.succ 0-A j.succ 0/A 0 0*A 0 0=0
    field_simp [hp] <;>ring
  have hker:1≤Module.finrank K P.ker:=by
    have hspan:K∙v≤P.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr hv0
    have hh:=Submodule.finrank_mono hspan
    rw [finrank_span_singleton hv] at hh
    exact hh
  have hrange:(pivotSchur A).mulVecLin.range≤P.range:=by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    exact ⟨⟨A.col j.succ,hcol j.succ⟩,rfl⟩
  have hmass:=Submodule.finrank_mono hrange
  have hdim:=LinearMap.finrank_range_add_finrank_ker P
  rw [Matrix.finrank_range_mulVecLin] at hmass hdim
  omega
end M3Graph
#print axioms M3Graph.pivot_rank_lower
