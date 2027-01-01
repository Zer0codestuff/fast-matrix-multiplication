import BMixedFlattenDefPack


/- SOURCE R09MixedFlattenLp.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatLp4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![-1,0,0,0;
  -1,1,0,0;
  -1,0,-1,-q;
  1,0,0,q]
def mixedFlatLp3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![1,0,0;
  0,-1,-q;
  0,0,q]
def mixedFlatLp2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![-1,-q;
  0,q]
def mixedFlatLp1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![q]
def mixedFlatLprows:Fin 4→Fin 6:=![0, 3, 5, 1]
def mixedFlatLpcols:Fin 4→Fin 2×Fin 6:=![(1,4),(0,4),(0,2),(1,1)]
set_option maxHeartbeats 0 in
theorem mixedFlatLp_minor (q r:K):
    (mixedLpFlatten q r).submatrix mixedFlatLprows mixedFlatLpcols=mixedFlatLp4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [mixedSFlatten,mixedLpFlatten,mixedLpBasis,stackSlice,mixedSliceAt,mixedSliceA,mixedSliceB,mixedSliceC,mixedMatrixA,mixedMatrixB,mixedMatrixC,zeroMatrix,e6,mixedFlatLprows,mixedFlatLpcols,mixedFlatLp4] <;>ring
theorem mixedFlatLp_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatLp4 q r)=mixedFlatLp3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatLp4,mixedFlatLp3] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatLp_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatLp3 q r)=mixedFlatLp2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatLp3,mixedFlatLp2] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatLp_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatLp2 q r)=mixedFlatLp1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatLp2,mixedFlatLp1] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatLp_rank (q r:K) (hq:q≠0) (hr:r≠0):4≤(mixedLpFlatten q r).rank:=by
  apply rank_of_pivot_minor _ 4 mixedFlatLprows mixedFlatLpcols
  rw [mixedFlatLp_minor]
  simp only [pivotAll,mixedFlatLp_step4 q r hq hr,mixedFlatLp_step3 q r hq hr,mixedFlatLp_step2 q r hq hr]
  simp [mixedFlatLp4,mixedFlatLp3,mixedFlatLp2,mixedFlatLp1,hq,hr]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatLp_rank
