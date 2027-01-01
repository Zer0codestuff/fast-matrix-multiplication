import BMixedFlattenDefPack


/- SOURCE R09MixedFlattenA.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatA6 (q r:K):Matrix (Fin 6) (Fin 6) K:=
  !![1,0,-1,0,0,-r+1;
  0,1,-1,-r,0,1;
  0,0,-q,-q*r,0,q;
  -1,-r,1,r,0,-1;
  0,0,q,q*r,r,-q+1-r;
  0,0,-q,0,0,-q*r+q+r-1]
def mixedFlatA5 (q r:K):Matrix (Fin 5) (Fin 5) K:=
  !![1,-1,-r,0,1;
  0,-q,-q*r,0,q;
  -r,0,r,0,-r;
  0,q,q*r,r,-q+1-r;
  0,-q,0,0,-q*r+q+r-1]
def mixedFlatA4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![-q,-q*r,0,q;
  -r,r-r^2,0,0;
  q,q*r,r,-q+1-r;
  -q,0,0,-q*r+q+r-1]
def mixedFlatA3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![r,0,-r;
  0,r,1-r;
  q*r,0,-q*r+r-1]
def mixedFlatA2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![r,1-r;
  0,r-1]
def mixedFlatA1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![r-1]
def mixedFlatArows:Fin 6→Fin 6:=![3, 5, 2, 4, 1, 0]
def mixedFlatAcols:Fin 6→Fin 3×Fin 6:=![(0,4),(0,1),(1,4),(1,1),(2,2),(2,1)]
set_option maxHeartbeats 0 in
theorem mixedFlatA_minor (q r:K):
    (mixedSFlatten q r 0).submatrix mixedFlatArows mixedFlatAcols=mixedFlatA6 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [mixedSFlatten,mixedLpFlatten,mixedLpBasis,stackSlice,mixedSliceAt,mixedSliceA,mixedSliceB,mixedSliceC,mixedMatrixA,mixedMatrixB,mixedMatrixC,zeroMatrix,e6,mixedFlatArows,mixedFlatAcols,mixedFlatA6] <;>ring
theorem mixedFlatA_step6 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatA6 q r)=mixedFlatA5 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatA6,mixedFlatA5] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatA_step5 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatA5 q r)=mixedFlatA4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatA5,mixedFlatA4] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatA_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatA4 q r)=mixedFlatA3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatA4,mixedFlatA3] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatA_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatA3 q r)=mixedFlatA2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatA3,mixedFlatA2] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatA_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatA2 q r)=mixedFlatA1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatA2,mixedFlatA1] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatA_rank (q r:K) (hq:q≠0) (hr:r≠0) (hq1:q≠1) (hr1:r≠1):6≤(mixedSFlatten q r 0).rank:=by
  apply rank_of_pivot_minor _ 6 mixedFlatArows mixedFlatAcols
  rw [mixedFlatA_minor]
  simp only [pivotAll,mixedFlatA_step6 q r hq hr,mixedFlatA_step5 q r hq hr,mixedFlatA_step4 q r hq hr,mixedFlatA_step3 q r hq hr,mixedFlatA_step2 q r hq hr]
  simp [mixedFlatA6,mixedFlatA5,mixedFlatA4,mixedFlatA3,mixedFlatA2,mixedFlatA1,hq,hr,sub_ne_zero.mpr hr1]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatA_rank
