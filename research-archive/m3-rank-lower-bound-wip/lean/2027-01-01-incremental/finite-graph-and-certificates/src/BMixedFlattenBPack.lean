import BMixedFlattenDefPack


/- SOURCE R09MixedFlattenB.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatB6 (q r:K):Matrix (Fin 6) (Fin 6) K:=
  !![1,0,1,-q,q,-q;
  -q*r+q+r-1,-q,q-1+r,0,q*r,0;
  0,0,-r,0,-q*r,0;
  0,0,-q,q,0,0;
  -1,0,-1,0,-q,q;
  0,q,-q*r,0,0,0]
def mixedFlatB5 (q r:K):Matrix (Fin 5) (Fin 5) K:=
  !![-q,q*r,-q^2*r+q^2+q*r-q,q^2*r-q^2+q,-q^2*r+q^2+q*r-q;
  0,-r,0,-q*r,0;
  0,-q,q,0,0;
  0,0,-q,0,0;
  q,-q*r,0,0,0]
def mixedFlatB4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![-r,0,-q*r,0;
  -q,q,0,0;
  0,-q,0,0;
  0,-q^2*r+q^2+q*r-q,q^2*r-q^2+q,-q^2*r+q^2+q*r-q]
def mixedFlatB3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![q,q^2,0;
  -q,0,0;
  -q^2*r+q^2+q*r-q,q^2*r-q^2+q,-q^2*r+q^2+q*r-q]
def mixedFlatB2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![q^2,0;
  q+q^3*r-q^3,-q^2*r+q^2+q*r-q]
def mixedFlatB1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![-q^2*r+q^2+q*r-q]
def mixedFlatBrows:Fin 6→Fin 6:=![4, 1, 2, 3, 5, 0]
def mixedFlatBcols:Fin 6→Fin 3×Fin 6:=![(0,2),(2,4),(1,4),(0,4),(1,1),(0,1)]
set_option maxHeartbeats 0 in
theorem mixedFlatB_minor (q r:K):
    (mixedSFlatten q r 1).submatrix mixedFlatBrows mixedFlatBcols=mixedFlatB6 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [mixedSFlatten,mixedLpFlatten,mixedLpBasis,stackSlice,mixedSliceAt,mixedSliceA,mixedSliceB,mixedSliceC,mixedMatrixA,mixedMatrixB,mixedMatrixC,zeroMatrix,e6,mixedFlatBrows,mixedFlatBcols,mixedFlatB6] <;>ring
theorem mixedFlatB_step6 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatB6 q r)=mixedFlatB5 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatB6,mixedFlatB5] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatB_step5 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatB5 q r)=mixedFlatB4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatB5,mixedFlatB4] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatB_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatB4 q r)=mixedFlatB3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatB4,mixedFlatB3] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatB_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatB3 q r)=mixedFlatB2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatB3,mixedFlatB2] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatB_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatB2 q r)=mixedFlatB1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatB2,mixedFlatB1] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatB_rank (q r:K) (hq:q≠0) (hr:r≠0) (hq1:q≠1) (hr1:r≠1):6≤(mixedSFlatten q r 1).rank:=by
  apply rank_of_pivot_minor _ 6 mixedFlatBrows mixedFlatBcols
  rw [mixedFlatB_minor]
  simp only [pivotAll,mixedFlatB_step6 q r hq hr,mixedFlatB_step5 q r hq hr,mixedFlatB_step4 q r hq hr,mixedFlatB_step3 q r hq hr,mixedFlatB_step2 q r hq hr]
  have hl:-(q^2*r)+q^2+q*r-q≠0:=by
    rw [show -(q^2*r)+q^2+q*r-q=q*(q-1)*(1-r) by ring]
    exact mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr hq1)) (sub_ne_zero.mpr hr1.symm)
  simp [mixedFlatB6,mixedFlatB5,mixedFlatB4,mixedFlatB3,mixedFlatB2,mixedFlatB1,hq,hr,hl]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatB_rank
