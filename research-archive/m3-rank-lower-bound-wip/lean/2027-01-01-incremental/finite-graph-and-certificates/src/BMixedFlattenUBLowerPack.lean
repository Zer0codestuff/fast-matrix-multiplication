import BMixedFlattenUBPack


/- SOURCE R09MixedFlattenUBLower.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedFlatUBMinor4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![-1,r,0,0;
  0,1,0,0;
  0,-1,-1,0;
  q,-q+1-r,-q+1-r,q]
def mixedFlatUBMinor3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![1,0,0;
  -1,-1,0;
  -q+1-r+q*r,-q+1-r,q]
def mixedFlatUBMinor2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![-1,0;
  -q+1-r,q]
def mixedFlatUBMinor1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![q]
def mixedFlatUBMinorrows:Fin 4→Fin 6:=![0, 3, 4, 1]
def mixedFlatUBMinorcols:Fin 4→Fin 2×Fin 6:=![(1,5),(0,5),(0,2),(1,2)]
theorem mixedFlatUBMinor_eq (q r:K):
    (mixedUFlattenB q r).submatrix mixedFlatUBMinorrows mixedFlatUBMinorcols=mixedFlatUBMinor4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [mixedUFlattenB,stackSlice,mixedSliceB,mixedMatrixB,zeroMatrix,e6,mixedFlatUBMinorrows,mixedFlatUBMinorcols,mixedFlatUBMinor4] <;>ring
theorem mixedFlatUBMinor_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatUBMinor4 q r)=mixedFlatUBMinor3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatUBMinor4,mixedFlatUBMinor3] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatUBMinor_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatUBMinor3 q r)=mixedFlatUBMinor2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatUBMinor3,mixedFlatUBMinor2] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatUBMinor_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (mixedFlatUBMinor2 q r)=mixedFlatUBMinor1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,mixedFlatUBMinor2,mixedFlatUBMinor1] <;>field_simp [hq,hr] <;>ring
theorem mixedFlatUB_lower (q r:K) (hq:q≠0) (hr:r≠0):4≤(mixedUFlattenB q r).rank:=by
  apply rank_of_pivot_minor _ 4 mixedFlatUBMinorrows mixedFlatUBMinorcols
  rw [mixedFlatUBMinor_eq]
  simp only [pivotAll,mixedFlatUBMinor_step4 q r hq hr,mixedFlatUBMinor_step3 q r hq hr,mixedFlatUBMinor_step2 q r hq hr]
  simp [mixedFlatUBMinor4,mixedFlatUBMinor3,mixedFlatUBMinor2,mixedFlatUBMinor1,hq,hr]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedFlatUB_lower
