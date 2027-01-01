import BZeroFlattenDefPack


/- SOURCE R09ZeroFlattenL.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
def zeroLFlatten (q r:K):Matrix (Fin 6) (Fin 2×Fin 6) K:=fun i ac=>
  zeroSFlatten 1 q r i (Fin.castAdd 1 ac.1,ac.2)
def zeroFlatL4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![-q,0,0,0;
  q,q*r,0,0;
  -1,0,1,0;
  1,r,-1,r]
def zeroFlatL3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![q*r,0,0;
  0,1,0;
  r,-1,r]
def zeroFlatL2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![1,0;
  -1,r]
def zeroFlatL1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![r]
def zeroFlatLrows:Fin 4→Fin 6:=![0, 1, 3, 4]
def zeroFlatLcols:Fin 4→Fin 2×Fin 6:=![(1,4),(1,1),(0,4),(0,2)]
theorem zeroFlatL_minor (q r:K):
    (zeroLFlatten q r).submatrix zeroFlatLrows zeroFlatLcols=zeroFlatL4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [zeroLFlatten,zeroSFlatten,zeroMatrix,e6,zeroFlatLrows,zeroFlatLcols,zeroFlatL4] <;>ring
theorem zeroFlatL_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatL4 q r)=zeroFlatL3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatL4,zeroFlatL3] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatL_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatL3 q r)=zeroFlatL2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatL3,zeroFlatL2] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatL_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatL2 q r)=zeroFlatL1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatL2,zeroFlatL1] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatL_rank (q r:K) (hq:q≠0) (hr:r≠0):4≤(zeroLFlatten q r).rank:=by
  apply rank_of_pivot_minor _ 4 zeroFlatLrows zeroFlatLcols
  rw [zeroFlatL_minor]
  simp only [pivotAll,zeroFlatL_step4 q r hq hr,zeroFlatL_step3 q r hq hr,zeroFlatL_step2 q r hq hr]
  simp [zeroFlatL1,zeroFlatL2,zeroFlatL3,zeroFlatL4,hq,hr]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatL_rank
