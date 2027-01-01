import BZeroFlattenDefPack


/- SOURCE R09ZeroFlattenSpecial.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
def zeroFlatSpecial6 (q r:K):Matrix (Fin 6) (Fin 6) K:=
  !![1,0,0,0,-1,0;
  0,1,0,0,-1,-r;
  0,0,1,0,-q,0;
  0,0,-1,r,q,q*r;
  0,0,0,0,-q,-q*r;
  -1,-r,0,0,1,r]
def zeroFlatSpecial5 (q r:K):Matrix (Fin 5) (Fin 5) K:=
  !![1,0,0,-1,-r;
  0,1,0,-q,0;
  0,-1,r,q,q*r;
  0,0,0,-q,-q*r;
  -r,0,0,0,r]
def zeroFlatSpecial4 (q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![1,0,-q,0;
  -1,r,q,q*r;
  0,0,-q,-q*r;
  0,0,-r,r-r^2]
def zeroFlatSpecial3 (q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![r,0,q*r;
  0,-q,-q*r;
  0,-r,r-r^2]
def zeroFlatSpecial2 (q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![-q,-q*r;
  -r,r-r^2]
def zeroFlatSpecial1 (q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![r]
def zeroFlatSpecialrows:Fin 6→Fin 6:=![3, 5, 0, 1, 2, 4]
def zeroFlatSpecialcols:Fin 6→Fin 3×Fin 6:=![(0,4),(0,1),(2,4),(2,2),(1,4),(1,1)]
theorem zeroFlatSpecial_minor (q r:K):
    (zeroSFlatten 1 q r).submatrix zeroFlatSpecialrows zeroFlatSpecialcols=zeroFlatSpecial6 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [zeroSFlatten,zeroMatrix,e6,zeroFlatSpecialrows,zeroFlatSpecialcols,zeroFlatSpecial6] <;>ring
theorem zeroFlatSpecial_step6 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatSpecial6 q r)=zeroFlatSpecial5 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatSpecial6,zeroFlatSpecial5] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatSpecial_step5 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatSpecial5 q r)=zeroFlatSpecial4 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatSpecial5,zeroFlatSpecial4] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatSpecial_step4 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatSpecial4 q r)=zeroFlatSpecial3 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatSpecial4,zeroFlatSpecial3] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatSpecial_step3 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatSpecial3 q r)=zeroFlatSpecial2 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatSpecial3,zeroFlatSpecial2] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatSpecial_step2 (q r:K) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatSpecial2 q r)=zeroFlatSpecial1 q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatSpecial2,zeroFlatSpecial1] <;>field_simp [hq,hr] <;>ring
theorem zeroFlatSpecial_rank (q r:K) (hq:q≠0) (hr:r≠0):6≤(zeroSFlatten 1 q r).rank:=by
  apply rank_of_pivot_minor _ 6 zeroFlatSpecialrows zeroFlatSpecialcols
  rw [zeroFlatSpecial_minor]
  simp only [pivotAll,zeroFlatSpecial_step6 q r hq hr,zeroFlatSpecial_step5 q r hq hr,zeroFlatSpecial_step4 q r hq hr,zeroFlatSpecial_step3 q r hq hr,zeroFlatSpecial_step2 q r hq hr]
  simp [zeroFlatSpecial1,zeroFlatSpecial2,zeroFlatSpecial3,zeroFlatSpecial4,zeroFlatSpecial5,zeroFlatSpecial6,hq,hr]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatSpecial_rank
