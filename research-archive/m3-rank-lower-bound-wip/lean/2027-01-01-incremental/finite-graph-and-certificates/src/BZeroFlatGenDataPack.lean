import BZeroFlattenDefPack


/- SOURCE R09ZeroFlattenGeneralData.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
def zeroFlatGeneral6 (p q r:K):Matrix (Fin 6) (Fin 6) K:=
  !![p,0,0,-p,0,0;
  0,p,0,-1,r,-p+1-r;
  0,0,p,-p*q,0,0;
  0,0,0,-q,q*r,-p*q+q-q*r;
  -p,-p*r,0,1,-r,p-1+r;
  0,0,-p,p-1+q,-p*r+r-q*r,p*q-p-q+p*r-r+q*r+1]
def zeroFlatGeneral5 (p q r:K):Matrix (Fin 5) (Fin 5) K:=
  !![p,0,-1,r,-p+1-r;
  0,p,-p*q,0,0;
  0,0,-q,q*r,-p*q+q-q*r;
  -p*r,0,1-p,-r,p-1+r;
  0,-p,p-1+q,-p*r+r-q*r,p*q-p-q+p*r-r+q*r+1]
def zeroFlatGeneral4 (p q r:K):Matrix (Fin 4) (Fin 4) K:=
  !![p,-p*q,0,0;
  0,-q,q*r,-p*q+q-q*r;
  0,1-p-r,-r+r^2,p-1+2*r-p*r-r^2;
  -p,p-1+q,-p*r+r-q*r,p*q-p-q+p*r-r+q*r+1]
def zeroFlatGeneral3 (p q r:K):Matrix (Fin 3) (Fin 3) K:=
  !![-q,q*r,-p*q+q-q*r;
  1-p-r,-r+r^2,p-1+2*r-p*r-r^2;
  p-1+q-p*q,-p*r+r-q*r,p*q-p-q+p*r-r+q*r+1]
def zeroFlatGeneral2 (p q r:K):Matrix (Fin 2) (Fin 2) K:=
  !![-p*r,-p+p*r+p^2;
  -p*q*r,-p*q+p-p^2+p^2*q+p*q*r]
def zeroFlatGeneral1 (p q r:K):Matrix (Fin 1) (Fin 1) K:=
  !![p-p^2]
def zeroFlatGeneralrows:Fin 6→Fin 6:=![3, 5, 0, 2, 4, 1]
def zeroFlatGeneralcols:Fin 6→Fin 3×Fin 6:=![(0,4),(0,1),(2,4),(1,4),(1,2),(1,1)]
end M3Graph.R09Loc
