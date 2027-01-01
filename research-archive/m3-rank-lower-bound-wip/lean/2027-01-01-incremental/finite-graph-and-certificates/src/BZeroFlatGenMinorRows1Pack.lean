import BZeroFlatGenDataPack


/- SOURCE R09ZeroFlatGenMinorRow3.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row3 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 3 j =
      zeroFlatGeneral6 p q r 3 j:=by
  fin_cases j
  · change (-q*0:K)=(0:K)
    ring
  · change ((-p*q+q-q*r)*0+p*q*0-q*0+q*0:K)=(0:K)
    ring
  · change (-q*0:K)=(0:K)
    ring
  · change (-q*1:K)=(-q:K)
    ring
  · change (q*r*1:K)=(q*r:K)
    ring
  · change ((-p*q+q-q*r)*1+p*q*0-q*0+q*0:K)=(-p*q+q-q*r:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row3

/- SOURCE R09ZeroFlatGenMinorRow4.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row4 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 4 j =
      zeroFlatGeneral6 p q r 4 j:=by
  fin_cases j
  · change (-p*1+0-0:K)=(-p:K)
    ring
  · change (-p*r*1+(p-1+r)*0-p*0-r*0+0-0:K)=(-p*r:K)
    ring
  · change (-p*0+0-0:K)=(0:K)
    ring
  · change (-p*0+1-0:K)=(1:K)
    ring
  · change (r*(0-1):K)=(-r:K)
    ring
  · change (-p*r*0+(p-1+r)*1-p*0-r*0+0-0:K)=(p-1+r:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row4

/- SOURCE R09ZeroFlatGenMinorRow5.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row5 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 5 j =
      zeroFlatGeneral6 p q r 5 j:=by
  fin_cases j
  · change ((p-1+q)*0-p*0+0-0:K)=(0:K)
    ring
  · change ((p*q-p-q+p*r-r+q*r+1)*0+(-p*q+p-p*r)*0+(q-1+r)*(0-0):K)=(0:K)
    ring
  · change ((p-1+q)*0-p*1+0-0:K)=(-p:K)
    ring
  · change ((p-1+q)*1-p*0+0-0:K)=(p-1+q:K)
    ring
  · change ((-p*r+r-q*r)*1+p*r*0-r*0+r*0:K)=(-p*r+r-q*r:K)
    ring
  · change ((p*q-p-q+p*r-r+q*r+1)*1+(-p*q+p-p*r)*0+(q-1+r)*(0-0):K)=(p*q-p-q+p*r-r+q*r+1:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row5
