import BZeroFlatGenDataPack


/- SOURCE R09ZeroFlatGenMinorRow0.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row0 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 0 j =
      zeroFlatGeneral6 p q r 0 j:=by
  fin_cases j
  · change (p*1-p*0+(0-0):K)=(p:K)
    ring
  · change (0:K)=(0:K)
    ring
  · change (p*0-p*0+(0-0):K)=(0:K)
    ring
  · change (p*0-p*1+(0-0):K)=(-p:K)
    ring
  · change (0:K)=(0:K)
    ring
  · change (0:K)=(0:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row0

/- SOURCE R09ZeroFlatGenMinorRow1.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row1 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 1 j =
      zeroFlatGeneral6 p q r 1 j:=by
  fin_cases j
  · change (-0:K)=(0:K)
    ring
  · change (p*1+(-p+1-r)*0+p*0+(0-0)+0:K)=(p:K)
    ring
  · change (-0:K)=(0:K)
    ring
  · change (-1:K)=(-1:K)
    ring
  · change (-0+r*1:K)=(r:K)
    ring
  · change (p*0+(-p+1-r)*1+p*0+(0-0)+0:K)=(-p+1-r:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row1

/- SOURCE R09ZeroFlatGenMinorRow2.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor_row2 (p q r:K) (j:Fin 6):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols 2 j =
      zeroFlatGeneral6 p q r 2 j:=by
  fin_cases j
  · change (-p*q*0+p*0-(q*0-0):K)=(0:K)
    ring
  · change (0:K)=(0:K)
    ring
  · change (-p*q*0+p*1-(q*0-0):K)=(p:K)
    ring
  · change (-p*q*1+p*0-(q*0-0):K)=(-p*q:K)
    ring
  · change (0:K)=(0:K)
    ring
  · change (0:K)=(0:K)
    ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor_row2
