import BZeroFlatGenMinorRows0Pack
import BZeroFlatGenMinorRows1Pack


/- SOURCE R09ZeroFlattenGeneralMinor.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_minor (p q r:K):
    (zeroSFlatten p q r).submatrix zeroFlatGeneralrows zeroFlatGeneralcols=zeroFlatGeneral6 p q r:=by
  ext i j
  fin_cases i
  · exact zeroFlatGeneral_minor_row0 p q r j
  · exact zeroFlatGeneral_minor_row1 p q r j
  · exact zeroFlatGeneral_minor_row2 p q r j
  · exact zeroFlatGeneral_minor_row3 p q r j
  · exact zeroFlatGeneral_minor_row4 p q r j
  · exact zeroFlatGeneral_minor_row5 p q r j
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_minor
