import BZeroFlatGenDataPack


/- SOURCE R09ZeroFlattenGeneralStep6.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_step6 (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatGeneral6 p q r)=zeroFlatGeneral5 p q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatGeneral6,zeroFlatGeneral5] <;>field_simp [hp,hq,hr] <;>ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_step6
