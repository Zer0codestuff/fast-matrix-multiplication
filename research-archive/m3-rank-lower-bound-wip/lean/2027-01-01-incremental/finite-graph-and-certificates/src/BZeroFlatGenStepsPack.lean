import BZeroFlatGenDataPack


/- SOURCE R09ZeroFlattenGeneralStep4.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_step4 (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatGeneral4 p q r)=zeroFlatGeneral3 p q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatGeneral4,zeroFlatGeneral3] <;>field_simp [hp,hq,hr] <;>ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_step4

/- SOURCE R09ZeroFlattenGeneralStep3.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_step3 (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatGeneral3 p q r)=zeroFlatGeneral2 p q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatGeneral3,zeroFlatGeneral2] <;>field_simp [hp,hq,hr] <;>ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_step3

/- SOURCE R09ZeroFlattenGeneralStep2.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_step2 (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0):
    pivotSchur (zeroFlatGeneral2 p q r)=zeroFlatGeneral1 p q r:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pivotSchur,zeroFlatGeneral2,zeroFlatGeneral1] <;>field_simp [hp,hq,hr] <;>ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_step2
