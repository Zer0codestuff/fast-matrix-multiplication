import BZeroFlatGenMinorPack
import BZeroFlatGenStep6Pack
import BZeroFlatGenStep5Pack
import BZeroFlatGenStepsPack


/- SOURCE R09ZeroFlattenGeneral.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem zeroFlatGeneral_rank (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0) (hp1:p≠1):6≤(zeroSFlatten p q r).rank:=by
  apply rank_of_pivot_minor _ 6 zeroFlatGeneralrows zeroFlatGeneralcols
  rw [zeroFlatGeneral_minor]
  simp only [pivotAll,zeroFlatGeneral_step6 p q r hp hq hr,zeroFlatGeneral_step5 p q r hp hq hr,zeroFlatGeneral_step4 p q r hp hq hr,zeroFlatGeneral_step3 p q r hp hq hr,zeroFlatGeneral_step2 p q r hp hq hr]
  have hlast:p-p^2≠0:=by
    rw [show p-p^2=p*(1-p) by ring]
    exact mul_ne_zero hp (sub_ne_zero.mpr hp1.symm)
  simp [zeroFlatGeneral1,zeroFlatGeneral2,zeroFlatGeneral3,zeroFlatGeneral4,zeroFlatGeneral5,zeroFlatGeneral6,hp,hq,hr,hlast]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroFlatGeneral_rank
