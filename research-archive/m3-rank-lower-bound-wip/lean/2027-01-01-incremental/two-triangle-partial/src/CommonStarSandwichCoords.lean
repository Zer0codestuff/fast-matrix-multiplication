import CommonStarSandwichBase

/-! Five exact physical entries of the two star-annihilator
sandwiches. This keeps the old owned U5/U6 factors arbitrary and
retains both shears, avoiding the earlier omitted mixed-shear term. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def gFive:K:=D.C.U5 1 0
def gSix:K:=D.C.U6 1 0
def fFiveQ:K:=D.C.U5 0 1+D.C.x 5*D.C.U5 0 2

theorem star_sandwich_20 (B:Mat3 K) (hB:B∈D.StarAnn):D.gFive*B 2 0=0:=by
  classical
  have he:=congrFun (congrFun (D.star_sandwich_known B hB 0) (2:Fin 3)) (0:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,starProbePa,starProbeQa,Matrix.mulVec,dotProduct,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
    D.betaKnown2 B,D.betaKnown5 B,hz,gFive] at he
  simpa [gFive] using he

theorem star_sandwich_21 (B:Mat3 K) (hB:B∈D.StarAnn):D.gFive*B 2 0+D.gSix*B 2 1=B 2 0:=by
  classical
  have he:=congrFun (congrFun (D.star_sandwich_known B hB 0) (2:Fin 3)) (1:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,starProbePa,starProbeQa,Matrix.mulVec,dotProduct,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
    D.betaKnown2 B,D.betaKnown5 B,D.betaKnown6 B,hz,gFive,gSix] at he ⊢
  linear_combination he

theorem star_sandwich_01 (B:Mat3 K) (hB:B∈D.StarAnn):B 0 1+D.C.x 1*B 2 1-D.C.x 1*D.gSix*B 2 1=B 0 0:=by
  classical
  have he:=congrFun (congrFun (D.star_sandwich_known B hB 0) (0:Fin 3)) (1:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,starProbePa,starProbeQa,Matrix.mulVec,dotProduct,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
    D.betaKnown2 B,D.betaKnown3 B,D.betaKnown5 B,D.betaKnown6 B,hz,gSix] at he ⊢
  linear_combination he

theorem star_sandwich_q00 (B:Mat3 K) (hB:B∈D.StarAnn):B 0 1+D.C.x 5*B 0 2=B 0 0:=by
  classical
  have he:=congrFun (congrFun (D.star_sandwich_known B hB 1) (0:Fin 3)) (0:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,starProbePa,starProbeQa,Matrix.mulVec,dotProduct,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
    D.betaKnown0 B,D.betaKnown2 B,hz] at he ⊢
  linear_combination -he

theorem star_sandwich_q20 (B:Mat3 K) (hB:B∈D.StarAnn):B 2 1+D.C.x 5*B 2 2=B 2 0*D.fFiveQ:=by
  classical
  have he:=congrFun (congrFun (D.star_sandwich_known B hB 1) (2:Fin 3)) (0:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,starProbePa,starProbeQa,Matrix.mulVec,dotProduct,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
    D.betaKnown2 B,D.betaKnown5 B,hz,fFiveQ] at he ⊢
  linear_combination -he

end ExactTriangleChart
#print axioms ExactTriangleChart.star_sandwich_20
#print axioms ExactTriangleChart.star_sandwich_21
#print axioms ExactTriangleChart.star_sandwich_01
#print axioms ExactTriangleChart.star_sandwich_q00
#print axioms ExactTriangleChart.star_sandwich_q20
end M3TwoTriangle
