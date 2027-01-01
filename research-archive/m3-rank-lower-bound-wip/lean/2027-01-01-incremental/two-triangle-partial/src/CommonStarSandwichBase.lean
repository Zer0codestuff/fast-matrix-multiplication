import CommonStarFiveSupport

/-! Native beta sandwich with an arbitrary first-bank vector probe.
When the probe is one of the forward top masks, all ten residual
terms vanish for a test in the literal V active-span annihilator.
This yields exact small known-label equations without any
normalization on owned old solos. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def betaKnown (B:Mat3 K) (j:Fin 11):K:=(D.C.extend D.R).beta B (Sum.inl j)

theorem betaKnown_eq_raw (B:Mat3 K) (j:Fin 11):D.betaKnown B j=M3Foundation.TwoTriangle.beta B (D.C.V j):=
  (raw_beta_eq (D.C.extend D.R) B (Sum.inl j)).symm

theorem betaKnown0 (B:Mat3 K):D.betaKnown B 0=B 0 0+B 1 0:=by
  rw [D.betaKnown_eq_raw]
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,M3Foundation.TwoTriangle.Chart.V,
    M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,dyad,Matrix.vecMulVec_apply]
theorem betaKnown2 (B:Mat3 K):D.betaKnown B 2=B 1 0:=by rw [D.betaKnown_eq_raw];exact D.beta_B10_eq B
theorem betaKnown3 (B:Mat3 K):D.betaKnown B 3=B 0 1+D.C.x 1*B 2 1:=by
  rw [D.betaKnown_eq_raw]
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,M3Foundation.TwoTriangle.Chart.V,
    M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,dyad,Matrix.vecMulVec_apply] <;>ring
theorem betaKnown5 (B:Mat3 K):D.betaKnown B 5=B 2 0-D.C.x 0*B 1 0:=by
  rw [D.betaKnown_eq_raw]
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,M3Foundation.TwoTriangle.Chart.V,
    M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,dyad,Matrix.vecMulVec_apply] <;>ring
theorem betaKnown6 (B:Mat3 K):D.betaKnown B 6=B 2 1:=by
  rw [D.betaKnown_eq_raw]
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,M3Foundation.TwoTriangle.Chart.V,
    M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,dyad,Matrix.vecMulVec_apply]

def starProbeQa:Fin 2→Vec3 K:=![![1,0,0],![0,1,D.C.x 5]]
def starProbePa:Fin 2→Vec3 K:=![![0,1,0],![1,0,0]]

theorem starProbe_alpha_residual (i:Fin 10) (j:Fin 2):
    dotProduct (starProbePa (K:=K) j) ((D.R.U i).mulVec (D.starProbeQa j))=
      maskEval (TFwd (D.C.x 5)) (D.R.U i) j:=by
  fin_cases j <;>simp [starProbePa,starProbeQa,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.ev_add,
    M3Foundation.TwoTriangle.ev_smul] <;>ring

theorem star_ann_probe_residual_zero (B:Mat3 K) (hB:B∈D.StarAnn) (i:Fin 10) (j:Fin 2):
    dotProduct (starProbePa (K:=K) j) ((D.R.U i).mulVec (D.starProbeQa j))*D.R.beta B i=0:=by
  classical
  by_cases hi:i∈D.fwdActiveU
  · rw [D.Vactive_ann_beta_zero B hB i hi,mul_zero]
  · have hz:i∈D.fwdZeroU:=by simpa [fwdActiveU] using hi
    rw [D.starProbe_alpha_residual i j,congrFun ((Finset.mem_filter.mp hz).2 :maskEval (TFwd (D.C.x 5)) (D.R.U i)=0) j]
    simp

theorem star_sandwich_known (B:Mat3 K) (hB:B∈D.StarAnn) (j:Fin 2):
    (∑ i:Fin 11,(dotProduct (starProbePa (K:=K) j) ((D.C.U i).mulVec (D.starProbeQa j))*D.betaKnown B i) • D.C.W i)=
      dyad (B.mulVec (D.starProbeQa j)) (starProbePa (K:=K) j):=by
  have he:=D.exact.mul_eq (dyad (D.starProbeQa j) (starProbePa (K:=K) j)) B
  simp_rw [dyad,M3PlaneFilter.alpha_outer_eval] at he
  rw [Matrix.mul_vecMulVec,Fintype.sum_sum_type] at he
  change (∑ i:Fin 11,(dotProduct (starProbePa (K:=K) j) ((D.C.U i).mulVec (D.starProbeQa j))*D.betaKnown B i) • D.C.W i)+
    (∑ i:Fin 10,(dotProduct (starProbePa (K:=K) j) ((D.R.U i).mulVec (D.starProbeQa j))*D.R.beta B i) • D.R.W i)=_ at he
  simp_rw [D.star_ann_probe_residual_zero B hB _ j,zero_smul,Finset.sum_const_zero,add_zero] at he
  exact he

end ExactTriangleChart
#print axioms ExactTriangleChart.betaKnown0
#print axioms ExactTriangleChart.betaKnown3
#print axioms ExactTriangleChart.betaKnown5
#print axioms ExactTriangleChart.betaKnown6
#print axioms ExactTriangleChart.star_sandwich_known
end M3TwoTriangle
