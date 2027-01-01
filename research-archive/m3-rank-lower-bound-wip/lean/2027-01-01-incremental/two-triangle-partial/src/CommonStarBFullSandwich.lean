import CommonStarBTest

/-! For every inner-coordinate probe q, the B slice's e0-row
sandwich has no residual contribution: forward active labels
are annihilated, and pure-nine zero-top U factors have first
physical row zero. The two W columns give exact matrix/row
identities involving only the two arbitrary owned U solos. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def fFive:Vec3 K:=D.C.U5.row 0
def fSix:Vec3 K:=D.C.U6.row 0

theorem pureNine_first_row_zero (M:Mat3 K) (hM:M∈pureNineSpace):M.row 0=0:=by
  classical
  obtain ⟨r,c,he⟩:=pureNine_form M hM
  rw [he]
  funext j
  change dyad (![0,0,1]:Vec3 K) r 0 j+c*(M9:Mat3 K) 0 j=0
  fin_cases j <;>simp [M9,dyad,Matrix.vecMulVec_apply]

theorem star_B_sandwich (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (B:Mat3 K) (hB:B∈D.StarAnn) (q:Vec3 K):
    (∑ i:Fin 11,(dotProduct ((D.C.U i).row 0) q*D.betaKnown B i) • D.C.W i)=
      dyad (B.mulVec q) (![1,0,0]:Vec3 K):=by
  classical
  have he:=D.exact.mul_eq (dyad q (![1,0,0]:Vec3 K)) B
  simp_rw [dyad,M3PlaneFilter.alpha_outer_eval] at he
  rw [Matrix.mul_vecMulVec,Fintype.sum_sum_type] at he
  have hprobe (M:Mat3 K):dotProduct (![1,0,0]:Vec3 K) (M.mulVec q)=dotProduct (M.row 0) q:=by
    simp [dotProduct,Matrix.mulVec,Matrix.row,Fin.sum_univ_succ]
  simp_rw [hprobe] at he
  change (∑ i:Fin 11,(dotProduct ((D.C.U i).row 0) q*D.betaKnown B i) • D.C.W i)+
    (∑ i:Fin 10,(dotProduct ((D.R.U i).row 0) q*D.R.beta B i) • D.R.W i)=_ at he
  have hz (i:Fin 10):dotProduct ((D.R.U i).row 0) q*D.R.beta B i=0:=by
    by_cases hi:i∈D.fwdActiveU
    · rw [D.Vactive_ann_beta_zero B hB i hi,mul_zero]
    · have hJ:i∈D.starOut l:=by rw [heq];simpa [fwdActiveU] using hi
      have hM:D.R.U i∈pureNineSpace:=by
        rw [←D.pureNine_span l hc hd h3 (by rw [heq])]
        exact Submodule.subset_span ⟨⟨Sum.inr i,(oldKnownSet_inr_iff _ _ _).mpr hJ⟩,rfl⟩
      rw [pureNine_first_row_zero _ hM,zero_dotProduct,zero_mul]
  simp_rw [hz,zero_smul,Finset.sum_const_zero,add_zero] at he
  exact he

theorem star_B_col0 (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (B:Mat3 K) (hB:B∈D.StarAnn)
    (h7:D.betaKnown B 7=0) (h8:D.betaKnown B 8=0) (h10:D.betaKnown B 10=0):
    B=D.betaKnown B 0 • dyad (![1,0,0]:Vec3 K) ![1,1,0]+
      D.betaKnown B 4 • dyad (![0,1,0]:Vec3 K) ![0,1,0]+
      D.betaKnown B 5 • dyad (![0,0,1]:Vec3 K) D.fFive:=by
  classical
  ext i j
  change B i j=D.betaKnown B 0*dyad (![1,0,0]:Vec3 K) ![1,1,0] i j+D.betaKnown B 4*dyad (![0,1,0]:Vec3 K) ![0,1,0] i j+D.betaKnown B 5*dyad (![0,0,1]:Vec3 K) D.fFive i j
  have h:=congrFun (congrFun (D.star_B_sandwich l hc hd h3 heq B hB (basisE j)) i) (0:Fin 3)
  have hz:=D.Vactive_ann_B10_zero B hB
  have h2:D.betaKnown B 2=0:=(D.betaKnown2 B).trans hz
  fin_cases i <;>fin_cases j <;>
    simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Matrix.add_apply,Matrix.row,Matrix.mulVec,dotProduct,
      basisE,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Matrix.vecMulVec_apply,h2,h7,h8,h10,fFive] at h ⊢
  all_goals linear_combination -h

theorem star_B_col1 (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (B:Mat3 K) (hB:B∈D.StarAnn)
    (h7:D.betaKnown B 7=0) (h8:D.betaKnown B 8=0) (h10:D.betaKnown B 10=0):
    (D.betaKnown B 0-D.betaKnown B 3) • (![1,1,0]:Vec3 K)-
        (D.C.x 1*D.betaKnown B 6) • D.fSix=0∧
      D.betaKnown B 5 • D.fFive+D.betaKnown B 6 • D.fSix=0:=by
  classical
  have hz:=D.Vactive_ann_B10_zero B hB
  have h2:D.betaKnown B 2=0:=(D.betaKnown2 B).trans hz
  constructor
  · funext j
    have hh:=congrFun (congrFun (D.star_B_sandwich l hc hd h3 heq B hB (basisE j)) (0:Fin 3)) (1:Fin 3)
    fin_cases j <;>simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Matrix.add_apply,Matrix.row,Matrix.mulVec,
      dotProduct,basisE,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Matrix.vecMulVec_apply,h2,h7,h8,h10,fFive,fSix,Pi.sub_apply,Pi.smul_apply,-mul_eq_zero] at hh ⊢
    all_goals first | exact hh | linear_combination hh
  · funext j
    have hh:=congrFun (congrFun (D.star_B_sandwich l hc hd h3 heq B hB (basisE j)) (2:Fin 3)) (1:Fin 3)
    fin_cases j <;>simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Matrix.add_apply,Matrix.row,Matrix.mulVec,
      dotProduct,basisE,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Matrix.vecMulVec_apply,h2,h7,h8,h10,fFive,fSix,Pi.add_apply,Pi.smul_apply] at hh ⊢
    all_goals first | exact hh | linear_combination hh

end ExactTriangleChart
#print axioms ExactTriangleChart.star_B_sandwich
#print axioms ExactTriangleChart.star_B_col0
#print axioms ExactTriangleChart.star_B_col1
end M3TwoTriangle
