import HankelFourInvertibleBlock
import HankelFourMatchedBank

/-! Exact finite matrix elimination isolated from the rational
source-field dependent physical tape. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem matched_gauge_projection_zero
    (P:Matrix (Fin 2) (Fin 3) F) (c0 c1 c2:Fin 3→F)
    (hG:(chainRightGauge c0 c1 c2).det≠0)
    (h0:P.mulVec c0=0) (h1:P.mulVec c1=0) (h2:P.mulVec c2=0):P=0 := by
  let H:=chainRightGauge c0 c1 c2
  have hcol:=chainRightGauge_col c0 c1 c2
  have hzcol(j:Fin 3):(P*H).col j=0:=by
    rw [Matrix.col_mul_eq_mulVec_col]
    change P.mulVec ((chainRightGauge c0 c1 c2).col j)=0
    fin_cases j
    · change P.mulVec ((chainRightGauge c0 c1 c2).col 0)=0
      rw [hcol.1,h2]
    · change P.mulVec ((chainRightGauge c0 c1 c2).col 1)=0
      rw [hcol.2.1,Matrix.mulVec_neg,h1,neg_zero]
    · change P.mulVec ((chainRightGauge c0 c1 c2).col 2)=0
      rw [hcol.2.2,h0]
  have hPH:P*H=0:=by
    ext p j
    exact congrFun (hzcol j) p
  have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 3) F=>M*H⁻¹) hPH
  rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.mul_one,Matrix.zero_mul] at hh

theorem invertible_matched_block_quadric
    (a:Fin 3→F) (P:Matrix (Fin 2) (Fin 3) F) (hP:P≠0)
    (c0 c1 c2:Fin 3→F) (hG:(chainRightGauge c0 c1 c2).det≠0)
    (B:Matrix (Fin 2) (Fin 2) F) (hB:B.det≠0) (alpha beta:F)
    (h0:a 0 • P.mulVec c0+a 1 • P.mulVec c1=alpha • B.col 0)
    (h1:a 0 • P.mulVec c1+a 1 • P.mulVec c2=alpha • B.col 1)
    (h2:a 1 • P.mulVec c0+a 2 • P.mulVec c1=beta • B.col 0)
    (h3:a 1 • P.mulVec c1+a 2 • P.mulVec c2=beta • B.col 1):
    a 0*a 2-(a 1)^2=0 := by
  by_contra hn
  obtain ⟨h0,h1,h2⟩:=offConic_common_block_zero B hB _ _ _ alpha beta hn _ _ _ h0 h1 h2 h3
  exact hP (matched_gauge_projection_zero P c0 c1 c2 hG h0 h1 h2)

set_option pp.fullNames true
#print axioms matched_gauge_projection_zero
#print axioms invertible_matched_block_quadric
end M3Integration
