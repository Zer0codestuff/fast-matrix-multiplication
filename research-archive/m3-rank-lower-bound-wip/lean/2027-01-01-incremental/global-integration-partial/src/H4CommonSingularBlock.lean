import H4SingularGaugePairing
import HankelFourInvertibleBlock
import HankelTwoGaugeTangent
import HinvProjectedBankKernel
import SymbolicNoQuadratic

/-! At least three active responder directions force a common
2×2 block. An invertible block forces the entire evaluated bank
onto the same conic; a singular block gives one common projected
output line and the actual rational tangent contradiction. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h4_common_singular_block_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (S:RationalZeroStationData T) (D:H4MatchedGauge T S)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (B:Matrix (Fin 2) (Fin 2) (SourceField K)) (hB:B.det=0)
    (hResp:∀i,∃a b:SourceField K,
      chainResponsePair (symbolicTape T) (symbolicSource K) probe S.r (rationalRowGauge S.A) D.c0 D.c1 D.c2 i=(a • B,b • B)):
    False := by
  let F:=SourceField K
  let G:=rationalRowGauge S.A
  let H:=chainRightGauge D.c0 D.c1 D.c2
  let T':=symbolicTape T
  let eta:=symbolicSource K
  have hmin:T.IsMinimal:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have ha(i:I):(T'.U i).mulVec eta≠0:=symbolic_eval_of_nonzero_literal (T.U i) (minimal_U_nonzero hmin i)
  obtain ⟨f,hf,hfe,hKill⟩:=matched_native_singular_probe T' eta probe hp he S.r G
    D.c0 D.c1 D.c2 B hB hResp
  have hAll:=physical_chain_annihilates_all_normals T' eta f S.r G D.c0 D.c1 D.c2 hKill
  have hG:G.det≠0:=rationalRowGauge_det_ne_zero S.A
  have hH:H.transpose.det≠0:=by rw [Matrix.det_transpose];exact D.hGauge
  exact matched_twoGauge_commonImage_tangent_impossible T' (symbolicTape_exact hm.1) eta f (symbolicSourceDerivations T) hf hfe
    G⁻¹ G (H.transpose)⁻¹ H.transpose (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG)) (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH)) ha hAll

set_option pp.fullNames true
#print axioms symbolic_h4_common_singular_block_impossible
end M3Integration
