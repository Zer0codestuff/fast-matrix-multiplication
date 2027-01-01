import H4CommonBlockNative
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

theorem symbolic_h4_common_invertible_block_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (D:H4MatchedGauge T S)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (B:Matrix (Fin 2) (Fin 2) (SourceField K)) (hB:B.det≠0)
    (hResp:∀i,∃a b:SourceField K,
      chainResponsePair (symbolicTape T) (symbolicSource K) probe S.r (rationalRowGauge S.A) D.c0 D.c1 D.c2 i=(a • B,b • B)):
    False := by
  let F:=SourceField K
  let G:=rationalRowGauge S.A
  let H:=chainRightGauge D.c0 D.c1 D.c2
  have hmin:T.IsMinimal:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hQuad(i:I):let a:=G.mulVec ((symbolicTape T).U i |>.mulVec (symbolicSource K));a 0*a 2-a 1^2=0:=by
    obtain ⟨alpha,beta,h⟩:=hResp i
    exact matched_native_invertible_block_quadric (symbolicTape T) (symbolicSource K) probe S.r G
      D.c0 D.c1 D.c2 D.hGauge B hB i
      (symbolic_projectedBank_nonzero probe hp he (T.V i) ((fun he=>hmin.no_zero_product i (by intro p q q' s s' p';simp [he]))))
      alpha beta h
  let a:I→Fin 3→F:=fun i=>((symbolicTape T).U i).mulVec (symbolicSource K)
  let b:I→Fin 3→F:=fun i=>G.mulVec (a i)
  have hP:G*G⁻¹=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rationalRowGauge_det_ne_zero S.A))
  have hrel:∀i,G.mulVec (a i)=(1:F) • b i:=by intro i;simp [b]
  apply hankelQuadNormal_not_alt (F:=F)
  apply tangent_gauge_quadric_kernel a b G⁻¹ G hP (fun _=>1) hrel (symbolic_no_quadric hm hi hAtoms)
  intro i
  have hh:=hQuad i
  change b i 0*b i 2-(b i 1)^2=0 at hh
  simp [frobToDual_apply_all,hankelQuadNormal,Matrix.vecMulVec_apply,Fin.sum_univ_three]
  linear_combination hh

set_option pp.fullNames true
#print axioms symbolic_h4_common_invertible_block_impossible
end M3Integration
