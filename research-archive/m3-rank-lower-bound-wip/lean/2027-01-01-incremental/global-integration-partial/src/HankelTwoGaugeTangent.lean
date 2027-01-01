import HankelCommonImageTangent
import QuadraticAlternating

/-! The symmetric Hankel chart may move in BOTH physical outer
banks. Apply the relative gauge to the first evaluated column,
not to the literal second matrices: the latter remain constants
for the rational derivation. This is the exact bridge needed by
the H4 common-image response branch. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem matched_twoGauge_commonImage_tangent_impossible
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f:Fin 3→F) (D:SourceDerivations T eta)
    (hf:f≠0) (hfe:dotProduct f eta=0)
    (A Ai B Bi:MatThree F) (hA:Ai*A=1) (hA':A*Ai=1)
    (hB:Bi*B=1) (hB':B*Bi=1)
    (ha:∀ i,(T.U i).mulVec eta≠0)
    (hAll:∀ i,∀ N∈frobNormalBank (hankelBank F),
      frobToDual N (Matrix.vecMulVec (Ai.mulVec ((T.U i).mulVec eta))
        (Bi.mulVec ((T.V i).transpose.mulVec f)))=0) :
    False := by
  let a:I→Fin 3→F:=fun i=>Ai.mulVec ((T.U i).mulVec eta)
  let b:I→Fin 3→F:=fun i=>Bi.mulVec ((T.V i).transpose.mulVec f)
  let v:I→Fin 3→F:=fun i=>(T.V i).transpose.mulVec f
  let P:=A*Bi
  let Pinv:=B*Ai
  have hP:Pinv*P=1:=by dsimp [Pinv,P];rw [Matrix.mul_assoc,←Matrix.mul_assoc Ai A Bi,hA,Matrix.one_mul,hB']
  have hP':P*Pinv=1:=by dsimp [Pinv,P];rw [Matrix.mul_assoc,←Matrix.mul_assoc Bi B Ai,hB,Matrix.one_mul,hA']
  have hb(i:I):b i≠0↔v i≠0:=by
    constructor
    · intro hb hv
      apply hb
      change Bi.mulVec (v i)=0
      rw [hv,Matrix.mulVec_zero]
    · intro hv hb
      apply hv
      have hh:=congrArg (fun x:Fin 3→F=>B.mulVec x) hb
      change B.mulVec (Bi.mulVec (v i))=B.mulVec 0 at hh
      rw [Matrix.mulVec_mulVec,hB',Matrix.one_mulVec,Matrix.mulVec_zero] at hh
      exact hh
  have ha0(i:I):a i≠0:=by
    intro hz
    have hh:=congrArg (fun x:Fin 3→F=>A.mulVec x) hz
    change A.mulVec (Ai.mulVec ((T.U i).mulVec eta))=A.mulVec 0 at hh
    rw [Matrix.mulVec_mulVec,hA',Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact ha i hh
  have hRel(i:I)(hi:b i≠0):∃ c:F,a i=c • b i := by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
      (alternating_bilinear_same_ray (a i) (b i) hi (fun N hN=>hAll i N (hankel_alt_le_normal hN)))
    exact ⟨c,hc.symm⟩
  have hex(i:I):∃ c:F,b i≠0→a i=c • b i := by
    by_cases hi:b i≠0
    · obtain ⟨c,hc⟩:=hRel i hi;exact ⟨c,fun _=>hc⟩
    · exact ⟨0,fun h=>False.elim (hi h)⟩
  choose lambda hLambda using hex
  have hLam(i:I)(hi:b i≠0):lambda i≠0:=by intro hz;exact ha0 i (by rw [hLambda i hi,hz,zero_smul])
  have hRel'(i:I)(hi:v i≠0):Pinv.mulVec ((T.U i).mulVec eta)=lambda i • v i:=by
    change (B*Ai).mulVec ((T.U i).mulVec eta)=_
    rw [←Matrix.mulVec_mulVec,show Ai.mulVec ((T.U i).mulVec eta)=a i from rfl,hLambda i ((hb i).mpr hi),
      Matrix.mulVec_smul,show b i=Bi.mulVec (v i) from rfl,Matrix.mulVec_mulVec,hB',Matrix.one_mulVec]
  let Q:=hankelQuadNormal F
  let N:=Bi.transpose*Q*Bi
  have hQuadB(i:I):frobToDual Q (Matrix.vecMulVec (b i) (b i))=0:=by
    by_cases hi:b i=0
    · simp [hi,Matrix.vecMulVec_zero]
    · have hh:=hAll i Q hankelQuadNormal_mem
      change frobToDual Q (Matrix.vecMulVec (a i) (b i))=0 at hh
      rw [hLambda i hi,Matrix.smul_vecMulVec,map_smul] at hh
      exact (smul_eq_zero.mp hh).resolve_left (hLam i hi)
  have hQuad(i:I):frobToDual N (Matrix.vecMulVec (v i) (v i))=0:=by
    change frobToDual (Bi.transpose*Q*Bi) (Matrix.vecMulVec (v i) (v i))=0
    rw [frob_square_gauge]
    exact hQuadB i
  have hN:N∉alternatingThreeBank := by
    intro hN
    apply hankelQuadNormal_not_alt (F:=F)
    apply all_squares_zero_implies_alternating
    intro x
    have hh:=alternatingThree_square_zero N hN (B.mulVec x)
    change frobToDual (Bi.transpose*Q*Bi) (Matrix.vecMulVec (B.mulVec x) (B.mulVec x))=0 at hh
    rw [frob_square_gauge,Matrix.mulVec_mulVec,hB,Matrix.one_mulVec] at hh
    exact hh
  exact rankOne_conic_response_tangent_impossible T h eta f D hf hfe P Pinv hP hP'
    lambda hRel' N hN hQuad

set_option pp.fullNames true
#print axioms matched_twoGauge_commonImage_tangent_impossible
end M3Integration
