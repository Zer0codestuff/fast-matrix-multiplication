import RankOneConicTangent
import SymbolicT1E5Terminal
import BinaryQuarticRelation
import HankelRankone

/-! Any common-output-line projected response in a matched symmetric
Hankel5 chart is impossible. The alternating tests force evaluated
first and second columns proportional, and the extra Hankel normal
forces the same smooth quadratic on the nonzero second columns.
The actual characteristic-free rational tangent theorem then closes. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem hankel_all_symmetric (C:MatThree F) (hC:C∈hankelBank F):C.transpose=C := by
  ext p q
  exact hC q p p q (by omega)

theorem hankel_alt_le_normal : alternatingThreeBank (K:=F)≤frobNormalBank (hankelBank F):=
  tangent_alt_le_normal _ hankel_all_symmetric

def hankelQuadNormal (F:Type*) [Field F]:MatThree F := !![0,0,1;0,-1,0;0,0,0]

theorem hankelQuadNormal_mem : hankelQuadNormal F∈frobNormalBank (hankelBank F) := by
  apply (mem_frobNormalBank_all _ _).mpr
  intro C hC
  have he:C 0 2=C 1 1:=hC 0 2 1 1 (by decide)
  rw [frobToDual_apply_all]
  simp [hankelQuadNormal,Fin.sum_univ_three,he]

theorem hankelQuadNormal_not_alt : hankelQuadNormal F∉alternatingThreeBank := by
  rintro ⟨x,hx⟩
  have hh:=congrFun (congrFun hx 1) 1
  simp [hankelQuadNormal,alternatingThreeLin] at hh

theorem alternating_bilinear_same_ray (a b:Fin 3→F) (hb:b≠0)
    (h:∀ N∈alternatingThreeBank (K:=F),frobToDual N (Matrix.vecMulVec a b)=0):
    a∈F∙b := by
  have h0:=h (alternatingThreeLin (![1,0,0]:Fin 3→F)) ⟨_,rfl⟩
  have h1:=h (alternatingThreeLin (![0,1,0]:Fin 3→F)) ⟨_,rfl⟩
  have h2:=h (alternatingThreeLin (![0,0,1]:Fin 3→F)) ⟨_,rfl⟩
  simp [frobToDual_apply_all,alternatingThreeLin,Matrix.vecMulVec_apply,Fin.sum_univ_three] at h0 h1 h2
  apply rowCross3_zero_proportional b a hb
  funext j
  fin_cases j
  · simp [rowCross3];linear_combination -h2
  · simp [rowCross3];linear_combination h1
  · simp [rowCross3];linear_combination -h0

theorem matched_common_image_tangent_impossible
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f:Fin 3→F) (D:SourceDerivations T eta)
    (hf:f≠0) (hfe:dotProduct f eta=0)
    (P Pinv:MatThree F) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (ha:∀ i,Pinv.mulVec ((T.U i).mulVec eta)≠0)
    (hAll:∀ i,∀ N∈frobNormalBank (hankelBank F),
      dotProduct f (T.physicalQ eta i (tangentNormalToPhysical Pinv N))=0) :
    False := by
  let a:I→Fin 3→F:=fun i=>Pinv.mulVec ((T.U i).mulVec eta)
  let b:I→Fin 3→F:=fun i=>(T.V i).transpose.mulVec f
  have hRel(i:I)(hi:b i≠0):∃ c:F,a i=c • b i := by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
      (alternating_bilinear_same_ray (a i) (b i) hi (fun N hN=>by
        have hh:=hAll i N (hankel_alt_le_normal hN)
        rw [physical_response_gauged_coeff] at hh
        exact hh))
    exact ⟨c,hc.symm⟩
  have hex(i:I):∃ c:F,b i≠0→a i=c • b i := by
    by_cases hi:b i≠0
    · obtain ⟨c,hc⟩:=hRel i hi
      exact ⟨c,fun _=>hc⟩
    · exact ⟨0,fun h=>False.elim (hi h)⟩
  choose lambda hLambda using hex
  have hQuad(i:I):frobToDual (hankelQuadNormal F) (Matrix.vecMulVec (b i) (b i))=0 := by
    by_cases hi:b i=0
    · simp [hi,Matrix.vecMulVec_zero]
    · have hLam:lambda i≠0:=by
        intro hz
        apply ha i
        change a i=0
        rw [hLambda i hi,hz,zero_smul]
      have hh:=hAll i (hankelQuadNormal F) hankelQuadNormal_mem
      rw [physical_response_gauged_coeff] at hh
      change frobToDual (hankelQuadNormal F) (Matrix.vecMulVec (a i) (b i))=0 at hh
      rw [hLambda i hi,Matrix.smul_vecMulVec,map_smul] at hh
      exact (smul_eq_zero.mp hh).resolve_left hLam
  exact rankOne_conic_response_tangent_impossible T h eta f D hf hfe P Pinv hP hP'
    lambda hLambda (hankelQuadNormal F) hankelQuadNormal_not_alt hQuad

set_option pp.fullNames true
#print axioms hankel_all_symmetric
#print axioms hankelQuadNormal_mem
#print axioms hankelQuadNormal_not_alt
#print axioms alternating_bilinear_same_ray
#print axioms matched_common_image_tangent_impossible
end M3Integration
