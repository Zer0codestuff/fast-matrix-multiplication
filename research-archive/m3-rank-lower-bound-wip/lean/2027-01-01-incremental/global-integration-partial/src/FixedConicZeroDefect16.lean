import NativeMatchedGauge
import FixedConicRowMatching
import NativeConicGroupSupport
import NativeRowCaps

/-! Native fixed-conic n=16, all literal projected rows have zero
quotient defect. Derive the matched row conic, exact physical gauge,
and the canonical singular-normal contradiction. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem fixed_allLow_conic_zeroDefect16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=16) (hE:supported T (activeConicSupport w) E)
    (hFibre:∀ i,w i≠0→∀ q:Fin 3,Matrix.vecMulVec (A (affineQuad (t (g i)))) (fun s=>T.V i q s)∈E) : False := by
  classical
  have hm:=exact_length21_minimal hT (by decide) (by decide) (by decide) hi.le
  let S:=Finset.univ.image t
  have hS:7≤S.card := by rw [Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin];exact hn
  have hFib(u:K)(hu:u∈S):∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad u)) r∈E := by
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨i,hi,hw⟩:=hact j
    have hv:T.V i≠0 := by
      intro hz
      exact hm.no_zero_product i (by intro p q q' s s' p';rw [hz];simp)
    have hrow:∃ q:Fin 3,(fun s=>T.V i q s)≠0 := by
      by_contra! h
      apply hv
      ext q s
      exact congrFun (h q) s
    obtain ⟨q,hq⟩:=hrow
    exact ⟨fun s=>T.V i q s,hq,by simpa [hi] using hFibre i hw q⟩
  obtain ⟨B,hB⟩:=fixed_conic_row_matching E he F hF A S hS hFib
  have hAll:=conic_nonzero_row_fibres_of_seven E A S hS hFib
  have hMat(u:K):Matrix.vecMulVec (A (binaryQuadratic 1 u)) (B (binaryQuadratic 1 u))∈E := by
    obtain ⟨r,hr,hE'⟩:=hAll u
    obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp (hB u r hE')
    have hk0:k≠0 := by intro hz;apply hr;simpa [hz] using hk.symm
    have h:=E.smul_mem k⁻¹ hE'
    rw [←hk,Matrix.vecMulVec_smul,smul_smul,inv_mul_cancel₀ hk0,one_smul] at h
    simpa only [binaryQuadratic_affine_eq] using h
  have hBank:=fixed_conic_bank_eq E he A B hMat
  have hex(i:I)(hi:w i≠0):∃ c:Fin 3→K,T.V i=Matrix.vecMulVec c (B (affineQuad (t (g i)))) := by
    have hh(q:Fin 3):(fun s=>T.V i q s) ∈ K ∙ (B (affineQuad (t (g i)))) := hB _ _ (hFibre i hi q)
    have ex(q:Fin 3):∃ c:K,c • B (affineQuad (t (g i)))=fun s=>T.V i q s:=Submodule.mem_span_singleton.mp (hh q)
    choose c hc using ex
    exact ⟨c,by ext q s;simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul] using (congrFun (hc q) s).symm⟩
  let c:I→Fin 3→K:=fun i=>if hi:w i≠0 then Classical.choose (hex i hi) else 0
  have hV(i:I)(hi:w i≠0):T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))) := by
    change T.V i=Matrix.vecMulVec (if hi':w i≠0 then Classical.choose (hex i hi') else 0) _
    rw [dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  apply gauge_fixed_zero_defect16_impossible T hT hi (activeConicSupport w) hs E hE A B hBank (t∘g) b c
  · intro i hiG
    simpa only [Function.comp_def,binaryQuadratic_affine_eq] using hU i (Finset.mem_filter.mp hiG).2
  · intro i hiG
    simpa only [Function.comp_def,binaryQuadratic_affine_eq] using hV i (Finset.mem_filter.mp hiG).2

set_option pp.fullNames true
#print axioms fixed_allLow_conic_zeroDefect16_impossible
end M3Integration
