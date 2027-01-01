import AffineConductorNativeWords
import AffineQuadMDS

/-! Lift actual all-low physical pointbanks to literal first factors
in the affine conductor chart, with equality of the active label sets. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem affine_allLow_literal_coefficients
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (d:I→Fin 3→K) (hne:∀ i,(T.U i).mulVec eta≠0)
    (hLow:∀ i,d i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec ((T.U i).mulVec eta) (d i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) :
    (∀ i,w i≠0↔d i≠0) ∧
      ∃ b:I→Fin 3→K,∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i) := by
  classical
  have hA(i:I):A (affineQuad (t (g i)))≠0:=affineQuad_nonzero A _
  have hB(i:I):B (binaryQuadratic 1 (t (g i)))≠0:=by
    rw [binaryQuadratic_affine_eq]
    exact affineQuad_nonzero B _
  have hactive(i:I):w i≠0↔d i≠0 := by
    constructor
    · intro hw hd0
      have hrec:=hdyad i
      rw [hd0,Matrix.vecMulVec_zero] at hrec
      have hnon:=rankone_dyad_ne_zero (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))
        (by simpa only [binaryQuadratic_affine_eq] using hA i) (hB i)
      exact (smul_ne_zero hw hnon) hrec.symm
    · intro hd0 hw
      have hrec:=hdyad i
      rw [hw,zero_smul] at hrec
      exact rankone_dyad_ne_zero _ _ (hne i) hd0 hrec
  refine ⟨hactive,?_⟩
  have hrow(i:I)(hi:w i≠0):∃ b:Fin 3→K,T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) b := by
    have hd0: d i≠0:=(hactive i).mp hi
    obtain ⟨p,hp,hU⟩:=hLow i hd0
    obtain ⟨c,hc,hcA⟩:=dyad_equal_implies_first_proportional ((T.U i).mulVec eta) (A (affineQuad (t (g i))))
      (d i) (B (binaryQuadratic 1 (t (g i)))) (hne i) hd0 (w i) (by
        -- Only rewrite the first binary quadratic; the second remains definitionally affine.
        simpa only [binaryQuadratic_affine_eq] using hdyad i)
    have hAin:A (affineQuad (t (g i)))∈K∙p := by
      have hmem:=mulVec_mem_pointBank (T.U i) p hU eta
      rw [hcA] at hmem
      have hh:c⁻¹ • (c • A (affineQuad (t (g i))))∈K∙p:=(K∙p).smul_mem _ hmem
      simpa [smul_smul,inv_mul_cancel₀ hc] using hh
    have heq:K∙A (affineQuad (t (g i)))=K∙p := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hAin
      · rw [finrank_span_singleton (hA i),finrank_span_singleton hp]
    have hU':T.U i∈pointBank (A (affineQuad (t (g i)))) := by
      change T.U i∈columnBank (K∙A (affineQuad (t (g i))))
      rwa [heq]
    have hx(q:Fin 3):∃ b:K,b • A (affineQuad (t (g i)))=fun p=>T.U i p q :=
      Submodule.mem_span_singleton.mp (hU' q)
    choose b hb using hx
    exact ⟨b,by ext p q;simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using (congrFun (hb q) p).symm⟩
  let b:I→Fin 3→K:=fun i=>if hi:w i≠0 then Classical.choose (hrow i hi) else 0
  refine ⟨b,?_⟩
  intro i hi
  change T.U i=Matrix.vecMulVec _ (if hi':w i≠0 then Classical.choose (hrow i hi') else 0)
  rw [dif_pos hi]
  exact Classical.choose_spec (hrow i hi)

set_option pp.fullNames true
#print axioms affine_allLow_literal_coefficients
end M3Integration
