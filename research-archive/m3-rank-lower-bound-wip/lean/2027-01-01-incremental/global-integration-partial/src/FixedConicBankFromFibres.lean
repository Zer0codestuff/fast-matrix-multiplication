import NativeMatchedGauge
import FixedConicRowMatching

/-! Seven nonzero row fibres along the first conic force a matched
physical Hankel bank, independently of the literal inactive terms. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem fixed_conic_bank_from_fibres
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (S:Finset K) (hS:7≤S.card)
    (hFib:∀ z∈S,∃ r:Fin 3→K,r≠0∧Matrix.vecMulVec (A (affineQuad z)) r∈E) :
    ∃ B:(Fin 3→K)≃ₗ[K](Fin 3→K),E=(hankelBank K).map (dyadGauge A B).toLinearMap := by
  obtain ⟨B,hB⟩:=fixed_conic_row_matching E he F hF A S hS hFib
  have hAll:=conic_nonzero_row_fibres_of_seven E A S hS hFib
  have hMat(u:K):Matrix.vecMulVec (A (binaryQuadratic 1 u)) (B (binaryQuadratic 1 u))∈E := by
    obtain ⟨r,hr,hE'⟩:=hAll u
    obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp (hB u r hE')
    have hk0:k≠0:=by intro hz;apply hr;simpa [hz] using hk.symm
    have h:=E.smul_mem k⁻¹ hE'
    rw [←hk,Matrix.vecMulVec_smul,smul_smul,inv_mul_cancel₀ hk0,one_smul] at h
    simpa only [binaryQuadratic_affine_eq] using h
  exact ⟨B,fixed_conic_bank_eq E he A B hMat⟩

set_option pp.fullNames true
#print axioms fixed_conic_bank_from_fibres
end M3Integration
