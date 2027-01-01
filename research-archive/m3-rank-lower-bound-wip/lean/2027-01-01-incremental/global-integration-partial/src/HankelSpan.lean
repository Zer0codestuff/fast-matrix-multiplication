import HankelRankone
import DyadGauge
import Mathlib.LinearAlgebra.Vandermonde

/-! Five affine quadratic dyads span the full Hankel bank, uniformly
in characteristic. The conic normalization is an actual linear gauge. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]

def powerVector5 (t:K) : Fin 5→K := fun j=>t^j.val

theorem powerVector5_independent (t:Fin 5→K) (ht:Function.Injective t) :
    LinearIndependent K (fun i=>powerVector5 (t i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum (j:Fin 5):∑ k:Fin 5,c k*t k^j.val=0 := by
    simpa [powerVector5,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc j
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht hsum) i

theorem hankelMap_power (t:K) :
    hankelMap K (powerVector5 t)=
      Matrix.vecMulVec (binaryQuadratic 1 t) (binaryQuadratic 1 t) := by
  ext i j
  change t^(i.val+j.val)=binaryQuadratic 1 t i*binaryQuadratic 1 t j
  fin_cases i <;> fin_cases j <;> simp [binaryQuadratic] <;> ring

theorem five_quadratic_dyads_independent (t:Fin 5→K) (ht:Function.Injective t) :
    LinearIndependent K (fun i=>Matrix.vecMulVec
      (binaryQuadratic 1 (t i)) (binaryQuadratic 1 (t i))) := by
  have h:LinearIndependent K ((hankelMap K) ∘ fun i=>powerVector5 (t i)) :=
    (powerVector5_independent t ht).map' (hankelMap K)
      (LinearMap.ker_eq_bot.mpr hankelMap_injective)
  convert h using 1
  funext i
  exact (hankelMap_power (t i)).symm

theorem five_quadratic_dyads_span (t:Fin 5→K) (ht:Function.Injective t) :
    Submodule.span K (Set.range fun i=>Matrix.vecMulVec
      (binaryQuadratic 1 (t i)) (binaryQuadratic 1 (t i)))=hankelBank K := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact quadratic_dyad_hankel 1 (t i)
  · rw [finrank_span_eq_card (five_quadratic_dyads_independent t ht),
      Fintype.card_fin,hankelBank_finrank]

theorem hankelBank_eq_of_five (W:Submodule K (MatThree K))
    (hW:Module.finrank K W=5) (t:Fin 5→K) (ht:Function.Injective t)
    (h:∀ i,Matrix.vecMulVec (binaryQuadratic 1 (t i)) (binaryQuadratic 1 (t i))∈W) :
    W=hankelBank K := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [←five_quadratic_dyads_span t ht]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i)
  · rw [hW,hankelBank_finrank]

variable [IsAlgClosed K]

theorem normalizedBank_eq_gaugedHankel (W:Submodule K (MatThree K))
    (hW:Module.finrank K W=5)
    (hdiag:∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W)
    (x y:Fin 3→K) (hP:∀ l m,offPencil x y l m∈W)
    (hcycle:∀ l m,cycleDifference (offPencil x y l m)=0)
    (L R:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hL:∀ l m:K,L (binaryQuadratic l m)=completionLeft (offPencil x y l m))
    (hR:∀ l m:K,R (binaryQuadratic l m)=completionRight (offPencil x y l m)) :
    W=(hankelBank K).map (dyadGauge L R).toLinearMap := by
  let W':=W.map (dyadGauge L R).symm.toLinearMap
  have hW':Module.finrank K W'=5 := by
    rw [show W'=W.map (dyadGauge L R).symm.toLinearMap from rfl,
      LinearEquiv.finrank_map_eq,hW]
  let J:=↥((badPencilParameters x y)ᶜ)
  letI : Infinite J:=
    Set.infinite_coe_iff.mpr (badPencilParameters_finite x y).infinite_compl
  let t:Fin 5→K:=fun i=>((Infinite.natEmbedding J) i.val).val
  have ht:Function.Injective t := by
    intro i j hh
    exact Fin.ext ((Infinite.natEmbedding J).injective (Subtype.ext hh))
  have hg (i:Fin 5):
      Matrix.vecMulVec (binaryQuadratic 1 (t i)) (binaryQuadratic 1 (t i))∈W' := by
    refine ⟨Matrix.vecMulVec (completionLeft (offPencil x y 1 (t i)))
      (completionRight (offPencil x y 1 (t i))),
      completion_in_normalizedBank W hdiag x y hP 1 (t i) (hcycle 1 (t i)),?_⟩
    rw [←hL,←hR]
    change (dyadGauge L R).symm (Matrix.vecMulVec _ _)=_
    rw [dyadGauge_symm_outer,L.symm_apply_apply,R.symm_apply_apply]
  have hw:=hankelBank_eq_of_five W' hW' t ht hg
  have hh:=congrArg (fun V:Submodule K (MatThree K)=>V.map (dyadGauge L R).toLinearMap) hw
  change (W.map (dyadGauge L R).symm.toLinearMap).map _=_ at hh
  rw [←Submodule.map_comp] at hh
  have he:(dyadGauge L R).toLinearMap.comp (dyadGauge L R).symm.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro M
    exact (dyadGauge L R).apply_symm_apply M
  rw [he,Submodule.map_id] at hh
  exact hh

#print axioms powerVector5_independent
#print axioms five_quadratic_dyads_independent
#print axioms five_quadratic_dyads_span
#print axioms normalizedBank_eq_gaugedHankel
end M3Integration
