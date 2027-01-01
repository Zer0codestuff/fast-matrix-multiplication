import HankelSpan
import RationalChartMDS

/-! Rational chart reconstruction after MDS is known. Every gauge
entry is obtained by field-linear algebra; no algebraic closure,
root selection, or derivative extension. -/
open scoped Matrix BigOperators
namespace M3Integration.RationalConic
open Module
variable {K:Type*} [Field K] [Infinite K]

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


#print axioms normalizedBank_eq_gaugedHankel
end M3Integration.RationalConic
