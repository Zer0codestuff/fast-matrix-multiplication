import SupportRankBudget
import ResponseRelationCancellation
import InactiveBetaRestriction
/-! Sharpen the native surplus budget to the actual active count,
crediting the five active mask-square moments of a critical pair. -/
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem MatrixTape.BrentExact.secondActive_span_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) :
    let G:=activeLabels T eta
    Module.finrank K (T.secondSpanMap eta).range+
      Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) G))≤G.card := by
  classical
  let G:=activeLabels T eta
  apply support_rank_budget (T.secondSpanMap eta) G _ (h.mask_square_le_secondSpan_ker eta)
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  change (∑ i,(x i*z.val i)•T.W i)=0
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hI:secondInactive T eta i
  · rw [hI z,mul_zero,zero_smul]
  · have hiG:i∈G:=by change i∈activeLabels T eta;unfold activeLabels;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩
    have hh:=congrFun (show supportRestrict (K:=K) G x=0 from hx) ⟨i,hiG⟩
    change x i=0 at hh
    rw [hh,zero_mul,zero_smul]

theorem MatrixTape.BrentExact.responseSurplusMap_active_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) :
    let G:=activeLabels T eta
    Module.finrank K (h.responseSurplusMap eta z0 z1).range+
      3*Module.finrank K (h.secondResponseSpace eta)+
      Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) G))≤G.card := by
  classical
  let R:=h.secondResponseSpace eta
  let B:=(combinedColumns (P:=Fin 3) R).range
  have hB:B≤(T.secondSpanMap eta).range:=by
    rintro A ⟨x,rfl⟩
    change (∑ p:Fin 3,outerResponse (Pi.single p (1:K)) (x p).val)∈(T.secondSpanMap eta).range
    exact Submodule.sum_mem _ (fun p hp=>h.outerResponse_mem_secondSpan eta (Pi.single p 1) (x p))
  letI : Module.Free K R := Module.Free.of_divisionRing K R
  letI : ∀ i:Fin 3,Module.Free K R:=fun _=>Module.Free.of_divisionRing K R
  have hb:Module.finrank K B=3*Module.finrank K R:=by
    change Module.finrank K (combinedColumns (P:=Fin 3) R).range=_
    rw [LinearMap.finrank_range_of_inj (combinedColumns_injective R),Module.finrank_pi_fintype (R:=K) (ι:=Fin 3) (M:=fun _=>R)]
    simp
  have hcap:=coefficientPull_range_budget (T.secondSpanMap eta) B hB (responseAnnTest R z0 z1)
    (fun x A hA=>responseAnnTest_ann R z0 z1 x A hA)
  change Module.finrank K (h.responseSurplusMap eta z0 z1).range+Module.finrank K B≤_ at hcap
  have hd:=h.secondActive_span_budget eta
  let G:=activeLabels T eta
  change Module.finrank K (T.secondSpanMap eta).range+
    Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) G))≤G.card at hd
  change Module.finrank K (h.responseSurplusMap eta z0 z1).range+3*Module.finrank K R+
    Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) G))≤G.card
  omega

#print axioms MatrixTape.BrentExact.secondActive_span_budget
#print axioms MatrixTape.BrentExact.responseSurplusMap_active_budget
end M3Foundation
