import RegularI4GeneralProjection
/-! Exact rank14 retained span and three moment kernel at any I4
q5 rank-four projected chart, without a common fixed quotient row. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem general_I4_q5_exact_span_and_moments
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hI:Fintype.card I=21)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G))
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB k w).val i=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=4) :
    Module.finrank K (partialSecondSpanMap T eta G).range=14∧
      (partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range:=by
  have hproj:=I4_individual_projection_budget h eta a s k ha hs G hG hB h3 hsub hcap wf wg
  rw [hL,hl] at hproj
  have hdim:=partialSecondSpan_budget h eta k G hB hm hinj hzero
  have hg:G.card=17:=by have hh:=Finset.card_compl G;rw [hG,hI] at hh;omega
  rw [hg] at hdim
  have hrank:Module.finrank K (partialSecondSpanMap T eta G).range=14:=by omega
  have hkdim:Module.finrank K (partialSecondSpanMap T eta G).ker=3:=by
    have hh:=(partialSecondSpanMap T eta G).finrank_range_add_finrank_ker
    rw [hrank,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hg] at hh
    omega
  have hsub:(retainedMomentMap T eta k G).range≤(partialSecondSpanMap T eta G).ker:=by
    rintro _ ⟨u,rfl⟩
    have hh:retainedMomentMap T eta k G u=(fun i:G=>T.maskLin eta u i.val*T.maskLin eta k i.val):=by
      funext i
      change T.maskLin eta k i.val*T.maskLin eta u i.val=_
      exact mul_comm _ _
    rw [hh]
    exact partial_mask_moment_kernel h eta k G hB hzero u
  have hmDim:Module.finrank K (retainedMomentMap T eta k G).range=3:=by
    rw [LinearMap.finrank_range_of_inj (retainedMomentMap_injective T eta k G hm hinj),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact ⟨hrank,(Submodule.eq_of_le_of_finrank_le hsub (by rw [hmDim,hkdim])).symm⟩

#print axioms general_I4_q5_exact_span_and_moments
end M3Atoms
