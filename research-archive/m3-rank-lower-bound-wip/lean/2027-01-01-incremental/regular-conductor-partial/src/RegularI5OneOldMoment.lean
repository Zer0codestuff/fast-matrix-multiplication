import RegularI5ExtraMomentBridge
/-! At projected bank rank six, the full retained span rank is twelve.
The exact kernel has dimension four, with the three old moments in
it. The two-dimensional ann(a) extra-moment map therefore has a
nonzero input mapping into the old moments. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem one_extra_moment_has_old_lift
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta u:Fin 3→K) (ha:a≠0) (G:Finset I) (hG:G.card=16)
    (hB:Function.Injective (partialBetaLin T G))
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB k w).val i=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hE:((extraMomentWordMap T eta theta u G).domRestrict ((dotLin a).ker)).range≤(partialSecondSpanMap T eta G).ker)
    (hR:Module.finrank K (partialSecondSpanMap T eta G).range=12):
    ∃ v t:Fin 3→K,v≠0∧dotProduct v a=0∧
      ∀ i∈G,T.maskLin eta u i*T.alpha (Matrix.vecMulVec theta v) i=
        T.maskLin eta k i*T.maskLin eta t i:=by
  let M:=retainedMomentMap T eta k G
  let E:=(extraMomentWordMap T eta theta u G).domRestrict ((dotLin a).ker)
  let N:=(partialSecondSpanMap T eta G).ker
  have hMN:M.range≤N:=by
    rintro _ ⟨v,rfl⟩
    have he:M v=(fun i:G=>T.maskLin eta v i.val*T.maskLin eta k i.val):=by
      funext i;change T.maskLin eta k i.val*T.maskLin eta v i.val=_;ac_rfl
    rw [he]
    exact partial_mask_moment_kernel h eta k G hB hzero v
  have hMd:Module.finrank K M.range=3:=by
    rw [LinearMap.finrank_range_of_inj (retainedMomentMap_injective T eta k G hm hinj),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hNd:Module.finrank K N=4:=by
    have hh:=(partialSecondSpanMap T eta G).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG,hR] at hh
    change 12+Module.finrank K N=16 at hh
    omega
  let F:=M.range.mkQ.comp E
  have hFN:F.range≤N.map M.range.mkQ:=by
    rintro _ ⟨v,rfl⟩
    exact ⟨E v,hE ⟨v,rfl⟩,rfl⟩
  have hDim:Module.finrank K (N.map M.range.mkQ)≤1:=by
    have hh:=finrank_map_inf_ker N M.range.mkQ
    rw [Submodule.ker_mkQ,inf_of_le_right hMN,hMd,hNd] at hh
    omega
  have hF:Module.finrank K F.range≤1:=(Submodule.finrank_mono hFN).trans hDim
  have hAnn:Module.finrank K (dotLin a).ker=2:=dotLin_kernel_finrank_two a ha
  have hK:F.ker≠⊥:=by
    intro he
    have hh:=F.finrank_range_add_finrank_ker
    rw [he,finrank_bot,hAnn] at hh
    omega
  obtain ⟨v,hv,hv0⟩:=(Submodule.ne_bot_iff _).mp hK
  have hvM:E v∈M.range:=by
    have hh:=LinearMap.mem_ker.mp hv
    change M.range.mkQ (E v)=0 at hh
    have he:=LinearMap.mem_ker.mpr hh
    rwa [Submodule.ker_mkQ] at he
  obtain ⟨t,ht⟩:=hvM
  refine ⟨v.val,t,fun he=>hv0 (Subtype.ext he),?_,?_⟩
  · rw [dotProduct_comm]
    exact v.property
  · intro i hi
    have hh:=congrFun ht ⟨i,hi⟩
    exact hh.symm

#print axioms one_extra_moment_has_old_lift
end M3Atoms
