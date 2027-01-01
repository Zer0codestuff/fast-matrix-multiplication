import RegularI5StationOnly
import RegularI5RetainedWRank
import RegularI4AlphaInjective
/-! In the fixed two-independent-quotient-row chart, all five
omitted literal U factors are independent. Thus each one admits
a genuine physical alpha-dual selector on the omitted labels.
This avoids repeated projection of station and extra subtotals. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixed_I5_omitted_U_rank_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:Gᶜ.card=5) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e f:I) (he:e∉G) (hf:f∉G)
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)]):
    Module.finrank K (labelSpan (K:=K) T.U Gᶜ)=5:=by
  let X:=labelSpan (K:=K) T.U Gᶜ
  let P:=(pointBank (Q:=Fin 3) a).mkQ
  have hPoint:pointBank a≤X:=by
    rw [←rankOne_support3_bank h a s ha hs (by simp) h3]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,hsub i.property⟩,rfl⟩
  have hProj:2≤Module.finrank K (X.map P):=by
    let E:=Submodule.span K (Set.range ![P (T.U e),P (T.U f)])
    have hle:E≤X.map P:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact ⟨_,Submodule.subset_span ⟨⟨e,Finset.mem_compl.mpr he⟩,rfl⟩,rfl⟩
      · exact ⟨_,Submodule.subset_span ⟨⟨f,Finset.mem_compl.mpr hf⟩,rfl⟩,rfl⟩
    have hh:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hind,Fintype.card_fin] at hh
    exact hh
  have hd:=finrank_map_inf_ker X P
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hPoint,pointBank_finrank a ha,Fintype.card_fin] at hd
  have hX:Module.finrank K X≤5:=by
    have hh:=finrank_range_le_card (R:=K) (fun i:(Gᶜ:Finset I)=>T.U i.val)
    rwa [Fintype.card_coe,hG] at hh
  change Module.finrank K X=5
  omega

theorem fixed_I5_omitted_alpha_dual
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (hG:Gᶜ.card=5)
    (hU:Module.finrank K (labelSpan (K:=K) T.U Gᶜ)=5):
    ∀ i:(Gᶜ:Finset I),∃ A:Matrix (Fin 3) (Fin 3) K,∀ j:(Gᶜ:Finset I),T.alpha A j.val=if j=i then 1 else 0:=by
  classical
  let F:=retainedAlphaLin T Gᶜ
  have he:F.range=T.rotate.testCode.map (supportRestrict Gᶜ):=by
    change ((supportRestrict Gᶜ).comp T.alphaLin).range=_
    rw [LinearMap.range_comp]
    rfl
  have hR:Module.finrank K F.range=5:=by rw [he,literal_test_restriction_rank T.rotate Gᶜ];exact hU
  have hTop:F.range=⊤:=Submodule.eq_top_of_finrank_eq (by rw [hR,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG])
  have hs:Function.Surjective F:=LinearMap.range_eq_top.mp hTop
  intro i
  obtain ⟨A,hA⟩:=hs (Pi.single i (1:K))
  exact ⟨A,fun j=>by have hh:=congrFun hA j;change T.alpha A j.val=(Pi.single i (1:K) : (Gᶜ:Finset I)→K) j at hh;simpa [Pi.single_apply,eq_comm] using hh⟩

#print axioms fixed_I5_omitted_U_rank_five
#print axioms fixed_I5_omitted_alpha_dual
end M3Atoms
