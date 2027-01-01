import RegularFixedI4Q6
import RegularRankTwoNormalGroups
import RegularNormalRulings
/-! Native projected rank budget at the fixed four-omitted q5 chart.
The left dyads lie in the two-dimensional old station row kernel.
The regular normal alternative is already a native contradiction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixed_I4_q5_projected_rank_le_four
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s kMask:Fin 3→K) (ha:a≠0) (hs:s≠0) (hI:Fintype.card I=21)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G))
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∉G,T.U i∈columnBank H)
    (wf wg:partialSecondConductor T eta G)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5) :
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤4:=by
  obtain ⟨r,hr,hrow⟩:=fixed_I4_quotient_row h eta a s ha hs G hG h3 hsub hcap H hH hbank
  obtain ⟨v,w,hv,hw,hva,hwa⟩:=exists_two_ann_rows a ha
  have hd:=partial_one_quotient_row_projection_budget h eta kMask G hB hm hinj hzero a r v w hr hv hw hva hwa hrow
  rw [hl] at hd
  have hg: G.card=17:=by
    have hh:=Finset.card_compl G
    rw [hG,hI] at hh
    omega
  rw [hg] at hd
  exact (projected_dyad_rank_le T eta G wf wg a).trans (by omega)

theorem retained_Wa_ann_station
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (a s:Fin 3→K) (G:Finset I)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) : ∀ i:G,(T.W i.val).mulVec a∈(dotLin s).ker:=by
  intro i
  have hγ:T.gamma (Matrix.vecMulVec a s) i.val=0:=by
    by_contra hn
    have hi:i.val∈activeSlice T (Matrix.vecMulVec a s):=by simp [activeSlice,hn]
    exact (Finset.mem_compl.mp (hsub hi)) i.property
  change dotProduct s ((T.W i.val).mulVec a)=0
  change Matrix.trace (Matrix.vecMulVec a s*T.W i.val)=0 at hγ
  rw [Matrix.trace_mul_comm] at hγ
  change tracePairLin (T.W i.val) (Matrix.vecMulVec a s)=0 at hγ
  rwa [tracePairLin_outer,←Matrix.dotProduct_mulVec] at hγ

theorem RegularResponseRows.q5_projected_rank_three_two_rulings
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (a s kMask k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hCross:FixedCrossRankGeneric T eta a k)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3) :
    ∃ l:Fin 3→K,l≠0∧∃ b0:Fin 2→K,b0≠0∧∀ i:G,(T.W i.val).mulVec a∈K∙l∨partialWordVector T eta G wf wg i∈K∙b0:=by
  let H:=(dotLin s).ker
  rcases dyad_plane_projectivity_or_rulings H (dotLin_kernel_finrank_two s hs) (fun i:G=>(T.W i.val).mulVec a)
    (partialWordVector T eta G wf wg) (retained_Wa_ann_station T a s G hsub) hL with hPair|hR
  · exact False.elim (c.projectivity_group_impossible heta G hB a kMask k ha hk wf wg hf hg hzero hV hgen hm hCross hL hPair)
  · exact hR

#print axioms fixed_I4_q5_projected_rank_le_four
#print axioms RegularResponseRows.q5_projected_rank_three_two_rulings
end M3Atoms
