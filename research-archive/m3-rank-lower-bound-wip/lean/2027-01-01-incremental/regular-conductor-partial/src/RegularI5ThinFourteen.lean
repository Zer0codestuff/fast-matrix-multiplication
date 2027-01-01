import RegularI5OmittedActivity
/-! Final literal thin-bank contradiction once a common-image word
has at most six inactive retained labels and contraction rank one.
There are at least ten active retained labels, all three station
labels, and one additional active omitted label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]


theorem inactive_word_literal_v_ray
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k r:Fin 3→K)
    (heta:eta≠0) (hr:r≠0) (hrEta:dotProduct r eta=0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hPoint:(PartialRep T eta G hB k w).val=Matrix.vecMulVec k r)
    (hgen:FixedResponderMomentGeneric T eta a k):
    ∃ v:Fin 3→K,∀ i:G,w.val i=0→(T.V i.val).mulVec k∈K∙v:=by
  classical
  have hZero(i:G)(hi:w.val i=0):dotProduct r ((T.V i.val).mulVec k)=0:=by
    have hh:=partialRep_beta T eta G hB k w i
    rw [hPoint,beta_outer_column_eval,hi,mul_zero] at hh
    exact hh
  by_cases hn:∃ i:G,w.val i=0∧(T.V i.val).mulVec k≠0
  · obtain ⟨j,hj,hj0⟩:=hn
    refine ⟨(T.V j.val).mulVec k,fun i hi=>?_⟩
    by_contra he
    have hEq:K∙(T.V j.val).mulVec k⊔K∙(T.V i.val).mulVec k=(dotLin r).ker:=
      pair_span_eq_ann ((T.V j.val).mulVec k) ((T.V i.val).mulVec k) r hj0 he hr
        (by rw [dotProduct_comm];exact hZero j hj) (by rw [dotProduct_comm];exact hZero i hi)
    exact hgen.1 j.val i.val (hEq.symm ▸ hrEta)
  · push Not at hn
    exact ⟨0,fun i hi=>by rw [hn i hi];exact Submodule.zero_mem _⟩

open Classical in
theorem thin_fourteen_of_active_word
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (eta q p:Fin 3→K) (hq:q≠0) (hp:p≠0)
    (G J:Finset I) (hG:G.card=16) (hG5:Gᶜ.card=5) (hJ:J.card=3) (hJG:J⊆Gᶜ)
    (hU:Module.finrank K (labelSpan (K:=K) T.U Gᶜ)=5)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hInactive:(G.filter (fun i=>∀ hi:i∈G,w.val ⟨i,hi⟩=0)).card≤6)
    (hRet:∀ i:G,w.val i≠0→Matrix.vecMul q (T.W i.val)∈K∙p)
    (hAnn:∀ u:Fin 3→K,Matrix.vecMul q (PartialRep T eta G hB u w).val=0)
    (hStation:∀ i∈J,∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i≠0)
    (hExtra:∃ e∉G,e∉J∧∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val e≠0):
    False:=by
  classical
  let Z:=G.filter (fun i=>∀ hi:i∈G,w.val ⟨i,hi⟩=0)
  let A:=G\Z
  obtain ⟨e,he,heJ,heAct⟩:=hExtra
  have hZG:Z⊆G:=Finset.filter_subset _ _
  have hAG:A⊆G:=Finset.sdiff_subset
  have hA:A.card=G.card-Z.card:=Finset.card_sdiff_of_subset hZG
  have hA10:10≤A.card:=by change Z.card≤6 at hInactive;omega
  have hDis:Disjoint A (insert e J):=by
    apply Finset.disjoint_left.mpr
    intro i hiA hiJ
    rcases Finset.mem_insert.mp hiJ with rfl|hiJ
    · exact he (hAG hiA)
    · exact (Finset.mem_compl.mp (hJG hiJ)) (hAG hiA)
  let H:=A∪insert e J
  have hH:H.card≥14:=by
    rw [show H=A∪insert e J from rfl,Finset.card_union_of_disjoint hDis,Finset.card_insert_of_notMem heJ,hJ]
    omega
  have hRow:∀ i∈H,Matrix.vecMul q (T.W i)∈K∙p:=by
    intro i hiH
    rcases Finset.mem_union.mp hiH with hiA|hiJ
    · have hI:i∈G:=hAG hiA
      apply hRet ⟨i,hI⟩
      intro hz
      exact (Finset.mem_sdiff.mp hiA).2 (Finset.mem_filter.mpr ⟨hI,fun h=>hz⟩)
    · rcases Finset.mem_insert.mp hiJ with rfl|hiJ
      · exact omitted_active_thin_row_propagation h eta q p G hG5 hU hB w hRet hAnn i he heAct
      · exact omitted_active_thin_row_propagation h eta q p G hG5 hU hB w hRet hAnn i
          (Finset.mem_compl.mp (hJG hiJ)) (hStation i hiJ)
  have hc:=exact_thin_row_capacity h hi q p hq hp H hRow
  omega

#print axioms inactive_word_literal_v_ray
#print axioms thin_fourteen_of_active_word
end M3Atoms
