import RegularI5OmittedActivity
/-! An exact five-label omitted W bank has a one-dimensional literal
relation kernel. Every genuine partial skew defect belongs to it.
A single omitted label that misses one nonzero defect misses every
defect, without any shared-gauge hypothesis. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem omitted_W_relation_restrict
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)(G:Finset I)
    (e:I→K)(hG:∀ i∈G,e i=0)(hRel:∑ i,e i•T.W i=0):
    (fun i:↥Gᶜ=>e i.val)∈(bankMap (K:=K) (fun i:↥Gᶜ=>T.W i.val)).ker:=by
  classical
  apply LinearMap.mem_ker.mpr
  change (∑ i:↥Gᶜ,e i.val•T.W i.val)=0
  rw [←Finset.sum_subtype Gᶜ (fun _=>Iff.rfl) (fun i:I=>e i•T.W i),
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>by rw [hG i (by simpa using hi),zero_smul])]
  exact hRel

theorem omitted_W_relation_one
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)(G:Finset I)
    (hG:Gᶜ.card=5)(hW:Module.finrank K (labelSpan (K:=K) T.W Gᶜ)=4)
    (e:I→K)(he:e≠0)(heG:∀ i∈G,e i=0)(heW:∑ i,e i•T.W i=0)
    (v:I→K)(hvG:∀ i∈G,v i=0)(hvW:∑ i,v i•T.W i=0):
    ∃ t:K,v=t•e:=by
  classical
  let L:=bankMap (K:=K) (fun i:↥Gᶜ=>T.W i.val)
  let r:↥Gᶜ→K:=fun i=>e i.val
  have hr:r≠0:=by
    intro hz
    apply he
    funext i
    by_cases hi:i∈G
    · exact heG i hi
    · exact congrFun hz ⟨i,Finset.mem_compl.mpr hi⟩
  have hrMem:r∈L.ker:=omitted_W_relation_restrict T G e heG heW
  have hdim:Module.finrank K L.ker=1:=by
    have hh:=L.finrank_range_add_finrank_ker
    rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
    change Module.finrank K (labelSpan (K:=K) T.W Gᶜ)+Module.finrank K L.ker=Gᶜ.card at hh
    omega
  have hEq:K∙r=L.ker:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hrMem) (by rw [finrank_span_singleton hr,hdim])
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hEq.symm ▸ omitted_W_relation_restrict T G v hvG hvW)
  exact ⟨t,by funext i;by_cases hi:i∈G
              · rw [hvG i hi,Pi.smul_apply,heG i hi,smul_zero]
              · exact (congrFun ht ⟨i,Finset.mem_compl.mpr hi⟩).symm⟩

theorem omitted_skew_nonzero_and_spans
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}(h:T.BrentExact)(eta u0:Fin 3→K)
    (G:Finset I)(hG:Gᶜ.card=5)(hW:Module.finrank K (labelSpan (K:=K) T.W Gᶜ)=4)
    (hB:Function.Injective (partialBetaLin T G))(w:partialSecondConductor T eta G)
    (z:T.secondZ eta)(hz:z.val≠0)(ht:Module.finrank K (T.secondZ eta)=1)
    (hn:∀ i,T.maskLin eta u0 i=1)(hNot:w∉K∙restrictedSecondWord T eta G z):
    ∃ u v:Fin 3→K,partialSkewWord T eta G hB w u v≠0∧
      ∀ w' u' v',∃ t:K,partialSkewWord T eta G hB w' u' v'=t•partialSkewWord T eta G hB w u v:=by
  have hNon:∃u v:Fin 3→K,partialSkewWord T eta G hB w u v≠0:=by
    by_contra! hZero
    exact hNot (partial_word_prop_original_of_zero_skew T eta u0 G hB w z hz ht hn
      (fun u v i=>congrFun (hZero u v) i))
  obtain ⟨u,v,huv⟩:=hNon
  refine ⟨u,v,huv,fun w' u' v'=>?_⟩
  exact omitted_W_relation_one T G hG hW _ huv
    (fun i hi=>partialSkewWord_zero_on_G T eta G hB w u v i hi)
    (partialSkewWord_literal_W_relation h eta G hB w u v) _
    (fun i hi=>partialSkewWord_zero_on_G T eta G hB w' u' v' i hi)
    (partialSkewWord_literal_W_relation h eta G hB w' u' v')

theorem partial_skew_zero_when_beta_all_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)(eta:Fin 3→K)(G:Finset I)
    (hB:Function.Injective (partialBetaLin T G))(w:partialSecondConductor T eta G)(i:I)
    (hZero:∀ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i=0):
    ∀ u v:Fin 3→K,partialSkewWord T eta G hB w u v i=0:=by
  intro u v
  change T.maskLin eta u i*T.beta (PartialRep T eta G hB v w).val i-
    T.maskLin eta v i*T.beta (PartialRep T eta G hB u w).val i=0
  rw [hZero,hZero,mul_zero,mul_zero,sub_zero]

theorem omitted_inactive_label_all_skew_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}(h:T.BrentExact)(eta u0:Fin 3→K)
    (G:Finset I)(hG:Gᶜ.card=5)(hW:Module.finrank K (labelSpan (K:=K) T.W Gᶜ)=4)
    (hB:Function.Injective (partialBetaLin T G))(w:partialSecondConductor T eta G)
    (z:T.secondZ eta)(hz:z.val≠0)(ht:Module.finrank K (T.secondZ eta)=1)
    (hn:∀ i,T.maskLin eta u0 i=1)(hNot:w∉K∙restrictedSecondWord T eta G z)
    (i:I)(hZero:∀ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i=0):
    ∀ w' u' v',partialSkewWord T eta G hB w' u' v' i=0:=by
  obtain ⟨u,v,huv,hAll⟩:=omitted_skew_nonzero_and_spans h eta u0 G hG hW hB w z hz ht hn hNot
  intro w' u' v'
  obtain ⟨t,he⟩:=hAll w' u' v'
  rw [he,Pi.smul_apply,partial_skew_zero_when_beta_all_zero T eta G hB w i hZero u v,smul_zero]

#print axioms omitted_W_relation_restrict
#print axioms omitted_W_relation_one
#print axioms omitted_skew_nonzero_and_spans
#print axioms partial_skew_zero_when_beta_all_zero
#print axioms omitted_inactive_label_all_skew_zero
end M3Atoms
