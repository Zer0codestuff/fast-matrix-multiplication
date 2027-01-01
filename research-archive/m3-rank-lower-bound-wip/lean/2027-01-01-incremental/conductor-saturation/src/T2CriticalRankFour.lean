import CriticalProjectedCount
import ActiveResponseBudget
import RelationChainBridge
import T2CriticalInactive
/-! Critical product q=4 cannot have response dimension four. The
all-slot rank budget yields a two-dimensional annihilator; two
native relations force its physical rows into a common line, after
which exact projected-dyad counting excludes both inactive kernels. -/
namespace M3Foundation
open Module M3Conductor M3Atoms M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem active_inactive_counts (S:CriticalSecondData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2) :
    let G:=inactiveLabels T eta
    let H:=etaLiteralRowKernel (activeV T G) eta
    14≤S.active.card ∧ Module.finrank K H≤1 ∧ (H≠⊥→S.active.card=18) := by
  classical
  let G:=inactiveLabels T eta
  let H:=etaLiteralRowKernel (activeV T G) eta
  obtain ⟨hG,hH,hcap⟩:=h.critical_inactive_eta_bank hI eta heta h1 hnz hgen hV ht G
    (fun i hi=>(Finset.mem_filter.mp hi).2) (hline G) (hzeroEval G) (hplane G)
  have he:G.card+S.active.card=21:=by
    rw [←hI];simpa [G,active,activeLabels,inactiveLabels] using (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (secondInactive T eta))
  refine ⟨by omega,hH,fun hn=>?_⟩
  have hh:=hcap hn
  have hG3:3≤G.card:=by
    by_contra! hbad
    have hr:=finrank_range_le_card (R:=K) (fun i:{i//i∈G}=>T.V i.val)
    rw [Fintype.card_coe] at hr
    change Module.finrank K (activeV T G)≤G.card at hr
    exact hn (h.small_literal_V_eta_kernel_zero eta heta hgen hV G (by omega))
  omega

theorem common_quotient_rows_zero
    (L:Submodule K (RowPair3 K)) (H:Submodule K (Fin 3→K))
    (h1:Module.finrank K (chainPair (H.mkQ.comp (rowPairFirst L)) (H.mkQ.comp (rowPairSecond L))).range≤1) :
    ∀ x∈L,x.1∈H∧x.2∈H := by
  let A:=H.mkQ.comp (rowPairFirst L)
  let B:=H.mkQ.comp (rowPairSecond L)
  change Module.finrank K (chainPair A B).range≤1 at h1
  have ha:=chainPair_rank_ge_first A B
  have hb:=chainPair_rank_ge_second A B
  have ha':=Submodule.finrank_mono (show A.range≤A.range⊔B.range from le_sup_left)
  have hb':=Submodule.finrank_mono (show B.range≤A.range⊔B.range from le_sup_right)
  have ha0:A.range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  have hb0:B.range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  intro x hx
  have he0:A ⟨x,hx⟩∈A.range:=⟨_,rfl⟩
  have he1:B ⟨x,hx⟩∈B.range:=⟨_,rfl⟩
  rw [ha0,Submodule.mem_bot] at he0
  rw [hb0,Submodule.mem_bot] at he1
  exact ⟨(Submodule.Quotient.mk_eq_zero H).mp he0,(Submodule.Quotient.mk_eq_zero H).mp he1⟩

theorem rank_four_impossible (S:CriticalSecondData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hl:Module.finrank K (h.secondResponseSpace eta)=4)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hcap:EvalPointCapacity T eta)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2) : False := by
  classical
  let L:=responseAnnSpace (h.secondResponseSpace eta) S.z0 S.z1
  let H:=etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta
  let F:=h.responseSurplusMap eta S.z0 S.z1
  let r:=Module.finrank K F.range
  obtain ⟨hact,hH,hHact⟩:=S.active_inactive_counts h hI heta h1 hnz hgen hV ht hline hzeroEval hplane
  have hL:=responseAnnSpace_dim (h.secondResponseSpace eta) S.z0 S.z1 S.zspan
  change Module.finrank K L+Module.finrank K (h.secondResponseSpace eta)=6 at hL
  have hL2:Module.finrank K L=2:=by omega
  have hsurplus:=h.responseSurplusMap_budget hI eta S.z0 S.z1 hm2
  change r+3*Module.finrank K (h.secondResponseSpace eta)≤15 at hsurplus
  have hr:r≤3:=by omega
  have hActSurplus:=h.responseSurplusMap_active_budget eta S.z0 S.z1
  change r+3*Module.finrank K (h.secondResponseSpace eta)+
    Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) S.active))≤S.active.card at hActSurplus
  have hmAct:=S.squareMoment_active_rank hcap hact
  have hrel:=h.two_relation_rank_bound eta S.z0 S.z1 S.zspan S.u0 S.u1 S.u2 S.relation0 S.relation1
  have hchain:Module.finrank K (chainPair (H.mkQ.comp (rowPairFirst L)) (H.mkQ.comp (rowPairSecond L))).range≤r:=
    (two_relation_abstract_chain_le L H S.u0 S.u1 S.u2 S.uind).trans hrel
  have hcommon : ∃ c:Fin 3→K,c≠0 ∧ ∀ x∈L,x.1∈K∙c∧x.2∈K∙c := by
    by_cases h0:H=⊥
    · exact small_chain_common_line L hL2 H h0 (hchain.trans hr)
    · have hA18:=hHact h0
      have hr1:r≤1:=by omega
      obtain ⟨c,hc,hc0⟩:=(Submodule.ne_bot_iff _).mp h0
      have hcH:K∙c=H:=Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hc) (by rwa [finrank_span_singleton hc0])
      refine ⟨c,hc0,fun x hx=>?_⟩
      rw [hcH]
      exact common_quotient_rows_zero L H (hchain.trans hr1) x hx
  obtain ⟨c,hc,hcL⟩:=hcommon
  let C:Submodule K (RowPair3 K):=(K∙c).prod (K∙c)
  have hLC:L≤C:=hcL
  have hCd:Module.finrank K C=2:=by rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,finrank_span_singleton hc]
  have hCL:L=C:=Submodule.eq_of_le_of_finrank_le hLC (by rw [hCd,hL2])
  have hc0:(c,0)∈L:=by rw [hCL];exact ⟨Submodule.mem_span_singleton_self _,Submodule.zero_mem _⟩
  have hc1:(0,c)∈L:=by rw [hCL];exact ⟨Submodule.zero_mem _,Submodule.mem_span_singleton_self _⟩
  let D:=pairBankSpan (projectedRowPair T eta S.z0 S.z1 c)
  have hD:Module.finrank K D≤r:=h.projectedRowPair_dim_le_surplus eta S.z0 S.z1 c hc0 hc1
  by_cases h0:H=⊥
  · have hD0:(S.u1,-S.u0)∈D:=h.projectedRowPair_contains_relation eta S.z0 S.z1 S.zspan S.u0 S.u1 c hc S.relation0 hc0 hc1 h0
    have hD1:(S.u2,-S.u1)∈D:=h.projectedRowPair_contains_relation eta S.z0 S.z1 S.zspan S.u1 S.u2 c hc S.relation1 hc0 hc1 h0
    have hP:S.relationPencil≤D:=sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hD0)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hD1)
    have hDl:=Submodule.finrank_mono hP
    rw [S.relationPencil_dim] at hDl
    have hact18:18≤S.active.card:=by omega
    exact S.projectedRankThree_pencil_impossible h hI c hc hcap hact18 hP (hD.trans hr)
  · have hA18:=hHact h0
    have hr1:r≤1:=by omega
    exact S.projectedRankOne_impossible h hI c hc hcap hact (hD.trans hr1)

#print axioms CriticalSecondData.active_inactive_counts
#print axioms CriticalSecondData.rank_four_impossible
end CriticalSecondData
end M3Foundation
