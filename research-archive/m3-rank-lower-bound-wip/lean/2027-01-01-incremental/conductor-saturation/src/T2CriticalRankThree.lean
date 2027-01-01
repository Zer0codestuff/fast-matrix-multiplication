import T2CriticalRankFour
import CriticalPlaneAnnihilator
import ResponseRankSplit
/-! Critical product q=4 cannot have response dimension at most three.
The physical aggregate is a plane; quotienting cancellation by the
common normal plus the possibly independent inactive row line produces
a disjoint surplus credit. No identification of those two lines is
assumed. -/
namespace M3Foundation
open Module M3Conductor M3Atoms M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem rank_three_impossible (S:CriticalSecondData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4)
    (hl:Module.finrank K (h.secondResponseSpace eta)≤3)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hcap:EvalPointCapacity T eta)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2) : False := by
  classical
  let R:=h.secondResponseSpace eta
  let L:=responseAnnSpace R S.z0 S.z1
  let K0:=etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta
  let F:=h.responseSurplusMap eta S.z0 S.z1
  let r:=Module.finrank K F.range
  obtain ⟨H,hH,hHval⟩:=S.critical_response_aggregate_two h heta hq hl
  have he (z:T.secondZ eta) (hz:z≠0):R.map (fixedResponseEval z)=H:=by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro w ⟨a,ha,rfl⟩
      exact hHval a ha z
    · rw [hH]
      exact h.second_eval_range_ge_two eta heta h1 hnz z hz
  obtain ⟨c,hc,hc0,hc1,hR3,q,hqind⟩:=critical_plane_row_ann_structure R hl S.z0 S.z1 S.zspan S.zind H hH he
  let C:Submodule K (Fin 3→K):=K∙c
  let D:=pairBankSpan (projectedRowPair T eta S.z0 S.z1 c)
  obtain ⟨hact,hK0,hKact⟩:=S.active_inactive_counts h hI heta h1 hnz hgen hV ht hline hzeroEval hplane
  change Module.finrank K K0≤1 at hK0
  have hAct18:K0≠⊥→S.active.card=18:=hKact
  have hsurplus:=h.responseSurplusMap_budget hI eta S.z0 S.z1 hm2
  change r+3*Module.finrank K R≤15 at hsurplus
  have hr:r≤6:=by omega
  have hActSurplus:=h.responseSurplusMap_active_budget eta S.z0 S.z1
  change r+3*Module.finrank K R+
    Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) S.active))≤S.active.card at hActSurplus
  have hmAct:=S.squareMoment_active_rank hcap hact
  have hbudget (J:Submodule K (Fin 3→K)) (hcJ:c∈J) (hK:K0≤J):
      Module.finrank K D+
      Module.finrank K (chainPair (J.mkQ.comp (rowPairFirst L)) (J.mkQ.comp (rowPairSecond L))).range≤r:=
    h.projectedRowPair_plus_chain_budget eta S.z0 S.z1 S.zspan S.u0 S.u1 S.u2 S.uind
      S.relation0 S.relation1 c hc0 hc1 J hcJ hK
  have hp (hcK:c∉K0):S.relationPencil≤D:=by
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (h.projectedRowPair_contains_relation_outside eta S.z0 S.z1 S.zspan S.u0 S.u1 c hc S.relation0 hc0 hc1 hcK)
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (h.projectedRowPair_contains_relation_outside eta S.z0 S.z1 S.zspan S.u1 S.u2 c hc S.relation1 hc0 hc1 hcK)
  by_cases hKC:K0≤C
  · have hrank:=chain_rank_three_of_independent_mod L C q hqind
    have hDC:=hbudget C (Submodule.mem_span_singleton_self _) hKC
    by_cases hK:K0=⊥
    · have hpc:=hp (by rwa [hK,Submodule.mem_bot])
      have hPD:=Submodule.finrank_mono hpc
      rw [S.relationPencil_dim] at hPD
      have hA18:18≤S.active.card:=by omega
      have hD3:Module.finrank K D≤3:=by omega
      exact S.projectedRankThree_pencil_impossible h hI c hc hcap hA18 hpc hD3
    · have hA18:=hAct18 hK
      have hD1:Module.finrank K D≤1:=by omega
      exact S.projectedRankOne_impossible h hI c hc hcap hact hD1
  · let J:=C⊔K0
    have hqJ:=independent_pair_nonzero_mod_sup C K0 hK0 q.val.1 q.val.2 hqind
    have hchain:=chain_rank_two_of_nonzero_mod L J q hqJ
    have hDJ:=hbudget J ((show C≤J from le_sup_left) (Submodule.mem_span_singleton_self _)) le_sup_right
    have hKn:K0≠⊥:=by intro he;exact hKC (by rw [he];exact bot_le)
    have hA18:=hAct18 hKn
    have hcn:c∉K0:=by
      intro hm
      apply hKC
      have hle:C≤K0:=(Submodule.span_singleton_le_iff_mem _ _).mpr hm
      have he:C=K0:=Submodule.eq_of_le_of_finrank_le hle (by
        change Module.finrank K K0≤Module.finrank K (K∙c:Submodule K (Fin 3→K))
        rw [finrank_span_singleton hc];exact hK0)
      rw [he]
    have hD3:Module.finrank K D≤3:=by omega
    exact S.projectedRankThree_pencil_impossible h hI c hc hcap (by omega) (hp hcn) hD3

theorem critical_product_impossible (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4)
    (hl:Module.finrank K (h.secondResponseSpace eta)≤4)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hcap:EvalPointCapacity T eta)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2) : False := by
  classical
  obtain ⟨S⟩:=h.critical_second_affine_data eta heta h1 hnz ht hq
  by_cases h4:Module.finrank K (h.secondResponseSpace eta)=4
  · exact S.rank_four_impossible h hI heta h1 hnz hgen hV ht h4 hm2 hcap hline hzeroEval hplane
  · exact S.rank_three_impossible h hI heta h1 hnz hgen hV ht hq (by omega) hm2 hcap hline hzeroEval hplane

#print axioms CriticalSecondData.rank_three_impossible
#print axioms CriticalSecondData.critical_product_impossible
end CriticalSecondData
end M3Foundation
