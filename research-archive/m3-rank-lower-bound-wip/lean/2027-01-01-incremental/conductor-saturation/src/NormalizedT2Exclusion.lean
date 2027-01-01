import T2CriticalRankThree
import T2StationarySmallRowFinal
import CommonLineTranspose
import T2RankTwoFirstFinal
import TwoConductorsM3
import SecondProductHopf
import FirstRepExistence
/-! Final normalized second-conductor budget. The only first-conductor
input is the actual low-atom growth implication at d≥2, proved
independently in the F package. No assumption of stationarity is left
in the d=1 branch. -/
namespace M3Foundation
open Module M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem StationaryWordData.two_nonminimal_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    (S:StationaryWordData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥):False:=by
  classical
  have hp:=S.two_nonminimal_partial_pair_three h hI heta h1 hq
  rcases binary_row_family_alternative (h.secondRowFamily eta) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) hp
    with ⟨H,hH,hAll⟩|⟨E,hE,L,hL,hEL⟩
  · exact h.second_two_nonminimal_small_row_impossible hI eta heta h1 hnz hgen hV ht hq hm2 hline hzeroEval H hH hAll
  · exact h.second_nonminimal_common_line_impossible hI eta heta h1 hnz ht hq hm2 E hE L hL hEL

theorem MatrixTape.BrentExact.second_two_impossible_of_first_growth
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I=21) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hcap:EvalPointCapacity T eta)
    (hgood:∀ G:Finset I,Module.finrank K (evalOn (activeU T G) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (activeU T G) x).range≤2)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2)
    (hgrowth:2≤Module.finrank K (T.conductorD eta)→
      Module.finrank K (T.conductorD eta)+2≤Module.finrank K (T.conductorE eta)) : False := by
  classical
  let Z:=T.secondZ eta
  have hZ0:Z≠⊥:=by intro he;change Module.finrank K Z=2 at ht;rw [he,finrank_bot] at ht;omega
  have hh:=h.secondSubcode_product_hopf eta heta h1 hnz Z le_rfl hZ0
  change Module.finrank K Z=2 at ht
  have hq4:4≤Module.finrank K (productSpan (T.maskSpace eta) Z):=by omega
  by_cases hq:Module.finrank K (productSpan (T.maskSpace eta) Z)=4
  · have hqle:Module.finrank K (productSpan (T.maskSpace eta) Z)≤5:=by omega
    have hl:=h.second_critical_response_not_five hI eta heta h1 hnz hgen hV ht hqle hm2 hline hzeroEval
    exact CriticalSecondData.critical_product_impossible h hI heta h1 hnz hgen hV ht hq hl hm2 hcap hline hzeroEval hplane
  have hq5:5≤Module.finrank K (productSpan (T.maskSpace eta) Z):=by omega
  have hcount:=h.twoConductorsM3 (by simp) (by simp) (by simp) hI eta heta h1
  change 3≤Module.finrank K (T.conductorD eta)+Module.finrank K Z at hcount
  by_cases he3:3≤Module.finrank K (T.conductorE eta)
  · have he:=h.secondProduct_le_four_of_e_ge_three hI eta heta hgood he3 ht h1 hnz
    change Module.finrank K (productSpan (T.maskSpace eta) Z)≤4 at he
    omega
  have hd1:Module.finrank K (T.conductorD eta)=1:=by
    by_contra hn
    have hh:=hgrowth (by omega)
    omega
  have hD0:T.conductorD eta≠⊥:=by intro he;rw [he,finrank_bot] at hd1;omega
  by_cases he1:Module.finrank K (T.conductorE eta)≤1
  · obtain ⟨S⟩:=h.station_data_of_first_e_one eta heta h1 he1 hD0
    exact S.two_nonminimal_impossible h hI heta h1 hnz hgen hV ht hq5 hm2 hline hzeroEval
  have he2:Module.finrank K (T.conductorE eta)=2:=by omega
  obtain ⟨d,hd,hd0⟩:=(Submodule.ne_bot_iff _).mp hD0
  let z:T.conductorD eta:=⟨d,hd⟩
  have hspan:T.conductorD eta=K∙z.val:=(Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hd) (by rw [finrank_span_singleton hd0,hd1])).symm
  have hr:=h.firstRep_rank_of_e_d_one eta z hspan
  rw [he2] at hr
  exact h.second_nonminimal_rank_two_first_impossible hI eta heta h1 hnz hgen hV ht hq5 hm2 hline hzeroEval z hr

#print axioms StationaryWordData.two_nonminimal_impossible
#print axioms MatrixTape.BrentExact.second_two_impossible_of_first_growth
end M3Foundation
