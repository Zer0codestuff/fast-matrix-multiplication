import NativeSmallRowBinary
import T2CriticalResponseFive
import NativeD1PairClosure
import GenericInputPairOpen
import FirstOneStationExtract
/-! Final t2 nonminimal contradiction once its native row aggregate
is at most three; both q=5 and q=6 covered with full-slot response
budget and the elementary binary coefficient-pencil theorem. -/
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
theorem MatrixTape.BrentExact.second_two_nonminimal_small_row_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6)
    (hline:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (H:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K))) (hH:Module.finrank K H≤3)
    (hrow:∀ u,(h.secondRowMap eta u).range≤H) : False := by
  have hh:=h.second_binary_small_row_rank eta heta h1 hnz ht H hH hrow hq
  have hb:=h.secondResponse_budget eta
  rw [hI,hm2,Fintype.card_fin] at hb
  have hq5:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤5:=by omega
  have hcap:=h.second_critical_response_not_five hI eta heta h1 hnz hgen hV ht hq5 hm2 hline hzeroEval
  omega

theorem StationaryWordData.two_nonminimal_partial_pair_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    (S:StationaryWordData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))) :
    ∀ u v,Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range:
      Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)))≤3 := by
  have hU (i:I):(T.U i).mulVec eta≠0:=by
    intro hz
    obtain ⟨u,hu⟩:=h1
    have hh:=congrFun hu i
    rw [T.maskLin_dot,hz,dotProduct_zero] at hh
    exact zero_ne_one hh
  obtain ⟨q,hq',hgood⟩:=mask_ratio_of_pair_poly_open T eta hU
  obtain ⟨r,hr,hcross⟩:=cross_open_from_open (1:MvPolynomial (Fin 3) K) one_ne_zero
  apply generic_pair_dim_le_three_everywhere (h.secondRowFamily eta) (q*r) (mul_ne_zero hq' hr)
  intro x hx
  rw [map_mul] at hx
  obtain ⟨hm,hn,hg⟩:=hgood x (mul_ne_zero_iff.mp hx).1
  obtain ⟨_,ha0⟩:=hcross x (mul_ne_zero_iff.mp hx).2
  let u:=firstInput x
  let v:=secondInput x
  let a:=rowCross3 u v
  obtain ⟨h0,h1'⟩:=rowCross3_nonzero_duals u v ha0
  obtain ⟨hua,hva⟩:=rowCross3_ann u v
  exact S.native_partial_no_four_d1 h hI heta u v a ha0 hua hva hm hn hg h0 h1' hq

#print axioms MatrixTape.BrentExact.second_two_nonminimal_small_row_impossible
#print axioms StationaryWordData.two_nonminimal_partial_pair_three
end M3Foundation
