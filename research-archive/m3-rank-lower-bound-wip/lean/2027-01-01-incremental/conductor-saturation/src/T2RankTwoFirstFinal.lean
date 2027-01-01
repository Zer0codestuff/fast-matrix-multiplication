import CubicRankTwoRadicals
import BinarySymmetrizerRank
import QuotientPairBlockRank
import QuotientPairBlockBottom
import T2CriticalResponseFive
/-! Native t=2 nonminimal branch with one first word and physical
first product dimension two. Every block respects the two radical
lines. Bottom restrictions are full by zero-free, and the active
binary cubic quotient has equal native and transposed block ranks. -/
namespace M3Foundation
open Module M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.second_nonminimal_rank_two_first_impossible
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
    (d:T.conductorD eta) (hd:Module.finrank K (h.firstRepLin eta d).range=2):False:=by
  classical
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let C0:=h.firstRepLin eta d
  let F:=conductorCubicLinear C0
  let X:=F.ker
  let Y:=cubicThirdRad F
  obtain ⟨hX,hY⟩:=h.rank_two_first_radicals eta heta h1 hnz ht hq d hd
  change Module.finrank K X=1 at hX
  change Module.finrank K Y=1 at hY
  have hsym (u v s:Fin 3→K):F u v s=F v u s:=
    h.conductorCubic_symmetric eta heta d.val C0 (h.gamma_firstRepLin eta d) u v s
  let A:=h.secondThetaBlock eta theta0 z0
  let B:=h.secondThetaBlock eta theta0 z1
  let C:=h.secondThetaBlock eta theta1 z0
  let D:=h.secondThetaBlock eta theta1 z1
  have hmem (theta:Fin 3→K) (z:T.secondZ eta):h.secondThetaBlock eta theta z∈cubicSymmetrizerSpace F:=
    h.secondThetaBlock_symmetrizer eta theta d.val C0 (h.gamma_firstRepLin eta d) z
  have hA:=symmetrizer_maps_radicals F A (hmem theta0 z0)
  have hB:=symmetrizer_maps_radicals F B (hmem theta0 z1)
  have hC:=symmetrizer_maps_radicals F C (hmem theta1 z0)
  have hD:=symmetrizer_maps_radicals F D (hmem theta1 z1)
  have hX0:X≠⊥:=by intro he;rw [he,finrank_bot] at hX;omega
  have hY0:Y≠⊥:=by intro he;rw [he,finrank_bot] at hY;omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hX0
  obtain ⟨y,hy,hy0⟩:=(Submodule.ne_bot_iff _).mp hY0
  have hYs:K∙y=Y:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) (by rw [finrank_span_singleton hy0,hY])
  have hzero (a b:K) (hab:a≠0∨b≠0):mixedPairBlock A B C D (a•x,b•x)≠0:=
    h.secondBlock_no_pure_kernel eta theta0 theta1 z0 z1 hZi hTheta h1 hnz x a b hx0 hab
  obtain ⟨hFull,hFull'⟩:=mixedPairBlock_both_bottom_full A B C D x y hx0 hy0
    (by rw [hYs];exact hA hx) (by rw [hYs];exact hB hx) (by rw [hYs];exact hC hx)
    (by rw [hYs];exact hD hx) hzero
  rw [hYs] at hFull hFull'
  let a:=X.mapQ Y A hA
  let b:=X.mapQ Y B hB
  let c:=X.mapQ Y C hC
  let d':=X.mapQ Y D hD
  have hRank:=mixedPairBlock_quotient_rank_add A B C D X Y hA hB hC hD hFull
  have hRank':=mixedPairBlock_quotient_rank_add A C B D X Y hA hC hB hD hFull'
  change Module.finrank K (mixedPairBlock A B C D).range=Module.finrank K (mixedPairBlock a b c d').range+2*Module.finrank K Y at hRank
  change Module.finrank K (mixedPairBlock A C B D).range=Module.finrank K (mixedPairBlock a c b d').range+2*Module.finrank K Y at hRank'
  have hqEq:=h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta
  change Module.finrank K (mixedPairBlock A B C D).range=Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)) at hqEq
  have hq3:3≤Module.finrank K (mixedPairBlock a b c d').range:=by omega
  have hXd:Module.finrank K ((Fin 3→K)⧸X)=2:=by
    have hh:=Submodule.finrank_quotient_add_finrank X
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hX] at hh
    omega
  have hYd:Module.finrank K ((Fin 3→K)⧸Y)=2:=by
    have hh:=Submodule.finrank_quotient_add_finrank Y
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hY] at hh
    omega
  let Fq:=cubicRadicalQuotient F hsym
  have ha:a∈cubicSymmetrizerSpace Fq:=cubicRadicalQuotient_symmetrizer F hsym A (hmem theta0 z0)
  have hb:b∈cubicSymmetrizerSpace Fq:=cubicRadicalQuotient_symmetrizer F hsym B (hmem theta0 z1)
  have hc:c∈cubicSymmetrizerSpace Fq:=cubicRadicalQuotient_symmetrizer F hsym C (hmem theta1 z0)
  have hd':d'∈cubicSymmetrizerSpace Fq:=cubicRadicalQuotient_symmetrizer F hsym D (hmem theta1 z1)
  have hqeq:=binary_symmetrizer_rank_eq Fq hXd hYd
    (cubicRadicalQuotient_symmetric F hsym) (cubicRadicalQuotient_concise F hsym) a b c d' ha hb hc hd' hq3
  have hresp:=h.secondBlock_transpose_rank_le eta theta0 theta1 z0 z1
  change Module.finrank K (mixedPairBlock A C B D).range≤Module.finrank K (h.secondResponseSpace eta) at hresp
  have hQEq':Module.finrank K (mixedPairBlock a b c d').range=
      Module.finrank K (mixedPairBlock a c b d').range:=hqeq
  have hqL:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤
      Module.finrank K (h.secondResponseSpace eta):=by
    calc
      _=Module.finrank K (mixedPairBlock A B C D).range:=hqEq.symm
      _=Module.finrank K (mixedPairBlock a b c d').range+2*Module.finrank K Y:=hRank
      _=Module.finrank K (mixedPairBlock a c b d').range+2*Module.finrank K Y:=congrArg (fun n=>n+2*Module.finrank K Y) hQEq'
      _=Module.finrank K (mixedPairBlock A C B D).range:=hRank'.symm
      _≤_:=hresp
  have hbudget:=h.secondResponse_budget eta
  rw [hI,Fintype.card_fin,hm2] at hbudget
  have hq5:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤5:=by omega
  have hl:=h.second_critical_response_not_five hI eta heta h1 hnz hgen hV ht hq5 hm2 hline hzeroEval
  omega

#print axioms MatrixTape.BrentExact.second_nonminimal_rank_two_first_impossible
end M3Foundation
