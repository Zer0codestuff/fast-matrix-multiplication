import NativeBinaryEncoding
import SecondBlockBasis
/-! Native t=2 row-image aggregate of dimension at most three:
the two-coordinate physical response is a binary coefficient-pencil
block tensor. The all-field elementary pencil theorem gives q≤l. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.second_binary_small_row_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (H:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K))) (hH:Module.finrank K H≤3)
    (hrow:∀ u,(h.secondRowMap eta u).range≤H)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤
      Module.finrank K (h.secondResponseSpace eta) := by
  classical
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let z:Fin 2→T.secondZ eta:=![z0,z1]
  let theta:Fin 2→Fin 3→K:=![theta0,theta1]
  obtain ⟨E,P,he⟩:=h.second_binary_encoding eta H hrow theta z
  have he00:(coefficientBlockEntry E P 0 0).mulVecLin=h.secondThetaBlock eta theta0 z0:=he 0 0
  have he01:(coefficientBlockEntry E P 0 1).mulVecLin=h.secondThetaBlock eta theta0 z1:=he 0 1
  have he10:(coefficientBlockEntry E P 1 0).mulVecLin=h.secondThetaBlock eta theta1 z0:=he 1 0
  have he11:(coefficientBlockEntry E P 1 1).mulVecLin=h.secondThetaBlock eta theta1 z1:=he 1 1
  have hRank:(coefficientFlatten E P).rank=Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)):=by
    rw [coefficientFlatten_rank_pair,he00,he01,he10,he11]
    exact h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta
  have hTrans (i k:Fin 2):coefficientBlockEntry (fun j=>(E j).transpose) P i k=coefficientBlockEntry E P k i:=rfl
  have hR':(coefficientFlatten (fun j=>(E j).transpose) P).rank≤Module.finrank K (h.secondResponseSpace eta):=by
    rw [coefficientFlatten_rank_pair,hTrans,hTrans,hTrans,hTrans,he00,he01,he10,he11]
    exact h.secondBlock_transpose_rank_le eta theta0 theta1 z0 z1
  have hzero:CoefficientZeroFree E P:=by
    intro w u hw hu hbad
    have hh:=congrArg (binaryPairEquiv (K:=K)) hbad
    rw [coefficientFlatten_pair,binaryPairEquiv_pure,he00,he01,he10,he11] at hh
    have hw':w 0≠0∨w 1≠0:=by
      by_contra! hbad
      exact hw (by funext i;fin_cases i <;> simp [hbad.1,hbad.2])
    apply h.secondBlock_no_pure_kernel eta theta0 theta1 z0 z1 hZi hTheta h1 hnz u (w 0) (w 1) hu hw'
    exact hh
  have hspan:Module.finrank K (coefficientSpace E)≤3:=by
    change Module.finrank K (Submodule.span K (Set.range E))≤3
    have he:=finrank_range_le_card (R:=K) E
    rw [Fintype.card_fin] at he
    exact he.trans hH
  have heq:=coefficient_small_span_transpose_rank E P hspan hzero (by rwa [hRank])
  rw [hRank] at heq
  exact heq ▸ hR'

#print axioms MatrixTape.BrentExact.second_binary_small_row_rank
end M3Foundation
