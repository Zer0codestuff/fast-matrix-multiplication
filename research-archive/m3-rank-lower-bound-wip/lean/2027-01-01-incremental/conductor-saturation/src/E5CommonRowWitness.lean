import NativeRankTwoE5
import RankOneTerminalPack
/-! Native e≥5 gives a common-row invertible response matrix, using
the elementary joint-symmetry penalty and the independently verified
rank-one linear-family factorization. This witness serves the d=3
tangent branch as well as the d=2 terminal. -/
open scoped Matrix
namespace M3Foundation
open Module M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem MatrixTape.BrentExact.second_response_rank_le_one_of_e_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z.val≠0) (he:5≤Module.finrank K (T.conductorE eta)) :
    ∀ u,(h.secondRep eta u z).val.rank≤1:=by
  intro u
  by_contra! hbad
  let B:=(h.secondRep eta u z).val
  have hB:B.mulVec eta=0:=h.secondRep_zero eta u z
  have hk:K∙eta≤B.mulVecLin.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr hB
  have hker:=Submodule.finrank_mono hk
  rw [finrank_span_singleton heta] at hker
  have hd:=B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  change 1<B.rank at hbad
  have hR:B.rank=2:=by omega
  have hh:=h.second_rankTwo_forbids_e_five eta heta h1 hnz z hz u hR
  omega

theorem MatrixTape.BrentExact.second_common_row_witness_of_e_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z.val≠0) (he:5≤Module.finrank K (T.conductorE eta)) :
    ∃ (f:Fin 3→K) (L:Matrix (Fin 3) (Fin 3) K),
      f≠0∧dotProduct f eta=0∧L.det≠0∧
      (∀ u,(h.secondRep eta u z).val=Matrix.vecMulVec (L.mulVec u) f)∧
      (∀ i,z.val i=0→f ᵥ* T.V i=0):=by
  have hr:=h.second_response_rank_le_one_of_e_five eta heta h1 hnz z hz he
  obtain ⟨f,l,hf,hfe,hbij,hform,hzero⟩:=rankOne_second_response_common_row h eta heta h1 hnz z hz hr
  let L:=l.toMatrix'
  have hL:L.mulVecLin=l:=LinearMap.mulVecLin_toMatrix' l
  have hLe (u:Fin 3→K):L.mulVec u=l u:=LinearMap.congr_fun hL u
  have hLi:Function.Injective L.mulVec:=by
    intro x y hxy
    exact hbij.1 ((hLe x).symm.trans (hxy.trans (hLe y)))
  have hu:IsUnit L.det:=(Matrix.isUnit_iff_isUnit_det L).mp (Matrix.mulVec_injective_iff_isUnit.mp hLi)
  exact ⟨f,L,hf,hfe,isUnit_iff_ne_zero.mp hu,fun u=>by rw [hLe];exact hform u,hzero⟩

#print axioms MatrixTape.BrentExact.second_response_rank_le_one_of_e_five
#print axioms MatrixTape.BrentExact.second_common_row_witness_of_e_five
end M3Foundation
