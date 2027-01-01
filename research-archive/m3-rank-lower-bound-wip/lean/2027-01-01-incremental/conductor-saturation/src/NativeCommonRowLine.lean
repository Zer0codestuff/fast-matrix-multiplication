import NativeRowRankThree
import ThreeSmallRowTerminal
import BinaryRowFamilyAlternative
/-! Native common-line terminal preliminaries. A physical column-plane
confines the second product to four dimensions. A fixed nonzero
second word cannot have every output column in one physical line. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.secondRowMap_dot_response
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u r theta:Fin 3→K)
    (z:T.secondZ eta):dotProduct r (h.secondResponse eta u theta z)=
      dotProduct (h.secondRowMap eta u r z) theta:=by
  change dotProduct r ((h.secondRep eta u z).val.mulVec theta)=
    dotProduct (Matrix.vecMul r (h.secondRep eta u z).val) theta
  exact Matrix.dotProduct_mulVec _ _ _

theorem MatrixTape.BrentExact.second_colspace_product_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (ht:Module.finrank K (T.secondZ eta)=2)
    (H:Submodule K (Fin 3→K))
    (hH:∀ u theta z,h.secondResponse eta u theta z∈H):
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤2*Module.finrank K H:=by
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  rw [←h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta]
  let f:=mixedPairBlock (h.secondThetaBlock eta theta0 z0)
    (h.secondThetaBlock eta theta0 z1) (h.secondThetaBlock eta theta1 z0)
    (h.secondThetaBlock eta theta1 z1)
  have he:f.range≤H.prod H:=by
    rintro w ⟨⟨u,v⟩,rfl⟩
    exact ⟨H.add_mem (hH u theta0 z0) (hH v theta0 z1),
      H.add_mem (hH u theta1 z0) (hH v theta1 z1)⟩
  have hd:=Submodule.finrank_mono he
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at hd
  exact by change Module.finrank K f.range≤_;omega

theorem MatrixTape.BrentExact.second_common_row_ann_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (ht:Module.finrank K (T.secondZ eta)=2)
    (c:Fin 3→K) (hc:c≠0) (hzero:∀ u,h.secondRowMap eta u c=0):
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4:=by
  let H:=laneAnnihilator (K∙c)
  have hH:Module.finrank K H=2:=by
    have hh:=laneAnnihilator_finrank (K∙c)
    rw [finrank_span_singleton hc,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have he:=h.second_colspace_product_bound eta heta ht H (fun u theta z=>by
    change dotLin (h.secondResponse eta u theta z)∈(K∙c).dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hw
    rw [←ha,map_smul]
    change a*dotProduct (h.secondResponse eta u theta z) c=0
    rw [dotProduct_comm,h.secondRowMap_dot_response eta u c theta z,hzero u,LinearMap.zero_apply,zero_dotProduct,mul_zero])
  omega

theorem MatrixTape.BrentExact.second_fixed_word_not_colline
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z≠0)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤1)
    (he:∀ u theta,h.secondResponse eta u theta z∈H):False:=by
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let f: (Fin 3→K)→ₗ[K]((Fin 3→K)×(Fin 3→K)):=
    (h.secondThetaBlock eta theta0 z).prod (h.secondThetaBlock eta theta1 z)
  have hi:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    by_contra h0
    apply h.secondRep_nonzero eta h1 hnz u h0 z (fun h0=>hz (Subtype.ext h0))
    exact pairEval_eq_zero_of_basis eta theta0 theta1 hTheta _ (h.secondRep_zero eta u z) hu
  have hle:f.range≤H.prod H:=by
    rintro w ⟨u,rfl⟩
    exact ⟨he u theta0,he u theta1⟩
  have hd:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at hd
  omega

theorem MatrixTape.BrentExact.second_fixed_word_not_ann_plane
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z≠0)
    (E:Submodule K (Fin 3→K)) (hE:Module.finrank K E=2)
    (he:∀ u r,r∈E→h.secondRowMap eta u r z=0):False:=by
  let H:=laneAnnihilator E
  have hH:Module.finrank K H=1:=by
    have hh:=laneAnnihilator_finrank E
    rw [hE,Fintype.card_fin] at hh
    change Module.finrank K H+2=3 at hh
    omega
  apply h.second_fixed_word_not_colline eta heta h1 hnz z hz H hH.le
  intro u theta
  change dotLin (h.secondResponse eta u theta z)∈E.dualAnnihilator
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro r hr
  change dotProduct (h.secondResponse eta u theta z) r=0
  rw [dotProduct_comm,h.secondRowMap_dot_response eta u r theta z,he u r hr,zero_dotProduct]

#print axioms MatrixTape.BrentExact.second_colspace_product_bound
#print axioms MatrixTape.BrentExact.second_common_row_ann_bound
#print axioms MatrixTape.BrentExact.second_fixed_word_not_ann_plane
end M3Foundation
