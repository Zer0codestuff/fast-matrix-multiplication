import RegularI5ProjectedResponseExact
/-! In the rank-five selected response, its geometric projection
loses exactly two special coordinates. At a transverse common
quotient probe, the geometric response therefore cannot vanish:
otherwise all responses come from one probe, which kills the
special input and has rank at most two. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.projected_probe_decompose
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (heta:eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (wf wg:partialSecondConductor T eta G) (theta u:Fin 3→K):
    projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u theta)=
      dotProduct c.f theta•projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u c.theta0)+
      dotProduct c.g theta•projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u c.theta1):=by
  obtain ⟨t,ht⟩:=c.physical_probe_decompose heta theta
  ext p q
  change ((PartialRep T eta G hB u (twoWordFrame wf wg q)).val.mulVec theta) (axes p)=_
  conv_lhs=>rw [ht,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,partialRep_input_zero]
  simp [projectedResponsePair,partialSecondResponse_apply,Pi.add_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem RegularResponseRows.fzero_projected_probe_nonzero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (heta:eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3) (j:Fin 3)
    (haxes:∀ p,axes p≠j) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hRank:Module.finrank K ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg))=3)
    (theta:Fin 3→K) (hf0:dotProduct c.f theta=0) (hg0:dotProduct c.g theta≠0):
    1≤Module.finrank K ((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range:=by
  let R:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair axes wf wg)
  let F(t:Fin 3→K):=(pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg t)
  have he(t u:Fin 3→K):F t u=projectedResponsePair axes wf wg (partialSecondResponse T eta G hB u t):=
    partialProbePairAt_projected_apply T eta G hB axes wf wg t u
  by_contra! hBad
  change Module.finrank K (F theta).range<1 at hBad
  have hZero:(F theta).range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  have h1(u:Fin 3→K):F c.theta1 u=0:=by
    have hh:=c.projected_probe_decompose heta G hB axes wf wg theta u
    rw [←he,←he,←he,hf0,zero_smul,zero_add] at hh
    have hZ:F theta u=0:=by
      have hh:F theta u∈(F theta).range:=⟨u,rfl⟩
      rwa [hZero,Submodule.mem_bot] at hh
    rw [hZ] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left hg0
  have hR:R≤(F c.theta0).range:=by
    unfold R partialSecondResponseSpace
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨u,t⟩,rfl⟩,rfl⟩
    rw [c.projected_probe_decompose heta G hB axes wf wg t u,←he,←he,h1,smul_zero,add_zero]
    exact (F c.theta0).range.smul_mem _ ⟨u,rfl⟩
  have hK:unitVec (K:=K) j∈(F c.theta0).ker:=by
    apply LinearMap.mem_ker.mpr
    rw [he]
    ext p q
    fin_cases q
    · change ((PartialRep T eta G hB (unitVec j) wf).val.mulVec c.theta0) (axes p)=0
      rw [hf,Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul]
      simp [unitVec,Pi.single_apply,haxes p]
    · change ((PartialRep T eta G hB (unitVec j) wg).val.mulVec c.theta0) (axes p)=0
      rw [hg,Matrix.vecMulVec_mulVec,c.hg0,op_smul_eq_smul,zero_smul]
      rfl
  have hKdim:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hK)
  rw [finrank_span_singleton (unitVec_nonzero j)] at hKdim
  have hd:=(F c.theta0).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hRdim:=Submodule.finrank_mono hR
  change Module.finrank K R=3 at hRank
  omega

#print axioms RegularResponseRows.projected_probe_decompose
#print axioms RegularResponseRows.fzero_projected_probe_nonzero
end M3Atoms
