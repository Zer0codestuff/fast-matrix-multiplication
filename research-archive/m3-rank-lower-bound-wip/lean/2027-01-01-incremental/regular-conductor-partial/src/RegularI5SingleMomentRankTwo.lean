import RegularI5ThinMomentLine
/-! Single old-dependent moment with literal row rank two. No
rational moving row is promoted to a fixed row. The finite generic
subspace-open gives EVERY row-probe value a physical lift, so the
difference tests supported on the small complement have full native
column aggregate. A fixed annihilator would force all lifts onto one
row direction and reduce the literal row-probe dimension to one. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem single_old_moment_rowmap_in_thin_bank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k theta u v:Fin 3→K)
    (htheta:theta≠0) (hva:dotProduct v a=0) (c:K) (hc:c≠0) (G:Finset I)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hL:∀ i∈G,T.maskLin eta u i*T.alpha (Matrix.vecMulVec theta v) i=
      T.maskLin eta k i*T.maskLin eta (c•u) i)
    (hK:stationInnerKernel T Gᶜ a=K∙theta) (hGen:FixedI5MomentGeneric T eta a k Gᶜ):
    let H:=G.filter (fun i=>T.maskLin eta u i≠0)
    (retainedRowProbe T H k).range≤stationThinMomentBank T Gᶜ H a:=by
  classical
  let H:=G.filter (fun i=>T.maskLin eta u i≠0)
  let P:=retainedRowProbe T H k
  let D:=stationThinMomentBank T Gᶜ H a
  have he:retainedAlphaFull T H (Matrix.vecMulVec theta v)=c•P eta:=by
    funext i
    rw [retainedAlphaFull_apply]
    by_cases hi:i∈H
    · rw [if_pos hi]
      obtain ⟨hiG,hn⟩:=Finset.mem_filter.mp hi
      have hh:=hL i hiG
      rw [map_smul,Pi.smul_apply,smul_eq_mul] at hh
      change T.alpha (Matrix.vecMulVec theta v) i=c*(if i∈H then dotProduct k ((T.U i).mulVec eta) else 0)
      rw [if_pos hi,←T.maskLin_dot]
      apply mul_left_cancel₀ hn
      linear_combination hh
    · rw [if_neg hi]
      change 0=c*(if i∈H then _ else 0)
      rw [if_neg hi,mul_zero]
  have hMem:c•P eta∈D:=by
    rw [←he]
    exact ⟨Matrix.vecMulVec theta v,(stationThinTester_eq_outer T Gᶜ a theta htheta hK _).mpr ⟨⟨v,by change dotProduct a v=0;rwa [dotProduct_comm]⟩,rfl⟩,rfl⟩
  have hP:P eta∈D:=by
    have hh:=D.smul_mem c⁻¹ hMem
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh
  exact hGen H hP

open Classical in
theorem single_old_moment_rank_two_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta u:Fin 3→K) (hk:k≠0) (htheta:theta≠0)
    (G:Finset I) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hK:stationInnerKernel T Gᶜ a=K∙theta)
    (hZ:(G.filter (fun i=>T.maskLin eta u i=0)).card≤8)
    (hRow:let H:=G.filter (fun i=>T.maskLin eta u i≠0)
      (retainedRowProbe T H k).range≤stationThinMomentBank T Gᶜ H a)
    (hRank:2≤Module.finrank K (retainedRowProbe T (G.filter (fun i=>T.maskLin eta u i≠0)) k).range):False:=by
  classical
  let H:=G.filter (fun i=>T.maskLin eta u i≠0)
  let Z:=G.filter (fun i=>T.maskLin eta u i=0)
  let P:=retainedRowProbe T H k
  let E:Submodule K (Matrix (Fin 3) (Fin 3) K):=
    ⨅ i:{i//i∉Z},((LinearMap.proj i.val).comp T.alphaLin).ker
  have hE(A:Matrix (Fin 3) (Fin 3) K):A∈E↔∀ i∉Z,T.alpha A i=0:=by
    simp [E,LinearMap.mem_ker,MatrixTape.alphaLin_apply]
  have hSup:supported T.rotate Z E:=fun A hA i hi=>(hE A).mp hA i hi
  have hLift(x:Fin 3→K):∃ v:(dotLin a).ker,
        retainedAlphaFull T H (Matrix.vecMulVec theta v.val)=P x∧
        Matrix.vecMulVec x k-Matrix.vecMulVec theta v.val∈E:=by
    obtain ⟨A,hA,hAP⟩:=hRow ⟨x,rfl⟩
    obtain ⟨v,hv⟩:=(stationThinTester_eq_outer T Gᶜ a theta htheta hK A).mp hA
    rw [hv] at hAP
    refine ⟨v,hAP,?_⟩
    apply (hE _).mpr
    intro i hi
    have he:T.alpha (Matrix.vecMulVec x k-Matrix.vecMulVec theta v.val) i=
        T.alpha (Matrix.vecMulVec x k) i-T.alpha (Matrix.vecMulVec theta v.val) i:=by
      change T.alphaLin (_-_) i=_
      rw [map_sub,Pi.sub_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply]
    rw [he,sub_eq_zero]
    by_cases hg:i∈G
    · have hH:i∈H:=Finset.mem_filter.mpr ⟨hg,fun hz=>hi (Finset.mem_filter.mpr ⟨hg,hz⟩)⟩
      have hh:=congrFun hAP i
      rw [retainedAlphaFull_apply,if_pos hH] at hh
      change T.alpha (Matrix.vecMulVec theta v.val) i=(if i∈H then dotProduct k ((T.U i).mulVec x) else 0) at hh
      rw [if_pos hH] at hh
      rw [alpha_outer_eval,←Matrix.dotProduct_mulVec]
      exact hh.symm
    · have h1:T.alpha (Matrix.vecMulVec x k) i=0:=by rw [alpha_outer_eval,hU i hg,zero_dotProduct]
      have hK':theta∈stationInnerKernel T Gᶜ a:=hK ▸ Submodule.mem_span_singleton_self theta
      have hh:=hK' i (Finset.mem_compl.mpr hg)
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
      rw [h1,alpha_outer_eval,←Matrix.dotProduct_mulVec,←hc,dotProduct_smul,
        show dotProduct v.val a=0 by rw [dotProduct_comm];exact v.property,smul_zero]
  have hMass:=col_mass_to_U h.rotate Z E hSup
  rw [Fintype.card_fin] at hMass
  have hZ8:=activeU_finrank_le T.rotate Z
  change Z.card≤8 at hZ
  let N:=laneAnnihilator (colAggregate E)
  have hN:N≠⊥:=by
    have hh:=laneAnnihilator_finrank (colAggregate E)
    rw [Fintype.card_fin] at hh
    intro he
    change Module.finrank K N+_=3 at hh
    rw [he,finrank_bot] at hh
    omega
  obtain ⟨r,hr,hr0⟩:=(Submodule.ne_bot_iff _).mp hN
  have hAn(x:Fin 3→K)(v:(dotLin a).ker)
      (hTest:Matrix.vecMulVec x k-Matrix.vecMulVec theta v.val∈E):
      dotProduct r x•k=dotProduct r theta•v.val:=by
    have hh:Matrix.vecMul r (Matrix.vecMulVec x k-Matrix.vecMulVec theta v.val)=0:=by
      funext j
      have hcol:(fun i=>(Matrix.vecMulVec x k-Matrix.vecMulVec theta v.val) i j)∈colAggregate E:=
        Submodule.subset_span ⟨_,hTest,j,rfl⟩
      exact (Submodule.mem_dualAnnihilator (dotLin r)).mp hr _ hcol
    rw [Matrix.vecMul_sub,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,sub_eq_zero] at hh
    exact hh
  have hRtheta:dotProduct r theta≠0:=by
    intro he
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hr0
    obtain ⟨v,hv,hv'⟩:=hLift (unitVec p)
    have hh:=hAn _ v hv'
    rw [he,zero_smul] at hh
    simp only [unitVec,dotProduct_single_one] at hh
    exact hk ((smul_eq_zero.mp hh).resolve_left hp)
  have hP:P.range≤K∙retainedAlphaFull T H (Matrix.vecMulVec theta k):=by
    rintro _ ⟨x,rfl⟩
    obtain ⟨v,hv,hv'⟩:=hLift x
    have he:=hAn x v hv'
    have hEq:v.val=((dotProduct r theta)⁻¹*dotProduct r x)•k:=by
      have hh:=congrArg (fun y:Fin 3→K=>(dotProduct r theta)⁻¹•y) he
      rw [smul_smul,smul_smul,inv_mul_cancel₀ hRtheta,one_smul] at hh
      exact hh.symm
    rw [←hv,hEq,Matrix.vecMulVec_smul,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hh:Module.finrank K P.range≤1:=(Submodule.finrank_mono hP).trans ((finrank_span_le_card _).trans (by simp))
  change 2≤Module.finrank K P.range at hRank
  omega

#print axioms single_old_moment_rowmap_in_thin_bank
#print axioms single_old_moment_rank_two_impossible
end M3Atoms
