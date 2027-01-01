import CriticalWindowPlane
import CriticalSecondData
/-! Critical product q=4 provides a native sequence of four independent
paired physical columns and six overlapping response windows. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

noncomputable def cubicTheta (S:CriticalSecondData T eta) (h:T.BrentExact):Fin 4→Matrix (Fin 3) (Fin 3) K :=
  ![(h.secondRep eta S.u0 S.z1).val,(h.secondRep eta S.u1 S.z1).val,
    (h.secondRep eta S.u2 S.z1).val,-(h.secondRep eta S.u2 S.z0).val]

theorem cubicTheta_relation (S:CriticalSecondData T eta) (h:T.BrentExact) :
    (h.secondRep eta S.u0 S.z0).val= -S.cubicTheta h 1 ∧
    (h.secondRep eta S.u1 S.z0).val= -S.cubicTheta h 2 ∧
    (h.secondRep eta S.u2 S.z0).val= -S.cubicTheta h 3:=by
  constructor
  · have he:(h.secondRep eta S.u0 S.z0).val+S.cubicTheta h 1=0:=by
      apply h.betaLin_injective
      change T.betaLin ((h.secondRep eta S.u0 S.z0).val+(h.secondRep eta S.u1 S.z1).val)=T.betaLin 0
      rw [map_add,map_zero,h.beta_secondRep,h.beta_secondRep]
      exact S.relation0
    exact eq_neg_iff_add_eq_zero.mpr he
  constructor
  · have he:(h.secondRep eta S.u1 S.z0).val+S.cubicTheta h 2=0:=by
      apply h.betaLin_injective
      change T.betaLin ((h.secondRep eta S.u1 S.z0).val+(h.secondRep eta S.u2 S.z1).val)=T.betaLin 0
      rw [map_add,map_zero,h.beta_secondRep,h.beta_secondRep]
      exact S.relation1
    exact eq_neg_iff_add_eq_zero.mpr he
  · simp [cubicTheta]

theorem cubicTheta_span (S:CriticalSecondData T eta) (h:T.BrentExact):
    Submodule.span K (Set.range (S.cubicTheta h))=h.secondMatrixSpace eta := by
  let N:=Submodule.span K (Set.range (S.cubicTheta h))
  have hN (j:Fin 4):S.cubicTheta h j∈N:=Submodule.subset_span ⟨j,rfl⟩
  have hr:=S.cubicTheta_relation h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨(S.u0,S.z1),rfl⟩
    · exact Submodule.subset_span ⟨(S.u1,S.z1),rfl⟩
    · exact Submodule.subset_span ⟨(S.u2,S.z1),rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨(S.u2,S.z0),rfl⟩)
  · rw [←h.secondWordPairMatrix_range eta S.z0 S.z1 S.zspan]
    rintro w ⟨⟨u,v⟩,rfl⟩
    change (h.secondRepInput eta S.z0 u).val+(h.secondRepInput eta S.z1 v).val∈N
    apply N.add_mem
    · obtain ⟨a,b,c,rfl⟩:=S.uspan u
      rw [map_add,map_add,map_smul,map_smul,map_smul]
      change a•(h.secondRep eta S.u0 S.z0).val+b•(h.secondRep eta S.u1 S.z0).val+
        c•(h.secondRep eta S.u2 S.z0).val∈N
      rw [hr.1,hr.2.1,hr.2.2]
      exact N.add_mem (N.add_mem (N.smul_mem _ (N.neg_mem (hN 1))) (N.smul_mem _ (N.neg_mem (hN 2))))
        (N.smul_mem _ (N.neg_mem (hN 3)))
    · obtain ⟨a,b,c,rfl⟩:=S.uspan v
      rw [map_add,map_add,map_smul,map_smul,map_smul]
      change a•S.cubicTheta h 0+b•S.cubicTheta h 1+c•S.cubicTheta h 2∈N
      exact N.add_mem (N.add_mem (N.smul_mem _ (hN 0)) (N.smul_mem _ (hN 1))) (N.smul_mem _ (hN 2))

theorem cubicTheta_pairs_independent (S:CriticalSecondData T eta) (h:T.BrentExact)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4)
    (theta0 theta1:Fin 3→K)
    (hTheta:∀ x:Fin 3→K,∃ a b c:K,x=a•eta+b•theta0+c•theta1):
    LinearIndependent K (fun j=>( (S.cubicTheta h j).mulVec theta0,
      (S.cubicTheta h j).mulVec theta1 )) := by
  let N:=h.secondMatrixSpace eta
  let f:Matrix (Fin 3) (Fin 3) K→ₗ[K]((Fin 3→K)×(Fin 3→K)):=pairEval theta0 theta1
  let g:=f.comp N.subtype
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro B hB
    apply Subtype.ext
    have heta : B.val.mulVec eta=0 := h.secondMatrixSpace_le_ker eta B.property
    exact pairEval_eq_zero_of_basis eta theta0 theta1 hTheta B.val heta hB
  have hr : g.range=N.map f := by
    change (f.comp N.subtype).range=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hN:Module.finrank K N=4:=(h.finrank_secondMatrixSpace eta).trans hq
  have hd:Module.finrank K (N.map f)=4:=by
    rw [←hr,LinearMap.finrank_range_of_inj hi,hN]
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Fintype.card_fin]
  change 4=Module.finrank K (Submodule.span K (Set.range (f ∘ S.cubicTheta h)))
  have heq:Set.range (f ∘ S.cubicTheta h)=f '' Set.range (S.cubicTheta h):=by
    ext x; constructor
    · rintro ⟨j,rfl⟩;exact ⟨_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
  rw [heq,←Submodule.map_span,S.cubicTheta_span]
  exact hd.symm

noncomputable def windowSpace (S:CriticalSecondData T eta) (h:T.BrentExact):Submodule K (((Fin 3→K)×(Fin 3→K))):=
  (h.secondResponseSpace eta).map (dualPairEval S.z1 (-S.z0))

theorem windowSpace_dim (S:CriticalSecondData T eta) (h:T.BrentExact) :
    Module.finrank K (S.windowSpace h)=Module.finrank K (h.secondResponseSpace eta) :=
  by
    have hs (z:T.secondZ eta):∃ a b:K,z=a•S.z1+b•(-S.z0):=by
      obtain ⟨a,b,rfl⟩:=S.zspan z
      refine ⟨b,-a,?_⟩
      simp [smul_neg,neg_smul,add_comm]
    exact (Submodule.equivMapOfInjective _ (dualPairEval_injective S.z1 (-S.z0) hs) _).finrank_eq.symm

theorem cubicTheta_windows (S:CriticalSecondData T eta) (h:T.BrentExact)
    (theta:Fin 3→K) (j:Fin 3) :
    ((S.cubicTheta h j.castSucc).mulVec theta,(S.cubicTheta h j.succ).mulVec theta)∈S.windowSpace h := by
  have hr:=S.cubicTheta_relation h
  have hw (u:Fin 3→K):h.secondResponse eta u theta∈h.secondResponseSpace eta:=Submodule.subset_span ⟨(u,theta),rfl⟩
  have hgood (u:Fin 3→K):
      ((h.secondRep eta u S.z1).val.mulVec theta,-(h.secondRep eta u S.z0).val.mulVec theta)∈S.windowSpace h:=by
    refine ⟨h.secondResponse eta u theta,hw u,?_⟩
    apply Prod.ext
    · rfl
    · change h.secondResponse eta u theta (-S.z0)=_
      rw [map_neg]
      rfl
  fin_cases j
  · have hh:=hgood S.u0
    rw [hr.1,Matrix.neg_mulVec,neg_neg] at hh
    exact hh
  · have hh:=hgood S.u1
    rw [hr.2.1,Matrix.neg_mulVec,neg_neg] at hh
    exact hh
  · have hh:=hgood S.u2
    rw [hr.2.2,Matrix.neg_mulVec,neg_neg] at hh
    exact hh

theorem critical_response_aggregate_two (S:CriticalSecondData T eta) (h:T.BrentExact)
    (heta:eta≠0)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4)
    (hl:Module.finrank K (h.secondResponseSpace eta)≤3) :
    ∃ H:Submodule K (Fin 3→K),Module.finrank K H=2 ∧
      ∀ r∈h.secondResponseSpace eta,∀ z:T.secondZ eta,r z∈H := by
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let R:=S.windowSpace h
  let a:Fin 4→Fin 3→K:=fun j=>(S.cubicTheta h j).mulVec theta0
  let b:Fin 4→Fin 3→K:=fun j=>(S.cubicTheta h j).mulVec theta1
  have hI:=S.cubicTheta_pairs_independent h hq theta0 theta1 hTheta
  have ha:=S.cubicTheta_windows h theta0
  have hb:=S.cubicTheta_windows h theta1
  have hR:Module.finrank K R≤3:=(S.windowSpace_dim h).trans_le hl
  obtain ⟨hA,hB⟩:=critical_window_endpoints_ge_two R a b ha hb hI
  let A:R→ₗ[K](Fin 3→K):=(LinearMap.fst K _ _).comp R.subtype
  let B:R→ₗ[K](Fin 3→K):=(LinearMap.snd K _ _).comp R.subtype
  let H:=A.range⊔B.range
  have hH:Module.finrank K H≤2:=critical_window_aggregate_le_two R
    (by simp [Module.finrank_fintype_fun_eq_card]) hR a b ha hb hI hA hB
  change 2≤Module.finrank K A.range at hA
  have hH2:=Submodule.finrank_mono (show A.range≤H from le_sup_left)
  refine ⟨H,by omega,fun r hr z=>?_⟩
  have hw:(r S.z1,-r S.z0)∈R:=⟨r,hr,by change (r S.z1,r (-S.z0))=_;rw [map_neg]⟩
  have h0:r S.z1∈H:=(show A.range≤H from le_sup_left) ⟨⟨_,hw⟩,rfl⟩
  have h1:-r S.z0∈H:=(show B.range≤H from le_sup_right) ⟨⟨_,hw⟩,rfl⟩
  have h1':r S.z0∈H:=by simpa using H.neg_mem h1
  obtain ⟨c,d,rfl⟩:=S.zspan z
  rw [map_add,map_smul,map_smul]
  exact H.add_mem (H.smul_mem _ h1') (H.smul_mem _ h0)

#print axioms cubicTheta_span
#print axioms cubicTheta_pairs_independent
#print axioms cubicTheta_windows
#print axioms critical_response_aggregate_two
end CriticalSecondData
end M3Foundation
