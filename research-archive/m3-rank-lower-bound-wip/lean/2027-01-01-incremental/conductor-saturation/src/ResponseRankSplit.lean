import RelationChainBridge
import ProjectedRowDyads
/-! Quotienting the cancellation rows by the common physical normal
kills the row-pair lift. Its projected dyad rank and the surviving
two-relation rank can therefore be credited independently. -/
namespace M3Foundation
open Module M3Native M3Conductor
variable {K X Y Z:Type*} [Field K]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
  [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem rank_split_ker_le (f:X→ₗ[K]Y) (g:X→ₗ[K]Z) (hfg:f.ker≤g.ker):
    Module.finrank K (f.comp g.ker.subtype).range+Module.finrank K g.range≤Module.finrank K f.range := by
  let F:=f.comp g.ker.subtype
  have hm:F.ker.map g.ker.subtype=f.ker:=by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact hy
    · intro x hx
      exact ⟨⟨x,hfg hx⟩,hx,rfl⟩
  have he:= (Submodule.equivMapOfInjective g.ker.subtype Subtype.val_injective F.ker).finrank_eq
  rw [hm] at he
  have hf:=LinearMap.finrank_range_add_finrank_ker f
  have hg:=LinearMap.finrank_range_add_finrank_ker g
  have hF:=LinearMap.finrank_range_add_finrank_ker F
  change Module.finrank K F.range+Module.finrank K g.range≤Module.finrank K f.range
  omega

variable {I:Type*} [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem MatrixTape.BrentExact.projectedRowPair_plus_chain_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (u0 u1 u2:Fin 3→K) (hU:LinearIndependent K (![u0,u1,u2]:Fin 3→Fin 3→K))
    (hrel0:T.maskLin eta u0*z0.val+T.maskLin eta u1*z1.val=0)
    (hrel1:T.maskLin eta u1*z0.val+T.maskLin eta u2*z1.val=0)
    (c:Fin 3→K)
    (hc0:(c,0)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hc1:(0,c)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (J:Submodule K (Fin 3→K)) (hcJ:c∈J)
    (hK:etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta≤J):
    let L:=responseAnnSpace (h.secondResponseSpace eta) z0 z1
    Module.finrank K (pairBankSpan (projectedRowPair T eta z0 z1 c))+
    Module.finrank K (chainPair (J.mkQ.comp (rowPairFirst L)) (J.mkQ.comp (rowPairSecond L))).range≤
      Module.finrank K (h.responseSurplusMap eta z0 z1).range:=by
  let L:=responseAnnSpace (h.secondResponseSpace eta) z0 z1
  let F:=h.responseSurplusMap eta z0 z1
  let G:=(J.mkQ.comp (responseRelationRow L u0 u1)).prod
    (J.mkQ.comp (responseRelationRow L u1 u2))
  have hk:F.ker≤G.ker:=by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · exact (Submodule.Quotient.mk_eq_zero J).mpr (hK (h.response_relation_cancel eta z0 z1 hZ u0 u1 hrel0 x hx))
    · exact (Submodule.Quotient.mk_eq_zero J).mpr (hK (h.response_relation_cancel eta z0 z1 hZ u1 u2 hrel1 x hx))
  have hsplit:=rank_split_ker_le F G hk
  let d:=projectedRowPair T eta z0 z1 c
  have hd:(pairBankEval d).range≤(F.comp G.ker.subtype).range:=by
    rintro y ⟨x,rfl⟩
    let a:=rowPairLift L c hc0 hc1 x
    have ha:a∈G.ker:=by
      apply LinearMap.mem_ker.mpr
      apply Prod.ext
      · change J.mkQ (responseRelationRow L u0 u1 a)=0
        rw [relationRow_lift]
        exact (Submodule.Quotient.mk_eq_zero J).mpr (J.smul_mem _ hcJ)
      · change J.mkQ (responseRelationRow L u1 u2 a)=0
        rw [relationRow_lift]
        exact (Submodule.Quotient.mk_eq_zero J).mpr (J.smul_mem _ hcJ)
    exact ⟨⟨a,ha⟩,h.projectedRowPair_eval_surplus eta z0 z1 c hc0 hc1 x⟩
  have hdd:=Submodule.finrank_mono hd
  rw [pairBankEval_rank] at hdd
  have hchain:=two_relation_abstract_chain_le L J u0 u1 u2 hU
  change Module.finrank K (chainPair (J.mkQ.comp (rowPairFirst L)) (J.mkQ.comp (rowPairSecond L))).range≤
    Module.finrank K G.range at hchain
  change Module.finrank K (pairBankSpan d)+
    Module.finrank K (chainPair (J.mkQ.comp (rowPairFirst L)) (J.mkQ.comp (rowPairSecond L))).range≤Module.finrank K F.range
  omega

theorem chain_rank_three_of_independent_mod
    (L:Submodule K (RowPair3 K)) (C:Submodule K (Fin 3→K)) (q:L)
    (hi:LinearIndependent K (![C.mkQ q.val.1,C.mkQ q.val.2]:Fin 2→(Fin 3→K)⧸C)) :
    3≤Module.finrank K (chainPair (C.mkQ.comp (rowPairFirst L)) (C.mkQ.comp (rowPairSecond L))).range := by
  let A:=C.mkQ.comp (rowPairFirst L)
  let B:=C.mkQ.comp (rowPairSecond L)
  have he:Submodule.span K (Set.range (![A q,B q]:Fin 2→(Fin 3→K)⧸C))≤A.range⊔B.range:=by
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    fin_cases j
    · exact (show A.range≤A.range⊔B.range from le_sup_left) ⟨q,rfl⟩
    · exact (show B.range≤A.range⊔B.range from le_sup_right) ⟨q,rfl⟩
  have hS:=Submodule.finrank_mono he
  change LinearIndependent K (![A q,B q]:Fin 2→(Fin 3→K)⧸C) at hi
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hS
  have hA0:A q≠0:=hi.ne_zero 0
  have hA:=Submodule.finrank_mono
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show A q∈A.range from ⟨_,rfl⟩))
  rw [finrank_span_singleton hA0] at hA
  have h:=chainPair_rank_ge_first A B
  change 3≤Module.finrank K (chainPair A B).range
  exact by omega

theorem chain_rank_two_of_nonzero_mod
    (L:Submodule K (RowPair3 K)) (C:Submodule K (Fin 3→K)) (q:L)
    (hi:C.mkQ q.val.1≠0∨C.mkQ q.val.2≠0):
    2≤Module.finrank K (chainPair (C.mkQ.comp (rowPairFirst L)) (C.mkQ.comp (rowPairSecond L))).range := by
  let A:=C.mkQ.comp (rowPairFirst L)
  let B:=C.mkQ.comp (rowPairSecond L)
  change 2≤Module.finrank K (chainPair A B).range
  rcases hi with hA|hB
  · have hA':A q≠0:=hA
    have ha:=Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show A q∈A.range from ⟨_,rfl⟩))
    rw [finrank_span_singleton hA'] at ha
    have hs:=Submodule.finrank_mono (show A.range≤A.range⊔B.range from le_sup_left)
    have h:=chainPair_rank_ge_first A B
    omega
  · have hB':B q≠0:=hB
    have hb:=Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show B q∈B.range from ⟨_,rfl⟩))
    rw [finrank_span_singleton hB'] at hb
    have hs:=Submodule.finrank_mono (show B.range≤A.range⊔B.range from le_sup_right)
    have h:=chainPair_rank_ge_second A B
    omega

theorem independent_pair_nonzero_mod_sup
    (C H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤1)
    (a b:Fin 3→K)
    (hi:LinearIndependent K (![C.mkQ a,C.mkQ b]:Fin 2→(Fin 3→K)⧸C)) :
    (C⊔H:Submodule K (Fin 3→K)).mkQ a≠0∨(C⊔H:Submodule K (Fin 3→K)).mkQ b≠0:=by
  by_contra! hh
  have ha:a∈C⊔H:=(Submodule.Quotient.mk_eq_zero _).mp hh.1
  have hb:b∈C⊔H:=(Submodule.Quotient.mk_eq_zero _).mp hh.2
  have hmap (x:Fin 3→K) (hx:x∈C⊔H):C.mkQ x∈H.map C.mkQ:=by
    obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
    have h0:C.mkQ a=0:=(Submodule.Quotient.mk_eq_zero C).mpr ha
    rw [map_add,h0,zero_add]
    exact ⟨b,hb,rfl⟩
  have he:Submodule.span K (Set.range (![C.mkQ a,C.mkQ b]:Fin 2→(Fin 3→K)⧸C))≤H.map C.mkQ:=by
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    fin_cases j
    · exact hmap a ha
    · exact hmap b hb
  have hd:=Submodule.finrank_mono he
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hd
  have hm:=Submodule.finrank_map_le C.mkQ H
  omega

#print axioms rank_split_ker_le
#print axioms MatrixTape.BrentExact.projectedRowPair_plus_chain_budget
#print axioms chain_rank_three_of_independent_mod
#print axioms independent_pair_nonzero_mod_sup
end M3Foundation
