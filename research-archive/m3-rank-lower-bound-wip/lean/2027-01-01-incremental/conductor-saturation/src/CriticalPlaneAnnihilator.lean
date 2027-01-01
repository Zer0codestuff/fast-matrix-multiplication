import PlaneAnnPureQuotient
import ThreeDimPairRankOne
/-! If the critical native response aggregate is a plane, every
nonzero conductor direction evaluates onto that plane. Therefore its
two-row annihilator modulo the common physical normal has no rank-one
vector; the elementary eigenvector lemma forces a one-dimensional
quotient. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Fintype I]
  [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem critical_plane_row_ann_structure
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (hR:Module.finrank K R≤3)
    (z0 z1:Z) (hZ:∀ z:Z,∃ a b:K,z=a•z0+b•z1)
    (hZi:∀ a b:K,(a≠0∨b≠0)→a•z0+b•z1≠0)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (he:∀ z:Z,z≠0→R.map (fixedResponseEval z)=H) :
    let L:=responseAnnSpace R z0 z1
    ∃ c:Fin 3→K, c≠0∧(c,0)∈L∧(0,c)∈L∧Module.finrank K R=3∧
      ∃ q:L,LinearIndependent K (![(K∙c).mkQ q.val.1,(K∙c).mkQ q.val.2]:Fin 2→(Fin 3→K)⧸(K∙c)) := by
  classical
  let L:=responseAnnSpace R z0 z1
  obtain ⟨c,hc0,hC⟩:=laneAnnihilator_plane_line H hH
  let C:Submodule K (Fin 3→K):=K∙c
  have hCd:Module.finrank K C=1:=finrank_span_singleton hc0
  have hCe:C=laneAnnihilator H:=hC
  have hz0:z0≠0:=by simpa using hZi 1 0 (Or.inl one_ne_zero)
  have hz1:z1≠0:=by simpa using hZi 0 1 (Or.inr one_ne_zero)
  have hc:C.prod C≤L:=by
    rw [hCe]
    exact planeAnn_mem_responseAnn R z0 z1 hz0 hz1 H he
  let f:L→ₗ[K](((Fin 3→K)⧸C)×((Fin 3→K)⧸C)):=
    (C.mkQ.comp (rowPairFirst L)).prod (C.mkQ.comp (rowPairSecond L))
  have hY:Module.finrank K ((Fin 3→K)⧸C)=2:=by
    have hd:=Submodule.finrank_quotient_add_finrank C
    rw [hCd,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    omega
  have hpure (x:f.range):x.val≠0→
      ¬ (x.val.1=0∨∃ a:K,x.val.2=a•x.val.1):=by
    intro hx0 hx
    obtain ⟨q,hq⟩:=x.property
    change (C.mkQ q.val.1,C.mkQ q.val.2)=x.val at hq
    have hnon:(C.mkQ q.val.1,C.mkQ q.val.2)≠0:=fun hz=>hx0 (hq.symm.trans hz)
    have hn:=planeAnn_quotient_no_rankone R z0 z1 hZi H C hCe he q hnon
    have hq0:C.mkQ q.val.1=x.val.1:=congrArg Prod.fst hq
    have hq1:C.mkQ q.val.2=x.val.2:=congrArg Prod.snd hq
    rw [hq0,hq1] at hn
    exact hn hx
  have hf:Module.finrank K f.range≤1:=by
    by_contra! hbad
    obtain ⟨x,hx,hx0,hpurex⟩:=fullDim_pair_space_has_rankone f.range (by omega) (by omega)
    exact hpure ⟨x,hx⟩ hx0 hpurex
  have hL:=responseAnnSpace_dim R z0 z1 hZ
  change Module.finrank K L+Module.finrank K R=6 at hL
  have hker:Module.finrank K f.ker≤2:=by
    let N:=f.ker.map L.subtype
    have hN:N≤C.prod C:=by
      rintro x ⟨q,hq,rfl⟩
      have he:f q=0:=hq
      exact ⟨(Submodule.Quotient.mk_eq_zero C).mp (congrArg Prod.fst he),
        (Submodule.Quotient.mk_eq_zero C).mp (congrArg Prod.snd he)⟩
    have hh:=Submodule.finrank_mono hN
    rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,hCd] at hh
    exact ((Submodule.equivMapOfInjective _ Subtype.val_injective f.ker).finrank_eq).trans_le hh
  have hfd:=LinearMap.finrank_range_add_finrank_ker f
  have hR3:Module.finrank K R=3:=by omega
  have hf1:Module.finrank K f.range=1:=by omega
  have hf0:f.range≠⊥:=by intro he;rw [he,finrank_bot] at hf1;omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hf0
  obtain ⟨q,hq⟩:=hx
  have hno:=hpure ⟨x,⟨q,hq⟩⟩ hx0
  refine ⟨c,hc0,hc ⟨Submodule.mem_span_singleton_self _,Submodule.zero_mem _⟩,
    hc ⟨Submodule.zero_mem _,Submodule.mem_span_singleton_self _⟩,hR3,q,?_⟩
  change LinearIndependent K (![C.mkQ q.val.1,C.mkQ q.val.2]:Fin 2→(Fin 3→K)⧸C)
  have hq0:C.mkQ q.val.1=x.1:=congrArg Prod.fst hq
  have hq1:C.mkQ q.val.2=x.2:=congrArg Prod.snd hq
  have hx1:x.1≠0:=fun he=>hno (Or.inl he)
  apply (LinearIndependent.pair_iff' (show C.mkQ q.val.1≠0 from fun he=>hx1 (hq0.symm.trans he))).mpr
  intro a ha
  apply hno
  right
  refine ⟨a,?_⟩
  rw [←hq0,←hq1]
  exact ha.symm

#print axioms critical_plane_row_ann_structure
end M3Foundation
