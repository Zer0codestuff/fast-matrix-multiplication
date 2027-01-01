import RelationProjectionBound
import ChainPairRank
import SmallQuadricNet
/-! Transfer the abstract two-relation chain rank to native input
coordinates via three reciprocal linear probes. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native
variable {K:Type*} [Field K]

theorem responseRelationRow_three (L:Submodule K ((Fin 3→K)×(Fin 3→K)))
    (u v a b c:Fin 3→K) (w y z:L) :
    responseRelationRow L u v (fun p=>a p•w+b p•y+c p•z) =
      dotProduct v a•w.val.1+dotProduct v b•y.val.1+dotProduct v c•z.val.1-
        (dotProduct u a•w.val.2+dotProduct u b•y.val.2+dotProduct u c•z.val.2) := by
  funext j
  change (∑ p:Fin 3,(v p*(a p*w.val.1 j+b p*y.val.1 j+c p*z.val.1 j)-
       u p*(a p*w.val.2 j+b p*y.val.2 j+c p*z.val.2 j)))=_
  simp only [dotProduct,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem two_relation_abstract_chain_le
    (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (H:Submodule K (Fin 3→K))
    (u0 u1 u2:Fin 3→K) (hU:LinearIndependent K (![u0,u1,u2]:Fin 3→Fin 3→K)) :
    Module.finrank K (chainPair (H.mkQ.comp (rowPairFirst L)) (H.mkQ.comp (rowPairSecond L))).range≤
      Module.finrank K (((H.mkQ.comp (responseRelationRow L u0 u1)).prod
      (H.mkQ.comp (responseRelationRow L u1 u2))).range) := by
  obtain ⟨f,hf⟩:=linear_interpolate (Y:=K) hU (![1,0,0]:Fin 3→K)
  obtain ⟨g,hg⟩:=linear_interpolate (Y:=K) hU (![0,1,0]:Fin 3→K)
  obtain ⟨k,hk⟩:=linear_interpolate (Y:=K) hU (![0,0,1]:Fin 3→K)
  obtain ⟨a,ha⟩:=dotLin_surjective f
  obtain ⟨b,hb⟩:=dotLin_surjective g
  obtain ⟨c,hc⟩:=dotLin_surjective k
  have ha0:dotProduct u0 a=1:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u0).trans (hf 0)
  have ha1:dotProduct u1 a=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u1).trans (hf 1)
  have ha2:dotProduct u2 a=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u2).trans (hf 2)
  have hb0:dotProduct u0 b=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u0).trans (hg 0)
  have hb1:dotProduct u1 b=1:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u1).trans (hg 1)
  have hb2:dotProduct u2 b=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u2).trans (hg 2)
  have hc0:dotProduct u0 c=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hc u0).trans (hk 0)
  have hc1:dotProduct u1 c=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hc u1).trans (hk 1)
  have hc2:dotProduct u2 c=1:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hc u2).trans (hk 2)
  apply Submodule.finrank_mono
  rintro w ⟨x,rfl⟩
  refine ⟨fun p=>a p•x 0+b p•x 1+c p•x 2,?_⟩
  apply Prod.ext
  · change H.mkQ (responseRelationRow L u0 u1 (fun p=>a p•x 0+b p•x 1+c p•x 2))=
      H.mkQ (x 1).val.1-H.mkQ (x 0).val.2
    rw [responseRelationRow_three,ha1,hb1,hc1,ha0,hb0,hc0]
    simp
  · change H.mkQ (responseRelationRow L u1 u2 (fun p=>a p•x 0+b p•x 1+c p•x 2))=
      H.mkQ (x 2).val.1-H.mkQ (x 1).val.2
    rw [responseRelationRow_three,ha2,hb2,hc2,ha1,hb1,hc1]
    simp

theorem small_chain_common_line
    (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (hL:Module.finrank K L=2)
    (H:Submodule K (Fin 3→K)) (hH:H=⊥)
    (hc:Module.finrank K (chainPair (H.mkQ.comp (rowPairFirst L)) (H.mkQ.comp (rowPairSecond L))).range≤3) :
    ∃ c:Fin 3→K,c≠0∧∀ x∈L,x.1∈K∙c∧x.2∈K∙c := by
  let A:=H.mkQ.comp (rowPairFirst L)
  let B:=H.mkQ.comp (rowPairSecond L)
  change Module.finrank K (chainPair A B).range≤3 at hc
  have ha:=chainPair_rank_ge_first A B
  have hb:=chainPair_rank_ge_second A B
  have ha' := Submodule.finrank_mono (show A.range≤A.range⊔B.range from le_sup_left)
  have hb' := Submodule.finrank_mono (show B.range≤A.range⊔B.range from le_sup_right)
  have ha1:Module.finrank K A.range≤1:=by omega
  have hb1:Module.finrank K B.range≤1:=by omega
  have hK:Disjoint A.ker B.ker:=by
    apply Submodule.disjoint_def.mpr
    intro x hA hB
    apply Subtype.ext
    apply Prod.ext
    · have he:(x.val.1)∈H:=(Submodule.Quotient.mk_eq_zero H).mp (show H.mkQ x.val.1=0 from hA)
      rwa [hH,Submodule.mem_bot] at he
    · have he:(x.val.2)∈H:=(Submodule.Quotient.mk_eq_zero H).mp (show H.mkQ x.val.2=0 from hB)
      rwa [hH,Submodule.mem_bot] at he
  have hr:Module.finrank K (A.range⊔B.range:Submodule K ((Fin 3→K)⧸H))≤1:=by
    by_contra! hbad
    have hdim:=Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
    have ha2:Module.finrank K A.range=1:=by omega
    have hb2:Module.finrank K B.range=1:=by omega
    have hInf:(A.range⊓B.range:Submodule K _) = ⊥:=Submodule.finrank_eq_zero.mp (by omega)
    have hdis:Disjoint A.range B.range:=by
      apply Submodule.disjoint_def.mpr
      intro x ha hb
      have hh:x∈A.range⊓B.range:=⟨ha,hb⟩
      rwa [hInf,Submodule.mem_bot] at hh
    have hh:=chainPair_distinct_lines_rank4 A B hL ha2 hb2 hdis hK
    omega
  let D:Submodule K (Fin 3→K):=(A.range⊔B.range).comap H.mkQ
  have hD:Module.finrank K D≤1:=by
    have hd:=finrank_preimage_bound H.mkQ (A.range⊔B.range)
    rw [Submodule.ker_mkQ] at hd
    have hHd:Module.finrank K H=0:=by rw [hH,finrank_bot]
    exact hd.trans (by omega)
  have hD0:D≠⊥:=by
    intro hz
    have hl0:L=⊥:=by
      apply (Submodule.eq_bot_iff L).mpr
      intro x hx
      apply Prod.ext
      · have he:x.1∈D:=(show A.range≤A.range⊔B.range from le_sup_left) (show H.mkQ x.1∈A.range from ⟨⟨x,hx⟩,rfl⟩)
        rwa [hz,Submodule.mem_bot] at he
      · have he:x.2∈D:=(show B.range≤A.range⊔B.range from le_sup_right) (show H.mkQ x.2∈B.range from ⟨⟨x,hx⟩,rfl⟩)
        rwa [hz,Submodule.mem_bot] at he
    rw [hl0,finrank_bot] at hL
    omega
  obtain ⟨c,hcD,hc0⟩:=(Submodule.ne_bot_iff D).mp hD0
  have he:K∙c=D:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hcD) (by rwa [finrank_span_singleton hc0])
  refine ⟨c,hc0,fun x hx=>?_⟩
  rw [he]
  exact ⟨(show A.range≤A.range⊔B.range from le_sup_left) (show H.mkQ x.1∈A.range from ⟨⟨x,hx⟩,rfl⟩),
    (show B.range≤A.range⊔B.range from le_sup_right) (show H.mkQ x.2∈B.range from ⟨⟨x,hx⟩,rfl⟩)⟩

#print axioms two_relation_abstract_chain_le
#print axioms small_chain_common_line
end M3Foundation
