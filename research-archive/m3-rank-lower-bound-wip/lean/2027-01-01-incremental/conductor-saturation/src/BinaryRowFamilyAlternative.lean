import RankTwoImageFamily
/-! Pairwise image dimension ≤3 for a family of 3-row maps:
either its entire image spans at most three dimensions, or a fixed
physical two-plane maps into a fixed one-line (possibly zero).
Rank-one exceptional directions need no genericity argument. -/
namespace M3Foundation
open Module
variable {K V S Y:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem rankOne_family_alternative (A:V→ₗ[K](S→ₗ[K]Y)) (hS:Module.finrank K S=3)
    (hA:∀ u,Module.finrank K (A u).range≤1):
    (∃ H:Submodule K Y,Module.finrank K H≤1 ∧ ∀ u,(A u).range≤H) ∨
    (∃ E:Submodule K S,Module.finrank K E=2 ∧ ∀ u,E≤(A u).ker) := by
  classical
  by_cases h0:∀ u,(A u).range=⊥
  · exact Or.inl ⟨⊥,by simp,fun u=>by rw [h0 u]⟩
  push_neg at h0
  obtain ⟨u0,hu0⟩:=h0
  let H:=(A u0).range
  have hH:Module.finrank K H=1:=by
    change Module.finrank K (A u0).range=1
    have hh:=hA u0
    by_contra hn
    exact hu0 (Submodule.finrank_eq_zero.mp (by omega))
  by_cases hgood:∀ u,(A u).range≤H
  · exact Or.inl ⟨H,hH.le,hgood⟩
  push_neg at hgood
  obtain ⟨v,hv⟩:=hgood
  have hv1:Module.finrank K (A v).range=1:=by
    have hh:=hA v
    by_contra hn
    have hbot:(A v).range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
    exact hv (by rw [hbot];exact bot_le)
  have heq:(A u0).ker=(A v).ker:=rankOne_distinct_kernel_eq _ _ hH hv1
    (fun he=>hv he.symm.le) (by rw [←map_add];exact hA _)
  let E:=(A u0).ker
  have hE:Module.finrank K E=2:=by
    have hd:=LinearMap.finrank_range_add_finrank_ker (A u0)
    change Module.finrank K H+Module.finrank K E=Module.finrank K S at hd
    omega
  refine Or.inr ⟨E,hE,fun w=>?_⟩
  by_cases hw:(A w).range=⊥
  · apply (show E≤⊤ from le_top).trans
    intro x hx
    have hh:A w x∈(A w).range:=⟨_,rfl⟩
    rwa [hw,Submodule.mem_bot] at hh
  have hw1:Module.finrank K (A w).range=1:=by
    have hh:=hA w
    by_contra hn
    exact hw (Submodule.finrank_eq_zero.mp (by omega))
  by_cases he:(A w).range=H
  · have hh:(A v).range≠(A w).range:=by rw [he];exact fun he=>hv he.le
    have hk:=rankOne_distinct_kernel_eq _ _ hv1 hw1 hh (by rw [←map_add];exact hA _)
    change (A u0).ker≤_
    rw [heq,hk]
  · have hk:=rankOne_distinct_kernel_eq _ _ hH hw1 (fun h=>he h.symm) (by rw [←map_add];exact hA _)
    exact hk.le

theorem rank_two_family_common_space_transfer
    (A:V→ₗ[K](S→ₗ[K]Y))
    (hmax:∀ u,Module.finrank K (A u).range≤2)
    (u0:V) (hu0:Module.finrank K (A u0).range=2)
    (H:Submodule K Y) (hH:∀ u,Module.finrank K (A u).range=2→(A u).range≤H) :
    ∀ u,(A u).range≤H:=by
  intro u
  by_cases hu:Module.finrank K (A u).range=2
  · exact hH u hu
  by_contra hn
  let L:=(A u).range
  have hL:Module.finrank K L=1:=by
    change Module.finrank K (A u).range=1
    have hh:=hmax u
    by_contra hn'
    apply hn
    change L≤H
    have hbot:L=⊥:=Submodule.finrank_eq_zero.mp (by change Module.finrank K (A u).range=0;omega)
    rw [hbot]
    exact bot_le
  have hdis:Disjoint (A u0).range L:=by
    have hh:Module.finrank K ((A u0).range⊓L:Submodule K Y)≤1:=
      (Submodule.finrank_mono inf_le_right).trans hL.le
    by_contra hn'
    have hpos:((A u0).range⊓L:Submodule K Y)≠⊥:=by
      intro he
      exact hn' (disjoint_iff.mpr he)
    have h1:Module.finrank K ((A u0).range⊓L:Submodule K Y)=1:=by
      by_contra hn''
      exact hpos (Submodule.finrank_eq_zero.mp (by omega))
    have he:((A u0).range⊓L:Submodule K Y)=L:=Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    apply hn
    change L≤H
    rw [←he]
    exact inf_le_left.trans (hH u0 hu0)
  let f:=L.mkQ.comp (A u0).range.subtype
  have hf:Function.Injective f:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff f.ker).mpr (fun x hx=>by
    apply Subtype.ext
    have hxL:x.val∈L:=(Submodule.Quotient.mk_eq_zero L).mp hx
    exact Submodule.disjoint_def.mp hdis _ x.property hxL))
  have hd:Module.finrank K f.range=2:=(LinearMap.finrank_range_of_inj hf).trans hu0
  have he:f.range=(L.mkQ.comp (A (u0+u))).range:=by
    have hA:L.mkQ.comp (A (u0+u))=L.mkQ.comp (A u0):=by
      apply LinearMap.ext
      intro x
      change L.mkQ (A (u0+u) x)=L.mkQ (A u0 x)
      rw [map_add,LinearMap.add_apply,map_add]
      have h0:L.mkQ (A u x)=0:=(Submodule.Quotient.mk_eq_zero L).mpr ⟨_,rfl⟩
      rw [h0,add_zero]
    rw [hA,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype]
  have h2:Module.finrank K (A (u0+u)).range=2:=by
    have hh:=Submodule.finrank_map_le L.mkQ (A (u0+u)).range
    rw [←LinearMap.range_comp,←he,hd] at hh
    exact le_antisymm (hmax _) hh
  apply hn
  rintro x ⟨y,rfl⟩
  have hm:=H.sub_mem (hH _ h2 (show A (u0+u) y∈(A (u0+u)).range from ⟨_,rfl⟩))
      (hH _ hu0 (show A u0 y∈(A u0).range from ⟨_,rfl⟩))
  simpa [map_add] using hm

theorem binary_row_family_alternative (A:V→ₗ[K](S→ₗ[K]Y)) (hS:Module.finrank K S=3)
    (hpair:∀ u v,Module.finrank K ((A u).range⊔(A v).range:Submodule K Y)≤3):
    (∃ H:Submodule K Y,Module.finrank K H≤3 ∧ ∀ u,(A u).range≤H) ∨
    (∃ E:Submodule K S,Module.finrank K E=2∧∃ L:Submodule K Y,Module.finrank K L≤1∧∀ u x,x∈E→A u x∈L):=by
  classical
  have h3 (u:V):Module.finrank K (A u).range≤3:=by have hh:=hpair u u;rwa [sup_idem] at hh
  by_cases hp:∃ u,Module.finrank K (A u).range=3
  · obtain ⟨u,hu⟩:=hp
    refine Or.inl ⟨(A u).range,hu.le,fun v=>?_⟩
    have he:(A u).range=(A u).range⊔(A v).range :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (by have hh:=hpair u v;omega)
    rw [he]
    exact le_sup_right
  have h2 (u:V):Module.finrank K (A u).range≤2:=by
    by_contra hn;exact hp ⟨u,by have hh:=h3 u;omega⟩
  by_cases h0:∀ u,Module.finrank K (A u).range≤1
  · rcases rankOne_family_alternative A hS h0 with ⟨H,hH,hAll⟩|⟨E,hE,hAll⟩
    · exact Or.inl ⟨H,by omega,hAll⟩
    · exact Or.inr ⟨E,hE,⊥,by simp,fun u x hx=>hAll u hx⟩
  push_neg at h0
  obtain ⟨u0,hu0⟩:=h0
  let J:={u:V//Module.finrank K (A u).range=2}
  have hu02:Module.finrank K (A u0).range=2:=by have hh:=h2 u0;omega
  rcases pairwise_plane_clique (fun u:J=>(A u.val).range) (fun u=>u.property) (fun u v=>hpair u.val v.val)
    with ⟨H,hH,hAll⟩|⟨L,hL,hcommon⟩
  · exact Or.inl ⟨H,hH,rank_two_family_common_space_transfer A h2 u0 hu02 H (fun u hu=>hAll ⟨u,hu⟩)⟩
  · let Q:V→ₗ[K](S→ₗ[K](Y⧸L)):={
      toFun u:=L.mkQ.comp (A u)
      map_add' u v:=by ext x;change L.mkQ (A (u+v) x)=_;rw [map_add];simp
      map_smul' c u:=by ext x;change L.mkQ (A (c•u) x)=_;rw [map_smul];simp }
    have hQ (u:V):Module.finrank K (Q u).range≤1:=by
      by_cases hu:Module.finrank K (A u).range=2
      · exact (quotient_image_rank_one (A u) L hL hu (hcommon ⟨u,hu⟩)).le
      · change Module.finrank K (L.mkQ.comp (A u)).range≤1
        rw [LinearMap.range_comp]
        exact (Submodule.finrank_map_le _ _).trans (by have he:=h2 u;omega)
    rcases rankOne_family_alternative Q hS hQ with ⟨H,hH,hAll⟩|⟨E,hE,hAll⟩
    · let P:=H.comap L.mkQ
      have hd:=finrank_preimage_bound L.mkQ H
      rw [Submodule.ker_mkQ,hL] at hd
      change Module.finrank K P≤1+Module.finrank K H at hd
      exact Or.inl ⟨P,by omega,
        fun u x hx=>by obtain ⟨y,rfl⟩:=hx;exact hAll u ⟨_,rfl⟩⟩
    · exact Or.inr ⟨E,hE,L,hL.le,fun u x hx=>(Submodule.Quotient.mk_eq_zero L).mp (hAll u hx)⟩

#print axioms rankOne_family_alternative
#print axioms rank_two_family_common_space_transfer
#print axioms binary_row_family_alternative
end M3Foundation
