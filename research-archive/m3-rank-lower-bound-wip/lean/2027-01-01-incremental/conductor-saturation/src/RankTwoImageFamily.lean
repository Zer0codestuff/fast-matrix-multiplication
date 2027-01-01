import PairwisePlaneClique
import RankOneNetCompression
import SmallQuadricNet
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
/-! A linear three-parameter family of row maps on a three-dimensional
space has total image dimension at most three if every nonzero member
has rank at least two and every two image spaces span dimension at
most three. This is the common-partial-conductor terminal for t=3. -/
namespace M3Foundation
open Module
variable {K V S Y:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K S]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem quotient_image_rank_one (A:S→ₗ[K]Y) (L:Submodule K Y)
    (hL:Module.finrank K L=1) (hA:Module.finrank K A.range=2) (hle:L≤A.range) :
    Module.finrank K (L.mkQ.comp A).range=1 := by
  let g:=L.mkQ.comp A.range.subtype
  have hr:g.range=(L.mkQ.comp A).range:=by
    rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.range_comp]
  have hk:g.ker.map A.range.subtype=L:=by
    apply le_antisymm
    · rintro w ⟨x,hx,rfl⟩
      change L.mkQ x.val=0 at hx
      exact (Submodule.Quotient.mk_eq_zero L).mp hx
    · intro w hw
      exact ⟨⟨w,hle hw⟩,by change L.mkQ w=0;exact (Submodule.Quotient.mk_eq_zero L).mpr hw,rfl⟩
  have hke:Module.finrank K g.ker=Module.finrank K L:=by
    have hh:=(Submodule.equivMapOfInjective A.range.subtype Subtype.val_injective g.ker).finrank_eq
    rwa [hk] at hh
  have hdim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=A.range) (V₂:=Y⧸L) g
  rw [hr,hke,hL,hA] at hdim
  omega

theorem rank_two_family_common_kernel_impossible
    (A:V→ₗ[K](S→ₗ[K]Y)) (hV:Module.finrank K V=3) (hS:Module.finrank K S=3)
    (hA:∀ u:V,u≠0→2≤Module.finrank K (A u).range)
    (L:Submodule K Y) (hL:Module.finrank K L=1)
    (E:Submodule K S) (hE:Module.finrank K E=2)
    (hk:∀ u x,x∈E→A u x∈L) : False := by
  let f:V→ₗ[K](E→ₗ[K]L):={
    toFun u:=((A u).comp E.subtype).codRestrict L (fun x=>hk u x.val x.property)
    map_add' u v:=by ext x;change A (u+v) x.val=A u x.val+A v x.val;rw [map_add];rfl
    map_smul' c u:=by ext x;change A (c•u) x.val=c•A u x.val;rw [map_smul];rfl }
  have hf:Function.Injective f:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff f.ker).mpr (fun u hu=>by
    by_contra hn
    have hk':E≤(A u).ker:=by
      intro x hx
      exact congrArg Subtype.val (LinearMap.congr_fun (show f u=0 from hu) ⟨x,hx⟩)
    have hdim:=LinearMap.finrank_range_add_finrank_ker (A u)
    have hd:=Submodule.finrank_mono hk'
    have hr:=hA u hn
    rw [hS] at hdim
    rw [hE] at hd
    omega))
  have hd:=LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_linearMap,hV,hE,hL] at hd
  omega

theorem rank_two_image_family_le_three
    (A:V→ₗ[K](S→ₗ[K]Y)) (hV:Module.finrank K V=3) (hS:Module.finrank K S=3)
    (hA:∀ u:V,u≠0→2≤Module.finrank K (A u).range)
    (hpair:∀ u v,Module.finrank K ((A u).range⊔(A v).range : Submodule K Y)≤3) :
    ∃ H:Submodule K Y,Module.finrank K H≤3 ∧ ∀ u,(A u).range≤H := by
  classical
  by_cases h3:∃ u,3≤Module.finrank K (A u).range
  · obtain ⟨u,hu⟩:=h3
    have hr:Module.finrank K (A u).range≤3:=by
      have hh:=hpair u u
      rwa [sup_idem] at hh
    refine ⟨(A u).range,hr,fun v=>?_⟩
    have he: (A u).range=(A u).range⊔(A v).range:=Submodule.eq_of_le_of_finrank_le le_sup_left (by have hh:=hpair u v;omega)
    rw [he]
    exact le_sup_right
  · push_neg at h3
    let J:={u:V//u≠0}
    have ht (u:J):Module.finrank K (A u.val).range=2:=by have hh:=h3 u.val;have hh':=hA u.val u.property;omega
    rcases pairwise_plane_clique (fun u:J=>(A u.val).range) ht (fun u v=>hpair u.val v.val) with hgood|⟨L,hL,hcommon⟩
    · obtain ⟨H,hH,hAll⟩:=hgood
      refine ⟨H,hH,fun u=>?_⟩
      by_cases hu:u=0
      · simp [hu]
      · exact hAll ⟨u,hu⟩
    · let Q:V→ₗ[K](S→ₗ[K](Y⧸L)):={
        toFun u:=L.mkQ.comp (A u)
        map_add' u v:=by ext x;change L.mkQ (A (u+v) x)=_;rw [map_add];simp
        map_smul' c u:=by ext x;change L.mkQ (A (c•u) x)=_;rw [map_smul];simp }
      have hQ (u:J):Module.finrank K (Q u.val).range=1:=quotient_image_rank_one (A u.val) L hL (ht u) (hcommon u)
      have hQle (u:V):Module.finrank K (Q u).range≤1:=by
        by_cases hu:u=0
        · rw [hu,map_zero,LinearMap.range_zero,finrank_bot];omega
        · exact (hQ ⟨u,hu⟩).le
      have hJ:Nonempty J:=by
        have hn:(⊤:Submodule K V)≠⊥:=by intro he;have hh:=congrArg (fun E:Submodule K V=>Module.finrank K E) he;rw [finrank_top,finrank_bot,hV] at hh;omega
        obtain ⟨u,hu,hu0⟩:=(Submodule.ne_bot_iff _).mp hn
        exact ⟨⟨u,hu0⟩⟩
      let u:J:=Classical.choice hJ
      by_cases heq:∀ v:J,(Q v.val).range=(Q u.val).range
      · let H:=(Q u.val).range.comap L.mkQ
        have hd:=finrank_preimage_bound L.mkQ (Q u.val).range
        rw [Submodule.ker_mkQ,hL,hQ u] at hd
        refine ⟨H,by exact hd.trans (by decide),fun v=>?_⟩
        rintro w ⟨x,rfl⟩
        by_cases hv:v=0
        · simp [hv,H]
        · change Q v x∈(Q u.val).range
          rw [←heq ⟨v,hv⟩]
          exact ⟨x,rfl⟩
      · push_neg at heq
        obtain ⟨v,hv⟩:=heq
        have hK (x y:J) (hxy:(Q x.val).range≠(Q y.val).range):(Q x.val).ker=(Q y.val).ker:=by
          apply rankOne_distinct_kernel_eq _ _ (hQ x) (hQ y) hxy
          rw [←map_add]
          exact hQle _
        have hUV := hK v u hv
        let E:=(Q u.val).ker
        have hE:Module.finrank K E=2:=by
          have hh:=LinearMap.finrank_range_add_finrank_ker (Q u.val)
          rw [hQ u,hS] at hh
          change 1+Module.finrank K E=3 at hh
          omega
        exfalso
        apply rank_two_family_common_kernel_impossible A hV hS hA L hL E hE
        intro w x hx
        by_cases hw:w=0
        · simp [hw]
        · let z:J:=⟨w,hw⟩
          have hEq:(Q z.val).ker=E:=by
            by_cases hh:(Q z.val).range=(Q u.val).range
            · exact (hK z v (fun hz=>hv (hz.symm.trans hh))).trans hUV
            · exact hK z u hh
          have hq:Q w x=0:=by change x∈(Q z.val).ker;rw [hEq];exact hx
          change L.mkQ (A w x)=0 at hq
          exact (Submodule.Quotient.mk_eq_zero L).mp hq

#print axioms quotient_image_rank_one
#print axioms rank_two_image_family_le_three
end M3Foundation
