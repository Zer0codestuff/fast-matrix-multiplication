import RegularCrossFourInjective
/-! A rank-three generic cross-projected family of four or more distinct
right/left projective directions is confined to a fixed right plane.
Specialize twice to the sums of independent right directions. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

theorem outside_replacement_plane (H:Submodule K (Fin 3→K)) (v t u:Fin 3→K)
    (hv:v∈H) (ht:t∈H) (hu:u∉H) (hne:v∉K∙t) : v∉(K∙t)⊔(K∙u):=by
  intro hsum
  obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hsum
  obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨s,rfl⟩:=Submodule.mem_span_singleton.mp hy
  have hs:s≠0:=by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    exact hne (Submodule.mem_span_singleton.mpr ⟨r,he⟩)
  have hsu:s•u∈H:=by
    have hh:=H.sub_mem hv (H.smul_mem r ht)
    rwa [←he,add_sub_cancel_left] at hh
  apply hu
  have hh:=H.smul_mem s⁻¹ hsu
  rwa [smul_smul,inv_mul_cancel₀ hs,one_smul] at hh

theorem cross_family_rank_three_plane
    (l v:J→Fin 3→K) (hJ:4≤Fintype.card J)
    (hlnz:∀ j,l j≠0) (hvnz:∀ j,v j≠0)
    (hlpair:∀ i j,i≠j→l i∉K∙l j) (hvpair:∀ i j,i≠j→v i∉K∙v j)
    (hNo4:∀ f:Fin 4→J,∀ eta:Fin 3→K,¬Function.Injective (fourColumnMap (fun i=>crossDyadMap (l (f i)) (v (f i))) eta)) :
    ∃ H:Submodule K (Fin 3→K),Module.finrank K H≤2∧∀ j,v j∈H := by
  classical
  obtain ⟨j0⟩:Nonempty J:=Fintype.card_pos_iff.mp (by omega)
  have he2:∃ j2:J,j2≠j0:=by
    by_contra! hz
    have hcard:Fintype.card J≤1:=Fintype.card_le_one_iff.mpr (fun x y=> (hz x).trans (hz y).symm)
    omega
  obtain ⟨j2,h20⟩:=he2
  let H:=(K∙v j0)⊔(K∙v j2)
  have hv0:v j0∈H:=(show K∙v j0≤H from le_sup_left) (Submodule.mem_span_singleton_self _)
  have hv2:v j2∈H:=(show K∙v j2≤H from le_sup_right) (Submodule.mem_span_singleton_self _)
  have hdim:Module.finrank K H≤2:=by
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq (K∙v j0) (K∙v j2)
    change Module.finrank K H+_= _ at hh
    rw [finrank_span_singleton (hvnz j0),finrank_span_singleton (hvnz j2)] at hh
    omega
  refine ⟨H,hdim,fun j1=>?_⟩
  by_contra hv1
  have h10:j1≠j0:=fun he=>hv1 (by rwa [he])
  have h12:j1≠j2:=fun he=>hv1 (by rwa [he])
  have hex3:∃ j3:J,j3≠j0∧j3≠j1∧j3≠j2:=by
    by_contra! hn
    have he:Finset.univ ⊆ ({j0,j1,j2}:Finset J):=by
      intro j hj
      by_cases h0:j=j0
      · simp [h0]
      by_cases h1:j=j1
      · simp [h1]
      have h2:=hn j h0 h1
      simp [h2]
    have hh:=Finset.card_le_card he
    simp [Finset.card_insert_of_notMem, h10.symm,h20.symm,h12] at hh
    omega
  obtain ⟨j3,h30,h31,h32⟩:=hex3
  have hv3:v j3∈H:=by
    by_contra hn
    let f:Fin 4→J:=![j0,j1,j2,j3]
    exact hNo4 f (v j0+v j2) (cross_four_special_injective (fun i=>l (f i)) (fun i=>v (f i))
      (hlnz j0) (hlpair j2 j0 h20) (hlnz j1) (hlpair j3 j1 h31)
      (hvnz j0) (hvpair j2 j0 h20) hv1 hn)
  have h0: v j0∉(K∙v j3)⊔(K∙v j1):=outside_replacement_plane H _ _ _ hv0 hv3 hv1 (hvpair j0 j3 h30.symm)
  have h2: v j2∉(K∙v j3)⊔(K∙v j1):=outside_replacement_plane H _ _ _ hv2 hv3 hv1 (hvpair j2 j3 h32.symm)
  let f:Fin 4→J:=![j3,j0,j1,j2]
  exact hNo4 f (v j3+v j1) (cross_four_special_injective (fun i=>l (f i)) (fun i=>v (f i))
    (hlnz j3) (hlpair j1 j3 h31.symm) (hlnz j0) (hlpair j2 j0 h20)
    (hvnz j3) (hvpair j1 j3 h31.symm) h0 h2)

#print axioms cross_family_rank_three_plane
end M3Atoms
