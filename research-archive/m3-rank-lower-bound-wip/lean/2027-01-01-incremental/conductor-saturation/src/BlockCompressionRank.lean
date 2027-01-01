import SymmetrizedBlockRank
/-! Rank≤4 from a common compression of the individual 3×3 blocks.
A common 2D input subspace is sent to one output line. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K V] [FiniteDimensional K S]

theorem mixedPairBlock_rank_of_compression (A B C D : V→ₗ[K] S)
    (H : Submodule K V) (L : Submodule K S)
    (hV : Module.finrank K V=3) (hH : Module.finrank K H=2) (hL : Module.finrank K L=1)
    (hA : H.map A≤L) (hB : H.map B≤L) (hC : H.map C≤L) (hD : H.map D≤L) :
    Module.finrank K (mixedPairBlock A B C D).range≤4 := by
  let F := mixedPairBlock A B C D
  change Module.finrank K F.range≤4
  let E := H.prod H
  let R := L.prod L
  let g := F.comp E.subtype
  have hhi (x : E) : F x.val∈R := by
    change A x.val.1+B x.val.2∈L ∧ C x.val.1+D x.val.2∈L
    exact ⟨L.add_mem (hA ⟨x.val.1,x.property.1,rfl⟩) (hB ⟨x.val.2,x.property.2,rfl⟩),
      L.add_mem (hC ⟨x.val.1,x.property.1,rfl⟩) (hD ⟨x.val.2,x.property.2,rfl⟩)⟩
  have hle : g.range≤R := by rintro x ⟨y,rfl⟩; exact hhi y
  have hdimE : Module.finrank K E=4 := by
    change Module.finrank K (H.prod H)=4
    rw [(Submodule.prodEquiv H H).finrank_eq,Module.finrank_prod,hH]
  have hdimR : Module.finrank K R=2 := by
    change Module.finrank K (L.prod L)=2
    rw [(Submodule.prodEquiv L L).finrank_eq,Module.finrank_prod,hL]
  have hdim := Submodule.finrank_mono hle
  change Module.finrank K g.range≤Module.finrank K R at hdim
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [hdimE] at hg
  rw [hdimR] at hdim
  let C0 := g.ker.map E.subtype
  have hc : C0≤F.ker := by rintro x ⟨y,hy,rfl⟩; exact hy
  have hC0 := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective g.ker).finrank_eq
  have hdimK := Submodule.finrank_mono hc
  change Module.finrank K g.ker = Module.finrank K C0 at hC0
  have hf := LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_prod,hV] at hf
  omega

#print axioms mixedPairBlock_rank_of_compression
end M3Foundation
