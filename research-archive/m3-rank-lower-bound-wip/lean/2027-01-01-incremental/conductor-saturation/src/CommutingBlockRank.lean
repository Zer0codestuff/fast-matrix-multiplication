import CommutingBlockInvertible
/-! The entire commuting-block exclusion for q=5,6. The two abstract
hypotheses are precisely the zero-free second-response lift and the
native rank budget for its other flattening. -/
namespace M3Foundation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem commuting_block_rank_le_four
    (A B C D : Module.End K V)
    (hV : Module.finrank K V = 3)
    (hcomm : ∀ S ∈ ({A,B,C,D} : Set (Module.End K V)),
      ∀ T ∈ ({A,B,C,D} : Set (Module.End K V)), Commute S T)
    (hzero : ∀ (u : V) (a b : K), u≠0 → (a≠0 ∨ b≠0) →
      pairBlock A B C D (a•u,b•u)≠0)
    (hl : Module.finrank K (pairBlock A C B D).range ≤ 5) :
    Module.finrank K (pairBlock A B C D).range ≤ 4 := by
  let H := pairBlock A B C D
  let H' := pairBlock A C B D
  change Module.finrank K H.range≤4
  have hdim : Module.finrank K (V × V) = 6 := by
    rw [Module.finrank_prod,hV]
  have hd := LinearMap.finrank_range_add_finrank_ker H
  have hd' := LinearMap.finrank_range_add_finrank_ker H'
  rw [hdim] at hd hd'
  by_contra! hn
  by_cases h5 : Module.finrank K H.range=5
  · have hk : Module.finrank K H.ker=1 := by omega
    obtain ⟨u,a,b,hu,hab,he⟩ := commuting_pairBlock_corank_one_pure A B C D hcomm hk
    exact hzero u a b hu hab he
  · have hk : Module.finrank K H.ker=0 := by omega
    have hi : Function.Injective H := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
    have hb : Function.Bijective H := ⟨hi,(LinearMap.injective_iff_surjective (f := H)).mp hi⟩
    have hi' := commuting_pairBlock_transpose_injective A B C D hcomm hb
    change Function.Injective H' at hi'
    have hz : Module.finrank K H'.ker=0 := by rw [LinearMap.ker_eq_bot.mpr hi',finrank_bot]
    change Module.finrank K H'.range≤5 at hl
    omega

#print axioms commuting_block_rank_le_four
end M3Foundation
