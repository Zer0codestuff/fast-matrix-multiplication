import CommutingBlockRank
import NormalizedSymmetrizers
/-! Transfer the q≥5 commuting-block obstruction to mixed physical
spaces by normalization through one invertible symmetrizer. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S]

def mixedPairBlock (A B C D : V →ₗ[K] S) : (V × V) →ₗ[K] (S × S) where
  toFun x := (A x.1+B x.2,C x.1+D x.2)
  map_add' x y := by
    apply Prod.ext <;> simp [map_add,add_assoc,add_left_comm,add_comm]
  map_smul' a x := by
    apply Prod.ext <;> simp [map_smul,smul_add]

theorem normalized_block_eq (e : V ≃ₗ[K] S) (A B C D : V →ₗ[K] S) :
    pairBlock (normalizeSymmetrizer e A) (normalizeSymmetrizer e B)
      (normalizeSymmetrizer e C) (normalizeSymmetrizer e D) =
      (e.symm.prodCongr e.symm).toLinearMap.comp (mixedPairBlock A B C D) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change e.symm (A x.1)+e.symm (B x.2)=e.symm (A x.1+B x.2)
    rw [map_add]
  · change e.symm (C x.1)+e.symm (D x.2)=e.symm (C x.1+D x.2)
    rw [map_add]

theorem normalized_block_rank (e : V ≃ₗ[K] S) (A B C D : V →ₗ[K] S) :
    Module.finrank K (pairBlock (normalizeSymmetrizer e A) (normalizeSymmetrizer e B)
      (normalizeSymmetrizer e C) (normalizeSymmetrizer e D)).range =
    Module.finrank K (mixedPairBlock A B C D).range := by
  rw [normalized_block_eq,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ (e.symm.prodCongr e.symm).injective _).finrank_eq.symm

theorem symmetrized_block_rank_le_four [FiniteDimensional K V]
    (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (hV : Module.finrank K V=3)
    (hsym : ∀ u v s, Q u v s=Q v u s)
    (hQ : ∀ u v, (∀ w s, Q u w s=Q v w s) → u=v)
    (he : IsSymmetrizer Q e.toLinearMap)
    (A B C D : V →ₗ[K] S)
    (hA : IsSymmetrizer Q A) (hB : IsSymmetrizer Q B)
    (hC : IsSymmetrizer Q C) (hD : IsSymmetrizer Q D)
    (hzero : ∀ (u : V) (a b : K), u≠0 → (a≠0 ∨ b≠0) →
      mixedPairBlock A B C D (a•u,b•u)≠0)
    (hl : Module.finrank K (mixedPairBlock A C B D).range≤5) :
    Module.finrank K (mixedPairBlock A B C D).range≤4 := by
  let n := normalizeSymmetrizer e
  have hmem (X : Module.End K V) (hX : X∈({n A,n B,n C,n D} : Set (Module.End K V))) :
      InCentroid (normalizeCubic Q e) X := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hX
    rcases hX with h|h|h|h
    · rw [h]; exact normalizedSymmetrizer_centroid Q e hsym he A hA
    · rw [h]; exact normalizedSymmetrizer_centroid Q e hsym he B hB
    · rw [h]; exact normalizedSymmetrizer_centroid Q e hsym he C hC
    · rw [h]; exact normalizedSymmetrizer_centroid Q e hsym he D hD
  have hcomm (X : Module.End K V) (hX : X∈({n A,n B,n C,n D} : Set (Module.End K V)))
      (Y : Module.End K V) (hY : Y∈({n A,n B,n C,n D} : Set (Module.End K V))) : Commute X Y :=
    centroid_commute _ (normalizeCubic_concise Q e hQ) _ _ (hmem X hX) (hmem Y hY)
  have hz (u : V) (a b : K) (hu : u≠0) (hab : a≠0∨b≠0) :
      pairBlock (n A) (n B) (n C) (n D) (a•u,b•u)≠0 := by
    intro h
    apply hzero u a b hu hab
    apply (e.symm.prodCongr e.symm).injective
    have h' := normalized_block_eq e A B C D
    change pairBlock (normalizeSymmetrizer e A) (normalizeSymmetrizer e B)
      (normalizeSymmetrizer e C) (normalizeSymmetrizer e D) (a•u,b•u)=0 at h
    rw [h'] at h
    simpa using h
  have hr : Module.finrank K (pairBlock (n A) (n C) (n B) (n D)).range≤5 := by
    rwa [normalized_block_rank]
  rw [← normalized_block_rank e A B C D]
  exact commuting_block_rank_le_four _ _ _ _ hV hcomm hz hr

#print axioms normalized_block_rank
#print axioms symmetrized_block_rank_le_four
end M3Foundation
