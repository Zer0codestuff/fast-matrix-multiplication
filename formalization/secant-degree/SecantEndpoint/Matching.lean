import Mathlib.Combinatorics.Hall.Basic
import SecantEndpoint.LimitPrinciple
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section KonigMatchingCover
variable {I J : Type} [Fintype I] [Fintype J]

/-- A finite matching in a bipartite graph `E : I -> J -> Prop`. -/
def IsMatching (E : I → J → Prop) (M : Finset (I × J)) : Prop :=
  (∀ p ∈ M, E p.1 p.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)

/-- A vertex cover `(S, T)` of a bipartite graph `E : I -> J -> Prop`. -/
def IsVertexCover (E : I → J → Prop) (S : Finset I) (T : Finset J) : Prop :=
  ∀ i j, E i j → i ∈ S ∨ j ∈ T

omit [Fintype I] [Fintype J] in
/-- Weak duality: every matching has cardinality at most every vertex cover. -/
theorem matching_le_vertexCover {E : I → J → Prop} {M : Finset (I × J)}
    {S : Finset I} {T : Finset J}
    (hM : IsMatching E M) (hC : IsVertexCover E S T) :
    M.card ≤ S.card + T.card := by
  let M₁ := M.filter fun p => p.1 ∈ S
  let M₂ := M.filter fun p => p.1 ∉ S
  have hpart : M.card = M₁.card + M₂.card := by
    simpa [M₁, M₂] using (Finset.card_filter_add_card_filter_not (s := M) (fun p => p.1 ∈ S)).symm
  have h1 : M₁.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    intro p hp q hq heq
    exact hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 heq
  have h2 : M₂.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      have hpM := (Finset.mem_filter.mp hp).1
      have hpS := (Finset.mem_filter.mp hp).2
      exact (hC p.1 p.2 (hM.1 p hpM)).resolve_left hpS
    · intro p hp q hq heq
      exact hM.2.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 heq
  omega

/-- Konig duality from Hall's theorem. Add as many dummy columns as the
maximum deficiency. The restriction of Hall's injection to the original
columns meets the cover from a minimizing set of rows. -/
theorem konig_matching_cover (E : I → J → Prop) :
    ∃ (M : Finset (I × J)) (S : Finset I) (T : Finset J),
      IsMatching E M ∧ IsVertexCover E S T ∧ M.card = S.card + T.card := by
  let N (i : I) := univ.filter (E i)
  let cost (s : Finset I) := sᶜ.card + (s.biUnion N).card
  obtain ⟨A, _, hopt⟩ := exists_min_image (univ : Finset (Finset I)) cost univ_nonempty
  have hc : cost A ≤ Fintype.card I := by
    simpa [cost] using hopt ∅ (mem_univ _)
  let d := Fintype.card I - cost A
  let U := (univ : Finset (Fin d))
  let N' (i : I) := (N i).disjSum U
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion N').card := by
    intro s
    rcases s.eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
    · simp [h]
    have hsub : (s.biUnion N).disjSum U ⊆ s.biUnion N' := by
      rintro (j | k) hj
      · obtain ⟨i, hi, hij⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hj)
        exact mem_biUnion.mpr ⟨i, hi, inl_mem_disjSum.mpr hij⟩
      · exact mem_biUnion.mpr ⟨i₀, hi₀, inr_mem_disjSum.mpr (mem_univ k)⟩
    apply le_trans _ (card_le_card hsub)
    rw [card_disjSum, show U.card = d by simp [U]]
    have hmin : cost A ≤ sᶜ.card + (s.biUnion N).card := hopt s (mem_univ _)
    have hsum := card_add_card_compl s
    omega
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_exists_injective N').mp hall
  let M := (univ : Finset (I × J)).filter fun p => f p.1 = Sum.inl p.2
  have hM : IsMatching E M := by
    refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun p hp q hq h => ?_⟩
    · have h := he p.1
      rw [(mem_filter.mp hp).2] at h
      exact (mem_filter.mp (inl_mem_disjSum.mp h)).2
    · exact Prod.ext h (Sum.inl.inj (((mem_filter.mp hp).2.symm.trans
        (congrArg f h)).trans (mem_filter.mp hq).2))
    · exact Prod.ext (hf (by rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2, h])) h
  have hC : IsVertexCover E Aᶜ (A.biUnion N) := by
    intro i j hij
    by_cases hi : i ∈ A
    · exact Or.inr (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)
    · exact Or.inl (mem_compl.mpr hi)
  have hsub : univ.image f ⊆ (M.image Prod.snd).disjSum U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    cases hfi : f i with
    | inl j => exact inl_mem_disjSum.mpr (mem_image.mpr
        ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hfi⟩, rfl⟩)
    | inr k => exact inr_mem_disjSum.mpr (mem_univ k)
  have hl := card_le_card hsub
  rw [card_image_of_injective _ hf, card_univ, card_disjSum, show U.card = d by simp [U]] at hl
  refine ⟨M, Aᶜ, A.biUnion N, hM, hC, le_antisymm (matching_le_vertexCover hM hC) ?_⟩
  change cost A ≤ M.card
  have : (M.image Prod.snd).card ≤ M.card := card_image_le
  omega
/-- Corollary (Section 6.1): the joint support of any matrix space `L` admits a matching
of exact size `compressionRank L`. -/
theorem exists_support_matching_of_compressionRank (L : Submodule ℂ (Matrix I J ℂ)) :
    ∃ M : Finset (I × J), IsMatching (fun i j => ∃ A ∈ L, A i j ≠ 0) M ∧
      M.card = compressionRank L := by
  let E (i : I) (j : J) : Prop := ∃ A ∈ L, A i j ≠ 0
  obtain ⟨M, S, T, hM, hcov, hcard⟩ := konig_matching_cover E
  -- Build source subspace U = {x : J -> C | forall j in T, x j = 0}.
  let U : Submodule ℂ (J → ℂ) := {
    carrier := {x | ∀ j ∈ T, x j = 0}
    add_mem' := fun hx hy j hj => by simp [hx j hj, hy j hj]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hx j hj => by simp [hx j hj]
  }
  -- Codimension of U is T.card.
  let resT : (J → ℂ) →ₗ[ℂ] (T → ℂ) := {
    toFun := fun x j => x j.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hresT_ker : LinearMap.ker resT = U := by
    ext x
    simp only [LinearMap.mem_ker, resT, LinearMap.coe_mk, AddHom.coe_mk, U, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, funext_iff, Pi.zero_apply]
    constructor
    · intro h j hj; exact h ⟨j, hj⟩
    · intro h ⟨j, hj⟩; exact h j hj
  have hresT_surj : Function.Surjective resT := by
    intro y
    refine ⟨fun j => if h : j ∈ T then y ⟨j, h⟩ else 0, ?_⟩
    ext ⟨j, hj⟩; simp [resT, hj]
  have hcodim : Fintype.card J - finrank ℂ U = T.card := by
    have hnull := LinearMap.finrank_range_add_finrank_ker resT
    rw [LinearMap.range_eq_top.mpr hresT_surj, finrank_top, hresT_ker, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_coe] at hnull
    omega
  -- Image L U lies in {y : I -> C | forall i notin S, y i = 0}, of dimension S.card.
  let V_S : Submodule ℂ (I → ℂ) := {
    carrier := {y | ∀ i, i ∉ S → y i = 0}
    add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hx i hi => by simp [hx i hi]
  }
  have him : imageSubspace L U ≤ V_S := by
    rw [imageSubspace_le_iff]
    intro A hA u hu i hiS
    simp only [mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjT : j ∈ T
    · rw [hu j hjT, mul_zero]
    · have hA0 : A i j = 0 := by
        by_contra hne
        rcases hcov i j ⟨A, hA, hne⟩ with h1 | h2
        · exact hiS h1
        · exact hjT h2
      rw [hA0, zero_mul]
  let embS : (S → ℂ) →ₗ[ℂ] (I → ℂ) := {
    toFun := fun y i => if h : i ∈ S then y ⟨i, h⟩ else 0
    map_add' := fun x y => by ext i; by_cases h : i ∈ S <;> simp [h]
    map_smul' := fun c x => by ext i; by_cases h : i ∈ S <;> simp [h]
  }
  have hVS_le : V_S ≤ LinearMap.range embS := by
    intro y hy
    refine ⟨fun i => y i.val, ?_⟩
    ext i
    by_cases hi : i ∈ S
    · simp [embS, hi]
    · simp [embS, hi, (hy i hi).symm]
  have hVS_dim : finrank ℂ V_S ≤ S.card := by
    have h1 := Submodule.finrank_mono hVS_le
    have h2 : finrank ℂ (LinearMap.range embS) ≤ Fintype.card S := by
      have h := LinearMap.finrank_range_le embS
      rwa [Module.finrank_pi] at h
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hcr_le : compressionRank L ≤ M.card := by
    have h := compressionRank_le L U
    unfold compressionCost at h
    have him_dim := (Submodule.finrank_mono him).trans hVS_dim
    omega
  obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hcr_le
  refine ⟨M', ⟨fun p hp => hM.1 p (hM'_sub hp),
    fun p hp q hq => hM.2.1 p (hM'_sub hp) q (hM'_sub hq),
    fun p hp q hq => hM.2.2 p (hM'_sub hp) q (hM'_sub hq)⟩, hM'_card⟩

end KonigMatchingCover

end SecantEndpoint
