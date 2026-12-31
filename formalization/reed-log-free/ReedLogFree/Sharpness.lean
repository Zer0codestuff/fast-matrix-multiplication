import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Section 7: Sharpness via blow-ups of `C_5`

Replacing each vertex of `C_5` by a clique of order `m ≥ 1` and joining consecutive cliques
completely gives a `(3m - 1)`-regular graph with clique number `2m` and independence number `2`,
hence chromatic number at least `5m / 2 = (Δ + 1 + ω) / 2`.
In particular, no weight `ε > 1/2` is possible in Reed's convex combination
`χ(G) ≤ (1 - ε)(Δ + 1) + ε ω`.
-/

namespace ReedLogFree

/-- The balanced blow-up of `C_5` by cliques of size `m`, on vertex set `ZMod 5 × Fin m`. -/
def c5Blowup (m : ℕ) : SimpleGraph (ZMod 5 × Fin m) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelC5Blowup (m : ℕ) : DecidableRel (c5Blowup m).Adj := by
  intro u v
  unfold c5Blowup
  infer_instance

/-- Every vertex in `c5Blowup m` has degree `3 * m - 1` (for `m ≥ 1`). -/
lemma c5Blowup_degree {m : ℕ} (hm : 1 ≤ m) (v : ZMod 5 × Fin m) :
    ((c5Blowup m).neighborFinset v).card = 3 * m - 1 := by
  let S : Finset (ZMod 5) := {v.1 - 1, v.1, v.1 + 1}
  have hS_card : S.card = 3 := by
    have h1 : v.1 - 1 ≠ v.1 := by
      intro h; have : (-1 : ZMod 5) = 0 := by linear_combination h
      revert this; decide
    have h2 : v.1 - 1 ≠ v.1 + 1 := by
      intro h; have : (2 : ZMod 5) = 0 := by linear_combination -h
      revert this; decide
    have h3 : v.1 ≠ v.1 + 1 := by
      intro h; have : (1 : ZMod 5) = 0 := by linear_combination -h
      revert this; decide
    simp [S, h1, h2, h3]
  have hEq : (c5Blowup m).neighborFinset v = (S ×ˢ (Finset.univ : Finset (Fin m))).erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_product]
    simp only [c5Blowup, Finset.mem_univ, and_true, S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne.symm, ?_⟩
      rcases h with h1 | h2 | h3
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h2.symm)
      · exact Or.inl (by linear_combination h3)
    · rintro ⟨hne, h⟩
      refine ⟨hne.symm, ?_⟩
      rcases h with h1 | h2 | h3
      · exact Or.inr (Or.inr (by linear_combination h1))
      · exact Or.inl h2.symm
      · exact Or.inr (Or.inl h3.symm)
  have hv_mem : v ∈ S ×ˢ (Finset.univ : Finset (Fin m)) := by
    simp [S]
  rw [hEq, Finset.card_erase_of_mem hv_mem, Finset.card_product, hS_card, Finset.card_univ,
    Fintype.card_fin]

lemma c5Blowup_maxDegree {m : ℕ} (hm : 1 ≤ m) :
    (c5Blowup m).maxDegree = 3 * m - 1 := by
  have hne : Nonempty (ZMod 5 × Fin m) := ⟨⟨0, ⟨0, by omega⟩⟩⟩
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (c5Blowup_degree hm v).le
  · obtain ⟨v⟩ := hne
    have := (c5Blowup m).degree_le_maxDegree v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, c5Blowup_degree hm v] at this
    exact this

/-- In `C_5`, any subset of pairwise closed-adjacent vertices has cardinality at most `2`. -/
private lemma zmod5_clique_le_two (A : Finset (ZMod 5))
    (h : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ a + 1 = b ∨ b + 1 = a) : A.card ≤ 2 := by
  revert A h
  decide

/-- In `C_5`, any independent set has cardinality at most `2`. -/
private lemma zmod5_indep_le_two (A : Finset (ZMod 5))
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + 1 ≠ b ∧ b + 1 ≠ a) : A.card ≤ 2 := by
  revert A h
  decide

/-- `c5Blowup m` has no `(2m + 1)`-clique. -/
lemma c5Blowup_cliqueFree (m : ℕ) : (c5Blowup m).CliqueFree (2 * m + 1) := by
  intro S hS
  let A : Finset (ZMod 5) := S.image Prod.fst
  have hAcl : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ a + 1 = b ∨ b + 1 = a := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨u, huS, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨v, hvS, rfl⟩
    by_cases huv : u = v
    · exact Or.inl (congrArg Prod.fst huv)
    · exact (hS.1 huS hvS huv).2
  have hAcard : A.card ≤ 2 := zmod5_clique_le_two A hAcl
  have hS_sub : S ⊆ A ×ˢ (Finset.univ : Finset (Fin m)) := by
    intro u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hu, Finset.mem_univ _⟩
  have hScard : S.card ≤ 2 * m := by
    calc S.card ≤ (A ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hS_sub
      _ = A.card * m := by simp
      _ ≤ 2 * m := Nat.mul_le_mul_right m hAcard
  have := hS.2
  omega

/-- `c5Blowup m` contains a `2m`-clique. -/
lemma c5Blowup_exists_clique (m : ℕ) : ∃ S : Finset (ZMod 5 × Fin m), (c5Blowup m).IsNClique (2 * m) S := by
  let S : Finset (ZMod 5 × Fin m) := ({0, 1} : Finset (ZMod 5)) ×ˢ (Finset.univ : Finset (Fin m))
  refine ⟨S, ?_, ?_⟩
  · intro u hu v hv huv
    refine ⟨huv, ?_⟩
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hu hv
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · exact Or.inl (hu0.trans hv0.symm)
    · exact Or.inr (Or.inl (by rw [hu0, hv1]; norm_num))
    · exact Or.inr (Or.inr (by rw [hu1, hv0]; norm_num))
    · exact Or.inl (hu1.trans hv1.symm)
  · simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h01 : (0 : ZMod 5) ≠ 1 := by decide
    rw [Finset.card_pair h01]

/-- Every proper `k`-coloring of `c5Blowup m` satisfies `5 * m ≤ 2 * k`. -/
lemma c5Blowup_colorable_lb {m k : ℕ} (hcol : (c5Blowup m).Colorable k) :
    5 * m ≤ 2 * k := by
  obtain ⟨col⟩ := hcol
  have hclass_le : ∀ c : Fin k, (Finset.univ.filter fun v => col v = c).card ≤ 2 := by
    intro c
    set C := Finset.univ.filter fun v : ZMod 5 × Fin m => col v = c
    have hinj : Set.InjOn Prod.fst (↑C : Set (ZMod 5 × Fin m)) := by
      intro u hu v hv heq
      by_contra hne
      have hadj : (c5Blowup m).Adj u v := ⟨hne, Or.inl heq⟩
      have hcu : col u = c := (Finset.mem_filter.mp hu).2
      have hcv : col v = c := (Finset.mem_filter.mp hv).2
      exact col.valid hadj (hcu.trans hcv.symm)
    have hind : ∀ a ∈ C.image Prod.fst, ∀ b ∈ C.image Prod.fst,
        a ≠ b → a + 1 ≠ b ∧ b + 1 ≠ a := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u, huC, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hvC, rfl⟩
      have hne : u ≠ v := fun h => hab (congrArg Prod.fst h)
      have hcu : col u = c := (Finset.mem_filter.mp huC).2
      have hcv : col v = c := (Finset.mem_filter.mp hvC).2
      constructor
      · intro h1
        exact col.valid (show (c5Blowup m).Adj u v from ⟨hne, Or.inr (Or.inl h1)⟩)
          (hcu.trans hcv.symm)
      · intro h2
        exact col.valid (show (c5Blowup m).Adj u v from ⟨hne, Or.inr (Or.inr h2)⟩)
          (hcu.trans hcv.symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact zmod5_indep_le_two (C.image Prod.fst) hind
  have hcard_univ : Fintype.card (ZMod 5 × Fin m) = 5 * m := by
    simp [ZMod.card]
  have hpart : Fintype.card (ZMod 5 × Fin m) =
      ∑ c : Fin k, (Finset.univ.filter fun v => col v = c).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  calc 5 * m = ∑ c : Fin k, (Finset.univ.filter fun v => col v = c).card := by
        rw [← hcard_univ, hpart]
    _ ≤ ∑ _c : Fin k, 2 := Finset.sum_le_sum fun c _ => hclass_le c
    _ = 2 * k := by simp [mul_comm]

/-- **Sharpness (`c5_blowup_sharp`).**
For every `ε > 1/2` and every minimum degree threshold `D₀`, there exists a balanced blow-up
of `C_5` (order `5m`, `Δ = 3m - 1`, `ω = 2m`) with `Δ ≥ D₀` whose chromatic number strictly
exceeds `(1 - ε)(Δ + 1) + ε ω` (and even its ceiling). Thus no weight `ε > 1/2` is possible. -/
theorem c5_blowup_sharp (ε : ℝ) (hε : (1 : ℝ) / 2 < ε) (D₀ : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧
      D₀ ≤ (c5Blowup m).maxDegree ∧
      (c5Blowup m).CliqueFree (2 * m + 1) ∧
      (∃ S, (c5Blowup m).IsNClique (2 * m) S) ∧
      ∀ k : ℕ, (c5Blowup m).Colorable k →
        ((1 - ε) * (((c5Blowup m).maxDegree + 1 : ℕ) : ℝ) + ε * ((2 * m : ℕ) : ℝ)) + 1 < (k : ℝ) := by
  let m : ℕ := max (D₀ + 1) (Nat.ceil (2 / (ε - 1 / 2)) + 1)
  have hm1 : 1 ≤ m := le_trans (Nat.succ_le_succ (Nat.zero_le D₀)) (le_max_left _ _)
  have hdeg_eq : (c5Blowup m).maxDegree = 3 * m - 1 := c5Blowup_maxDegree hm1
  refine ⟨m, hm1, ?_, c5Blowup_cliqueFree m, c5Blowup_exists_clique m, ?_⟩
  · rw [hdeg_eq]
    have : D₀ + 1 ≤ m := le_max_left _ _
    omega
  · intro k hcol
    have hlb : (5 * m : ℕ) ≤ 2 * k := c5Blowup_colorable_lb hcol
    have hlb' : (5 : ℝ) * m ≤ 2 * k := by exact_mod_cast hlb
    have hdeg1 : (c5Blowup m).maxDegree + 1 = 3 * m := by rw [hdeg_eq]; omega
    rw [hdeg1]
    have hm_gt : 2 / (ε - 1 / 2) < (m : ℝ) := by
      have h1 : Nat.ceil (2 / (ε - 1 / 2)) + 1 ≤ m := le_max_right _ _
      have h2 : 2 / (ε - 1 / 2) ≤ (Nat.ceil (2 / (ε - 1 / 2)) : ℝ) := Nat.le_ceil _
      have h1' : (Nat.ceil (2 / (ε - 1 / 2)) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hgap : (2 : ℝ) < (ε - 1 / 2) * (m : ℝ) := by
      rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < ε - 1 / 2), mul_comm] at hm_gt
    push_cast
    linarith

end ReedLogFree
