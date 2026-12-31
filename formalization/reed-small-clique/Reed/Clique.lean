module

public import Reed.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

lemma sumBound {α : Type*} {s : Finset α} {f : α → ℕ} {n : ℕ}
    (h : ∀ a ∈ s, f a ≤ n) : ∑ a ∈ s, f a ≤ #s * n := by
  simpa using (Finset.sum_le_sum h : ∑ a ∈ s, f a ≤ ∑ _ ∈ s, n)

def level (G : SimpleGraph V) (c : V → Option C) (x : V) :=
  (nbr G x).filter (fun y => Gives G c x y ∧ c y ≠ c x)

lemma class_bound (p : Best G c) {s : Finset V} (hs : s ⊆ level G c x)
    (same : ∀ y ∈ s, ∀ z ∈ s, c y = c z) :
    ∑ y ∈ s, #(R G c W y) ≤ G.cliqueNum := by
  have dis : (s : Set V).PairwiseDisjoint (R G c W) := by
    intro y hy z hz ne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ne ((mem_R.mp hj).2.2.2 y (mem_R.mp hi).2.1 (same y hy z hz))
  rw [← card_biUnion dis]
  apply IsClique.card_le_cliqueNum
  intro h hh j hj ne
  obtain ⟨y, hy, ry⟩ := mem_biUnion.mp hh
  obtain ⟨z, hz, rz⟩ := mem_biUnion.mp hj
  obtain ⟨u, g⟩ := mem_R.mp ry
  obtain ⟨v, l⟩ := mem_R.mp rz
  by_cases e : y = z
  · subst z
    exact recipients_adj p u.1 v.1 g l ne
  obtain ⟨a, ay⟩ := (mem_filter.mp (hs hy)).2
  obtain ⟨b, az⟩ := (mem_filter.mp (hs hz)).2
  by_contra bad
  exact p.good (double p u.1 v.1 g l ne e a b ay az (fun jh => (bad jh.symm).elim))
    g.2.1 (same y hy z hz)

lemma colors_bound (p : Best G c) {s : Finset V} (hs : s ⊆ level G c x)
    (big : ∀ y ∈ s, 1 < #(R G c W y)) : #(s.image c) ≤ G.cliqueNum := by
  let : Nonempty V := ⟨x⟩
  have ex : ∀ β ∈ s.image c, ∃ y ∈ s, c y = β := fun _ h => mem_image.mp h
  choose! f hf eq using ex
  have inj : Set.InjOn f ↑(s.image c) := by
    intro a ha b hb e
    rw [← eq a ha, ← eq b hb, e]
  rw [← card_image_iff.mpr inj]
  apply IsClique.card_le_cliqueNum
  intro y hy z hz ne
  obtain ⟨α, ha, rfl⟩ := mem_image.mp hy
  obtain ⟨β, hb, rfl⟩ := mem_image.mp hz
  have diff : c (f α) ≠ c (f β) := by
    rw [eq α ha, eq β hb]
    exact fun e => ne (congrArg f e)
  obtain ⟨i, ri⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (big _ (hf α ha)))
  obtain ⟨j, rj, ji⟩ := exists_mem_ne (big _ (hf β hb)) i
  obtain ⟨u, g⟩ := mem_R.mp ri
  obtain ⟨v, l⟩ := mem_R.mp rj
  obtain ⟨a, ay⟩ := (mem_filter.mp (hs (hf α ha))).2
  obtain ⟨b, az⟩ := (mem_filter.mp (hs (hf β hb))).2
  exact double p u.1 v.1 g l ji.symm ne a b ay az (fun _ => diff)

/-- The classwise reverse-transfer estimate, uniform in the forced blank set. -/
theorem reverse_bound (p : Best G c) (W : Finset V) (deg : #(nbr G x) ≤ D) :
    ∑ y ∈ level G c x, #(R G c W y) ≤ G.cliqueNum ^ 2 + D := by
  let q := fun y => 1 < #(R G c W y)
  let s := (level G c x).filter q
  have sub : s ⊆ level G c x := filter_subset _ _
  rw [← sum_filter_add_sum_filter_not _ q]
  apply Nat.add_le_add
  · change ∑ y ∈ s, #(R G c W y) ≤ _
    rw [← sum_fiberwise_of_maps_to (g := c) (t := s.image c) (fun _ h => mem_image_of_mem c h)]
    rw [sq]
    refine le_trans (sumBound (n := G.cliqueNum) ?_) (Nat.mul_le_mul_right _
      (colors_bound p sub (W := W) (fun _ h => (mem_filter.mp h).2)))
    intro β _
    exact class_bound p ((filter_subset _ _).trans sub)
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  · refine (sumBound (n := 1) (fun _ h => le_of_not_gt (mem_filter.mp h).2)).trans ?_
    rw [mul_one]
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans deg)

end Reed
