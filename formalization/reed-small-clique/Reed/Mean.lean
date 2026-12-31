module

public import Reed.Family
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

variable [Fintype C] {I : Finset V} {A : Family V C} {L : ℕ}

def tail (G : SimpleGraph V) (W : Finset V) (z : V) (r : ℕ) (A : Family V C) :=
  A.filter (fun c => r ≤ #(Hs G c W z))

def Short (G : SimpleGraph V) (C : Type*) [Fintype C] (t L n : ℕ) :=
  ∀ (W J : Finset V), #J < n → ∀ z, L * #(tail G W z (t-1) (pool G C t W J)) ≤ #(pool G C t W J)

def spoiled (G : SimpleGraph V) (C : Type*) [Fintype C] (t : ℕ) (W I : Finset V) (x : V) :=
  (I ∩ near G x).biUnion (fun b => tail G W b (t-1) (pool G C t W I))

omit [Fintype V] [Fintype C] in
lemma restored {B E : Family V C} (_sub : B ⊆ A) (exc : ∀ c ∈ A, c ∉ B → c ∈ E)
    (bound : L * #E ≤ #A) (hl : 2 ≤ L) : #A ≤ 2 * #B := by
  have cov : A ⊆ B ∪ E := fun c h => mem_union.mpr (or_iff_not_imp_left.mpr (exc c h))
  have a := (card_le_card cov).trans (card_union_le _ _)
  have b := (Nat.mul_le_mul_right _ hl).trans bound
  omega

lemma cost (deg : ∀ i, #(nbr G i) ≤ D) (hl : 2 ≤ L) (ih : Short G C t L (#I)) :
    L * #(spoiled G C t W I x) ≤ 4 * D^3 * #(pool G C t W I) := by
  refine (Nat.mul_le_mul_left L card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sumBound (n := 2 * #(pool G C t W I)) ?_).trans ?_
  · intro b hb
    have bi := (mem_inter.mp hb).1
    have sm := ih W (I.erase b) (card_erase_lt_of_mem bi) b
    have sub := weaken (G := G) (C := C) (t := t) (W := W) (erase_subset b I)
    refine (Nat.mul_le_mul_left L (card_le_card (filter_subset_filter _ sub))).trans
      (sm.trans (restored sub ?_ sm hl))
    intro c hc no
    apply mem_filter.mpr
    refine ⟨hc, ?_⟩
    by_contra! h
    obtain ⟨p,w,j⟩ := mem_pool.mp hc
    apply no
    refine mem_pool.mpr ⟨p,w, fun i hi => ?_⟩
    by_cases e : i = b
    · subst i; omega
    exact j i (mem_erase.mpr ⟨e,hi⟩)
  · refine (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (near_bound deg x))).trans ?_
    exact le_of_eq (by ring)

structure Params (G : SimpleGraph V) (C : Type*) [Fintype C] (D t L : ℕ) : Prop where
  deg : ∀ i, #(nbr G i) ≤ D
  large : 8 ≤ t
  small : t ≤ D
  gap : D + 2*t ≤ 2 * Fintype.card C
  scale : 8 * D^5 ≤ L
  growth : L ≤ 2^t
  cube : 64 * D * (G.cliqueNum^2 + D) ≤ t^3

variable (q : Params G C D t L)
include q
lemma Params.pos : 2 ≤ L := by
  have d : 1 ≤ D := by have := q.large; have := q.small; omega
  have := Nat.pow_le_pow_left d 5
  have := q.scale
  omega

/-- Discard colorings close to violating a local cap, then inject all
remaining transfers of a different color into the second level. -/
lemma first (ih : Short G C t L (#I)) (W : Finset V) (x : V) :
    t * (∑ c ∈ pool G C t W I, #(R G c W x)) ≤
      2 * (G.cliqueNum^2 + D) * #(pool G C t W I) := by
  let A := pool G C t W I
  let E := spoiled G C t W I x
  let B := A \ E
  let U := G.cliqueNum^2 + D
  have flow : ∑ c ∈ B, ∑ h ∈ R G c W x, #(other G c x h) ≤
      ∑ c ∈ A, ∑ h ∈ level G c x, #(R G c W h) := by
    refine transport ?_
    intro c hc h hh y hy
    obtain ⟨ca,ns⟩ := mem_sdiff.mp hc
    obtain ⟨f,g⟩ := mem_R.mp hh
    obtain ⟨yd,diff⟩ := mem_filter.mp hy
    have d := mem_Ds.mp yd
    have bh : x ≠ h := g.1.ne.symm
    have by' : x ≠ y := fun e => diff (congrArg c e.symm)
    refine ⟨f.1, d.1.ne, stays ca f d g.1.symm ?_, mem_filter.mpr
      ⟨mem_nbr.mpr g.1.symm,keep g d bh by' (fun _ => diff), ?_⟩, back ca d⟩
    · intro b bi bn
      by_contra! no
      exact ns (mem_biUnion.mpr ⟨b,mem_inter.mpr ⟨bi,bn⟩,mem_filter.mpr ⟨ca,by omega⟩⟩)
    · rwa [at_h, away bh by']
  have good : t * ∑ c ∈ B, #(R G c W x) ≤ U * #A := by
    rw [mul_sum, mul_comm U]
    refine le_trans (sum_le_sum ?_) (flow.trans (sumBound fun c hc =>
      reverse_bound (mem_pool.mp hc).1 W (q.deg x)))
    intro c hc
    rw [mul_comm, ← sum_const_nat (f := fun _ => t) (fun _ _ => rfl)]
    apply sum_le_sum
    intro h hh
    have a := donor_count (mem_pool.mp (mem_sdiff.mp hc).1).1 (mem_R.mp hh).1.1
    have b := other_count (G := G) (c := c) (h := h) (x := x)
    have := q.deg h
    have := q.large
    have := q.gap
    omega
  have bad : t * ∑ c ∈ A ∩ E, #(R G c W x) ≤ U * #A := by
    have e : L * #E ≤ 4 * D^3 * #A := cost q.deg q.pos ih
    have d : 1 ≤ D := by have := q.small; have := q.large; omega
    have m : t * D * #E ≤ #A := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*D^3 by positivity)
      calc
        _ ≤ 4*D^3 * (D*D * #E) := by gcongr; exact q.small
        _ = 4*D^5 * #E := by ring
        _ ≤ L * #E := Nat.mul_le_mul_right _ (by have := q.scale; omega)
        _ ≤ _ := e
    refine (Nat.mul_le_mul_left t (sumBound (n := D) (fun _ _ =>
      (card_le_card R_sub).trans (q.deg x)))).trans ?_
    calc
      _ ≤ t * (#E * D) := by gcongr; exact inter_subset_right
      _ = t * D * #E := by ring
      _ ≤ #A := m
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by unfold U; omega)
  change t * (∑ c ∈ A, #(R G c W x)) ≤ 2 * U * #A
  rw [← sum_inter_add_sum_sdiff A E, mul_add, mul_assoc]
  exact (Nat.add_le_add bad good).trans (by rw [two_mul])

/-- A bound for the mean number of free neighbors under far conditioning. -/
theorem mean (ih : Short G C t L (#I)) (far : Far G I z) (W : Finset V) :
    64 * (∑ c ∈ pool G C t W I, #(Hs G c W z)) ≤ t * #(pool G C t W I) := by
  let A := pool G C t W I
  let U := G.cliqueNum^2 + D
  let M := ∑ c ∈ A, #(Hs G c W z)
  have flow : ∑ c ∈ A, ∑ h ∈ Hs G c W z, #(Ds G c h) ≤
      ∑ c ∈ A, ∑ h ∈ nbr G z, #(R G c W h) := by
    refine transport ?_
    intro c ca h hh y hy
    obtain ⟨a,f⟩ := mem_Hs.mp hh
    have d := mem_Ds.mp hy
    exact ⟨f.1, d.1.ne, stays ca f d a (fun b hb bn => (far b hb bn).elim),
      mem_nbr.mpr a, back ca d⟩
  have count : 2*t*M ≤ ∑ c ∈ A, ∑ h ∈ nbr G z, #(R G c W h) := by
    unfold M
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) flow
    intro c ca
    rw [mul_comm, ← sum_const_nat (f := fun _ => 2*t) (fun _ _ => rfl)]
    apply sum_le_sum
    intro h hh
    have := donor_count (mem_pool.mp ca).1 (mem_Hs.mp hh).2.1
    have := q.deg h
    have := q.gap
    omega
  have r : t * (2*t*M) ≤ D * (2*U*#A) := by
    rw [sum_comm] at count
    refine (Nat.mul_le_mul_left t count).trans ?_
    rw [mul_sum]
    exact (sumBound (fun h _ => first q ih W h)).trans (Nat.mul_le_mul_right _ (q.deg z))
  have ht : 0 < t := by have := q.large; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t^2 by positivity)
  change 2*t^2 * (64 * M) ≤ 2*t^2 * (t * #A)
  calc
    _ = 64 * (t * (2*t*M)) := by ring
    _ ≤ 64 * (D * (2*U*#A)) := Nat.mul_le_mul_left _ r
    _ = 2 * (64 * D * U) * #A := by ring
    _ ≤ 2 * t^3 * #A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q.cube)
    _ = _ := by ring

end Reed
