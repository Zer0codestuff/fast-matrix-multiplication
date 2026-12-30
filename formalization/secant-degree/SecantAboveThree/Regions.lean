import SecantAboveThree.Parameters
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Count-Based Region Splitting and Column-Cut Height Bounds

Unconditional combinatorial proofs for Section 3:
1. Exact support forcing on Regions X, Y, Z from total region counts and maximality
   of the `(2, 0)` count.
2. Box-counting height bounds when cutting a partition of `p` boxes at column `Q`
   and column `Q + U`.
-/

noncomputable section
namespace SecantAboveThree
open Finset

/-- Pair `(c1, c2)` of counts of first-odd and second-odd letters at a single slot. -/
abbrev SlotKind := ℕ × ℕ

/-- No slot in `S` is entirely odd (total odd count per slot is at most 2). -/
def NoAllOdd {T : Type*} (ω : T → SlotKind) (S : Finset T) : Prop :=
  ∀ j ∈ S, (ω j).1 + (ω j).2 ≤ 2

/-- Number of slots in `S` with kind `(2, 0)`. -/
def count20 {T : Type*} [DecidableEq T] (ω : T → SlotKind) (S : Finset T) : ℕ :=
  (S.filter fun j => ω j = (2, 0)).card

/-- Number of slots in `S` with kind `(1, 1)`. -/
def count11 {T : Type*} [DecidableEq T] (ω : T → SlotKind) (S : Finset T) : ℕ :=
  (S.filter fun j => ω j = (1, 1)).card

/-- Number of slots in `S` with kind `(0, 2)`. -/
def count02 {T : Type*} [DecidableEq T] (ω : T → SlotKind) (S : Finset T) : ℕ :=
  (S.filter fun j => ω j = (0, 2)).card

/-- Region X: slots of kind `(2, 0)` or `(1, 1)` in the reference assignment `ω*`. -/
def regionX {T : Type*} [DecidableEq T] (ωstar : T → SlotKind) (S : Finset T) : Finset T :=
  S.filter fun j => ωstar j = (2, 0) ∨ ωstar j = (1, 1)

/-- Region Y: slots of kind `(1, 0)` in the reference assignment `ω*`. -/
def regionY {T : Type*} [DecidableEq T] (ωstar : T → SlotKind) (S : Finset T) : Finset T :=
  S.filter fun j => ωstar j = (1, 0)

/-- Region Z: all remaining slots in `S` (those with first count `0` in `ω*`). -/
def regionZ {T : Type*} [DecidableEq T] (ωstar : T → SlotKind) (S : Finset T) : Finset T :=
  S.filter fun j => (ωstar j).1 = 0

section RegionPartition
variable {T : Type*} [DecidableEq T] {ωstar ω : T → SlotKind} {S : Finset T}

theorem regionX_subset : regionX ωstar S ⊆ S := filter_subset _ _
theorem regionY_subset : regionY ωstar S ⊆ S := filter_subset _ _
theorem regionZ_subset : regionZ ωstar S ⊆ S := filter_subset _ _

theorem regionX_disjoint_Y : Disjoint (regionX ωstar S) (regionY ωstar S) := by
  rw [disjoint_left]
  intro j hjX hjY
  rcases (mem_filter.mp hjX).2 with h | h <;>
    have hY := (mem_filter.mp hjY).2 <;> simp [h] at hY

theorem regionX_disjoint_Z : Disjoint (regionX ωstar S) (regionZ ωstar S) := by
  rw [disjoint_left]
  intro j hjX hjZ
  rcases (mem_filter.mp hjX).2 with h | h <;>
    have hZ := (mem_filter.mp hjZ).2 <;> simp [h] at hZ

theorem regionY_disjoint_Z : Disjoint (regionY ωstar S) (regionZ ωstar S) := by
  rw [disjoint_left]
  intro j hjY hjZ
  have hY := (mem_filter.mp hjY).2
  have hZ := (mem_filter.mp hjZ).2
  simp [hY] at hZ

theorem region_union_eq (hno : NoAllOdd ωstar S) :
    regionX ωstar S ∪ regionY ωstar S ∪ regionZ ωstar S = S := by
  ext j
  simp only [mem_union, regionX, regionY, regionZ, mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hj
    have hle := hno j hj
    rcases hp : ωstar j with ⟨c1, c2⟩
    rw [hp] at hle
    have hcases : (c1 = 2 ∧ c2 = 0) ∨ (c1 = 1 ∧ c2 = 1) ∨ (c1 = 1 ∧ c2 = 0) ∨ c1 = 0 := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨hj, Or.inl rfl⟩)
    · exact Or.inl (Or.inl ⟨hj, Or.inr rfl⟩)
    · exact Or.inl (Or.inr ⟨hj, rfl⟩)
    · exact Or.inr ⟨hj, rfl⟩

theorem region_card_sum (hno : NoAllOdd ωstar S) :
    (regionX ωstar S).card + (regionY ωstar S).card + (regionZ ωstar S).card = S.card := by
  have hdisXY := regionX_disjoint_Y (ωstar := ωstar) (S := S)
  have hdisXYZ : Disjoint (regionX ωstar S ∪ regionY ωstar S) (regionZ ωstar S) :=
    disjoint_union_left.mpr ⟨regionX_disjoint_Z, regionY_disjoint_Z⟩
  rw [← card_union_of_disjoint hdisXY, ← card_union_of_disjoint hdisXYZ, region_union_eq hno]

theorem regionX_card_eq :
    (regionX ωstar S).card = count20 ωstar S + count11 ωstar S := by
  have hdis : Disjoint (S.filter fun j => ωstar j = (2, 0))
      (S.filter fun j => ωstar j = (1, 1)) := by
    rw [disjoint_left]
    intro j h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    rw [e1] at e2
    contradiction
  unfold regionX count20 count11
  rw [← card_union_of_disjoint hdis]
  congr 1
  ext j
  simp [and_or_left]

/-- Total counts condition on X, Y, Z matching the projection in Section 3. -/
structure RegionCountsMatch (ωstar ω : T → SlotKind) (S : Finset T) : Prop where
  X_first : ∑ j ∈ regionX ωstar S, (ω j).1 = 2 * count20 ωstar S + count11 ωstar S
  X_second : ∑ j ∈ regionX ωstar S, (ω j).2 = count11 ωstar S
  Y_first : ∑ j ∈ regionY ωstar S, (ω j).1 = (regionY ωstar S).card
  Y_second : ∑ j ∈ regionY ωstar S, (ω j).2 = 0
  Z_first : ∑ j ∈ regionZ ωstar S, (ω j).1 = 0

/-- The reference assignment `ω*` itself satisfies `RegionCountsMatch`. -/
theorem regionCountsMatch_self : RegionCountsMatch ωstar ωstar S where
  X_first := by
    have hdis : Disjoint (S.filter fun j => ωstar j = (2, 0))
        (S.filter fun j => ωstar j = (1, 1)) := by
      rw [disjoint_left]
      intro j h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      rw [e1] at e2
      contradiction
    have hunion : regionX ωstar S =
        (S.filter fun j => ωstar j = (2, 0)) ∪ (S.filter fun j => ωstar j = (1, 1)) := by
      ext j; simp [regionX, and_or_left]
    rw [hunion, sum_union hdis]
    have h1 : ∑ j ∈ S.filter (fun j => ωstar j = (2, 0)), (ωstar j).1 = 2 * count20 ωstar S := by
      have hcongr : ∑ j ∈ S.filter (fun j => ωstar j = (2, 0)), (ωstar j).1 =
          ∑ _j ∈ S.filter (fun j => ωstar j = (2, 0)), 2 :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcongr, sum_const, smul_eq_mul, count20, mul_comm]
    have h2 : ∑ j ∈ S.filter (fun j => ωstar j = (1, 1)), (ωstar j).1 = count11 ωstar S := by
      have hcongr : ∑ j ∈ S.filter (fun j => ωstar j = (1, 1)), (ωstar j).1 =
          ∑ _j ∈ S.filter (fun j => ωstar j = (1, 1)), 1 :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcongr, sum_const, smul_eq_mul, mul_one, count11]
    rw [h1, h2]
  X_second := by
    have hdis : Disjoint (S.filter fun j => ωstar j = (2, 0))
        (S.filter fun j => ωstar j = (1, 1)) := by
      rw [disjoint_left]
      intro j h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      rw [e1] at e2
      contradiction
    have hunion : regionX ωstar S =
        (S.filter fun j => ωstar j = (2, 0)) ∪ (S.filter fun j => ωstar j = (1, 1)) := by
      ext j; simp [regionX, and_or_left]
    rw [hunion, sum_union hdis]
    have h1 : ∑ j ∈ S.filter (fun j => ωstar j = (2, 0)), (ωstar j).2 = 0 := by
      exact sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]
    have h2 : ∑ j ∈ S.filter (fun j => ωstar j = (1, 1)), (ωstar j).2 = count11 ωstar S := by
      have hcongr : ∑ j ∈ S.filter (fun j => ωstar j = (1, 1)), (ωstar j).2 =
          ∑ _j ∈ S.filter (fun j => ωstar j = (1, 1)), 1 :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcongr, sum_const, smul_eq_mul, mul_one, count11]
    rw [h1, h2, zero_add]
  Y_first := by
    have hcongr : ∑ j ∈ regionY ωstar S, (ωstar j).1 = ∑ _j ∈ regionY ωstar S, 1 :=
      sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    rw [hcongr, sum_const, smul_eq_mul, mul_one]
  Y_second := by
    exact sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]
  Z_first := by
    exact sum_eq_zero fun j hj => (mem_filter.mp hj).2

/-- Step 1: Every slot in Region X has exactly two odd letters. -/
theorem region_X_total_two (hno : NoAllOdd ω S) (hm : RegionCountsMatch ωstar ω S) :
    ∀ j ∈ regionX ωstar S, (ω j).1 + (ω j).2 = 2 := by
  have hsum : ∑ j ∈ regionX ωstar S, ((ω j).1 + (ω j).2) = ∑ _j ∈ regionX ωstar S, 2 := by
    rw [sum_add_distrib, hm.X_first, hm.X_second, sum_const, smul_eq_mul, regionX_card_eq]
    ring
  intro j hj
  by_contra hne
  have hlt : (ω j).1 + (ω j).2 < 2 :=
    lt_of_le_of_ne (hno j (regionX_subset hj)) hne
  have hstrict : ∑ k ∈ regionX ωstar S, ((ω k).1 + (ω k).2) < ∑ _k ∈ regionX ωstar S, 2 :=
    sum_lt_sum (fun k hk => hno k (regionX_subset hk)) ⟨j, hj, hlt⟩
  omega

/-- Partition of Region X into `(2, 0)`, `(1, 1)`, and `(0, 2)` slots when every slot
in X has total odd count 2. -/
private theorem regionX_counts_split (hX2 : ∀ j ∈ regionX ωstar S, (ω j).1 + (ω j).2 = 2) :
    let X := regionX ωstar S
    count20 ω X + count11 ω X + count02 ω X = X.card ∧
    2 * count20 ω X + count11 ω X = ∑ j ∈ X, (ω j).1 := by
  intro X
  let A := X.filter fun j => ω j = (2, 0)
  let B := X.filter fun j => ω j = (1, 1)
  let C := X.filter fun j => ω j = (0, 2)
  have hAB : Disjoint A B := by
    rw [disjoint_left]; intro j h1 h2
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
    rw [e1] at e2; contradiction
  have hAC : Disjoint A C := by
    rw [disjoint_left]; intro j h1 h2
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
    rw [e1] at e2; contradiction
  have hBC : Disjoint B C := by
    rw [disjoint_left]; intro j h1 h2
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
    rw [e1] at e2; contradiction
  have hABC : A ∪ B ∪ C = X := by
    ext j
    simp only [mem_union, A, B, C, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hj
      have h2 := hX2 j hj
      rcases hp : ω j with ⟨c1, c2⟩
      rw [hp] at h2
      have : (c1 = 2 ∧ c2 = 0) ∨ (c1 = 1 ∧ c2 = 1) ∨ (c1 = 0 ∧ c2 = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨hj, rfl⟩)
      · exact Or.inl (Or.inr ⟨hj, rfl⟩)
      · exact Or.inr ⟨hj, rfl⟩
  have hdis : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  constructor
  · change A.card + B.card + C.card = X.card
    rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint hdis, hABC]
  · change 2 * A.card + B.card = ∑ j ∈ X, (ω j).1
    rw [← hABC, sum_union hdis, sum_union hAB]
    have hA : ∑ j ∈ A, (ω j).1 = 2 * A.card := by
      have hcongr : ∑ j ∈ A, (ω j).1 = ∑ _j ∈ A, 2 :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcongr, sum_const, smul_eq_mul, mul_comm]
    have hB : ∑ j ∈ B, (ω j).1 = B.card := by
      have hcongr : ∑ j ∈ B, (ω j).1 = ∑ _j ∈ B, 1 :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcongr, sum_const, smul_eq_mul, mul_one]
    have hC : ∑ j ∈ C, (ω j).1 = 0 :=
      sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]
    rw [hA, hB, hC, add_zero]

/-- Step 2: Maximality of `a = count20 ω* S` forces zero `(0, 2)` slots in Region X,
and exact counts `a` of `(2, 0)` and `b` of `(1, 1)` inside X. -/
theorem region_X_exact_support (hno : NoAllOdd ω S) (hm : RegionCountsMatch ωstar ω S)
    (hmax : count20 ω S ≤ count20 ωstar S) :
    count02 ω (regionX ωstar S) = 0 ∧
    count20 ω (regionX ωstar S) = count20 ωstar S ∧
    count11 ω (regionX ωstar S) = count11 ωstar S ∧
    ∀ j ∈ regionX ωstar S, ω j = (2, 0) ∨ ω j = (1, 1) := by
  have hX2 := region_X_total_two hno hm
  obtain ⟨hcard, hfirst⟩ := regionX_counts_split hX2
  have hcardX := regionX_card_eq (ωstar := ωstar) (S := S)
  have hleX : count20 ω (regionX ωstar S) ≤ count20 ω S := by
    unfold count20
    exact card_le_card (filter_subset_filter _ regionX_subset)
  have hXfirst := hm.X_first
  have hx0 : count02 ω (regionX ωstar S) = 0 := by omega
  have ha : count20 ω (regionX ωstar S) = count20 ωstar S := by omega
  have hb : count11 ω (regionX ωstar S) = count11 ωstar S := by omega
  refine ⟨hx0, ha, hb, fun j hj => ?_⟩
  have h2 := hX2 j hj
  rcases hp : ω j with ⟨c1, c2⟩
  rw [hp] at h2
  have hne02 : ω j ≠ (0, 2) := by
    intro h02
    have hmem : j ∈ (regionX ωstar S).filter (fun k => ω k = (0, 2)) :=
      mem_filter.mpr ⟨hj, h02⟩
    have hpos : 0 < count02 ω (regionX ωstar S) := card_pos.mpr ⟨j, hmem⟩
    omega
  rw [hp] at hne02
  have : (c1 = 2 ∧ c2 = 0) ∨ (c1 = 1 ∧ c2 = 1) := by
    by_cases h0 : c1 = 0
    · exfalso; apply hne02; ext <;> dsimp <;> omega
    · omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Step 3: No slot outside Region X can be `(2, 0)`. -/
theorem region_outside_X_no_20 (hno : NoAllOdd ω S) (hm : RegionCountsMatch ωstar ω S)
    (hmax : count20 ω S ≤ count20 ωstar S) :
    ∀ j ∈ S \ regionX ωstar S, ω j ≠ (2, 0) := by
  have ha := (region_X_exact_support hno hm hmax).2.1
  intro j hj h20
  have hjS := (mem_sdiff.mp hj).1
  have hjnotX := (mem_sdiff.mp hj).2
  have hss : (regionX ωstar S).filter (fun k => ω k = (2, 0)) ⊂
      S.filter (fun k => ω k = (2, 0)) := by
    rw [ssubset_iff_of_subset (filter_subset_filter _ regionX_subset)]
    exact ⟨j, mem_filter.mpr ⟨hjS, h20⟩, fun h => hjnotX (mem_filter.mp h).1⟩
  have hlt : count20 ω (regionX ωstar S) < count20 ω S := card_lt_card hss
  omega

/-- Step 4: Every slot in Region Y is forced to have exact kind `(1, 0)`. -/
theorem region_Y_exact_10 (hno : NoAllOdd ω S) (hm : RegionCountsMatch ωstar ω S)
    (hmax : count20 ω S ≤ count20 ωstar S) :
    ∀ j ∈ regionY ωstar S, ω j = (1, 0) := by
  have hout := region_outside_X_no_20 hno hm hmax
  have hY2 : ∀ j ∈ regionY ωstar S, (ω j).2 = 0 := by
    intro j hj
    exact (sum_eq_zero_iff.mp hm.Y_second) j hj
  have hY1le : ∀ j ∈ regionY ωstar S, (ω j).1 ≤ 1 := by
    intro j hj
    have h2 := hY2 j hj
    have hle := hno j (regionY_subset hj)
    have hne := hout j (mem_sdiff.mpr ⟨regionY_subset hj,
      disjoint_right.mp regionX_disjoint_Y hj⟩)
    rcases hp : ω j with ⟨c1, c2⟩
    rw [hp] at h2 hle hne
    dsimp at h2 hle ⊢
    by_contra hgt
    have hc1 : c1 = 2 := by omega
    exact hne (by ext <;> dsimp <;> omega)
  have hY1eq : ∀ j ∈ regionY ωstar S, (ω j).1 = 1 := by
    intro j hj
    by_contra hne
    have hlt : (ω j).1 < 1 := lt_of_le_of_ne (hY1le j hj) hne
    have hstrict : ∑ k ∈ regionY ωstar S, (ω k).1 < ∑ _k ∈ regionY ωstar S, 1 :=
      sum_lt_sum hY1le ⟨j, hj, hlt⟩
    rw [hm.Y_first, sum_const, smul_eq_mul, mul_one] at hstrict
    omega
  intro j hj
  ext
  · exact hY1eq j hj
  · exact hY2 j hj

/-- Step 5: Every slot in Region Z has first count `0`. -/
theorem region_Z_zero_first (hm : RegionCountsMatch ωstar ω S) :
    ∀ j ∈ regionZ ωstar S, (ω j).1 = 0 :=
  fun j hj => (sum_eq_zero_iff.mp hm.Z_first) j hj

end RegionPartition

/-- Box-counting bound for column cuts: in an antitone column-length sequence summing to `p`,
column `k` (0-indexed) satisfies `(k + 1) * n k <= p`. -/
theorem column_cut_box_bound {N p k : ℕ} {n : ℕ → ℕ}
    (hanti : Antitone n) (htot : ∑ i ∈ range N, n i = p) (hk : k < N) :
    (k + 1) * n k ≤ p := by
  have hsub : range (k + 1) ⊆ range N := range_mono (by omega)
  calc
    (k + 1) * n k = ∑ _i ∈ range (k + 1), n k := by simp
    _ ≤ ∑ i ∈ range (k + 1), n i :=
      sum_le_sum fun i hi => hanti (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ ∑ i ∈ range N, n i := sum_le_sum_of_subset hsub
    _ = p := htot

/-- After cutting the first `Q` columns, the remaining diagram has height at most `H1 = ceil(p^(9/10))`. -/
theorem column_cut_H1_bound {N p : ℕ} (hp : 1 ≤ p) {n : ℕ → ℕ}
    (hanti : Antitone n) (htot : ∑ i ∈ range N, n i = p) (hN : Q_param p < N) :
    n (Q_param p) ≤ H1_param p := by
  have hbox := column_cut_box_bound hanti htot hN
  have hQ : (p : ℝ) ^ (1 / 10 : ℝ) ≤ (Q_param p : ℝ) := Nat.le_ceil _
  have hQpos : (0 : ℝ) < (p : ℝ) ^ (1 / 10 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  have hreal : (n (Q_param p) : ℝ) ≤ (p : ℝ) ^ (9 / 10 : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hmul : (p : ℝ) ^ (1 / 10 : ℝ) * (n (Q_param p) : ℝ) ≤ (p : ℝ) := by
      have h1 : (Q_param p : ℝ) * (n (Q_param p) : ℝ) ≤ ((Q_param p + 1) * n (Q_param p) : ℕ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) (n (Q_param p))]
      have h2 : (((Q_param p + 1) * n (Q_param p) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbox
      have h3 : (p : ℝ) ^ (1 / 10 : ℝ) * (n (Q_param p) : ℝ) ≤ (Q_param p : ℝ) * (n (Q_param p) : ℝ) :=
        mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg _)
      linarith
    have hsplit : (p : ℝ) = (p : ℝ) ^ (1 / 10 : ℝ) * (p : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hp0]
      norm_num
    exact le_of_mul_le_mul_left (hmul.trans_eq hsplit) hQpos
  exact_mod_cast hreal.trans (Nat.le_ceil _)

/-- After cutting the first `Q + U` columns, the remaining diagram has height at most `H2 = ceil(p^(7/10))`. -/
theorem column_cut_H2_bound {N p : ℕ} (hp : 1 ≤ p) {n : ℕ → ℕ}
    (hanti : Antitone n) (htot : ∑ i ∈ range N, n i = p) (hN : Q_param p + U_param p < N) :
    n (Q_param p + U_param p) ≤ H2_param p := by
  have hbox := column_cut_box_bound hanti htot hN
  have hU : (p : ℝ) ^ (3 / 10 : ℝ) ≤ (U_param p : ℝ) := Nat.le_ceil _
  have hUpos : (0 : ℝ) < (p : ℝ) ^ (3 / 10 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  have hreal : (n (Q_param p + U_param p) : ℝ) ≤ (p : ℝ) ^ (7 / 10 : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hmul : (p : ℝ) ^ (3 / 10 : ℝ) * (n (Q_param p + U_param p) : ℝ) ≤ (p : ℝ) := by
      have hle : U_param p ≤ Q_param p + U_param p + 1 := by omega
      have h1 : (U_param p : ℝ) * (n (Q_param p + U_param p) : ℝ) ≤
          (((Q_param p + U_param p + 1) * n (Q_param p + U_param p) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ hle
      have h2 : (((Q_param p + U_param p + 1) * n (Q_param p + U_param p) : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hbox
      have h3 : (p : ℝ) ^ (3 / 10 : ℝ) * (n (Q_param p + U_param p) : ℝ) ≤
          (U_param p : ℝ) * (n (Q_param p + U_param p) : ℝ) :=
        mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
      linarith
    have hsplit : (p : ℝ) = (p : ℝ) ^ (3 / 10 : ℝ) * (p : ℝ) ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_add hp0]
      norm_num
    exact le_of_mul_le_mul_left (hmul.trans_eq hsplit) hUpos
  exact_mod_cast hreal.trans (Nat.le_ceil _)

/-- `column_cut_H1_bound` without requiring `Q_param p < N` when `n` vanishes from `N` onward. -/
theorem column_cut_H1_bound_all {N p : ℕ} (hp : 1 ≤ p) {n : ℕ → ℕ}
    (hanti : Antitone n) (htot : ∑ i ∈ range N, n i = p) (hsupp : ∀ i, N ≤ i → n i = 0) :
    n (Q_param p) ≤ H1_param p := by
  by_cases hN : Q_param p < N
  · exact column_cut_H1_bound hp hanti htot hN
  · rw [hsupp _ (by omega)]; exact Nat.zero_le _

/-- `column_cut_H2_bound` without requiring `Q_param p + U_param p < N` when `n` vanishes from `N` onward. -/
theorem column_cut_H2_bound_all {N p : ℕ} (hp : 1 ≤ p) {n : ℕ → ℕ}
    (hanti : Antitone n) (htot : ∑ i ∈ range N, n i = p) (hsupp : ∀ i, N ≤ i → n i = 0) :
    n (Q_param p + U_param p) ≤ H2_param p := by
  by_cases hN : Q_param p + U_param p < N
  · exact column_cut_H2_bound hp hanti htot hN
  · rw [hsupp _ (by omega)]; exact Nat.zero_le _

end SecantAboveThree
