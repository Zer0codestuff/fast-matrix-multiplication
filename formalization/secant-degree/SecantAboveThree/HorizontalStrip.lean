import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal Strip Content Subtraction

Unconditional combinatorial inequalities for signed horizontal strips in Section 2
and the one-tall-bank step of S Section 4.
-/

noncomputable section
namespace SecantAboveThree
open Finset

private theorem sum_range_succ_eq_choose (m : ℕ) :
    ∑ k ∈ range m, (k + 1) = m + m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Any finite set of `m` distinct natural numbers has sum of `(i + 1)` at least
`1 + 2 + ... + m = m + C(m, 2)`. -/
theorem sum_succ_ge_card_add_choose_two (I : Finset ℕ) :
    I.card + I.card.choose 2 ≤ ∑ i ∈ I, (i + 1) := by
  let e : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  have hle : ∀ k : Fin I.card, k.val ≤ e k := by
    intro k
    induction h : k.val generalizing k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hk : m < I.card := by omega
      have hlt : e ⟨m, hk⟩ < e k := e.strictMono (by simp [Fin.lt_def, h])
      have hm := ih ⟨m, hk⟩ rfl
      omega
  have hsum : ∑ i ∈ I, (i + 1) = ∑ k : Fin I.card, (e k + 1) := by
    rw [← Finset.sum_image (f := fun i => i + 1) (g := fun k : Fin I.card => e k)
      (fun a _ b _ hab => e.injective hab)]
    congr 1
    ext x
    simp [e]
  rw [hsum, ← sum_range_succ_eq_choose, ← Fin.sum_univ_eq_sum_range (fun k => k + 1)]
  exact sum_le_sum fun k _ => Nat.add_le_add_right (hle k) 1

/-- Number of remaining (tail) odd boxes after removing one box from each column in `I`. -/
def tailBoxes (S I : Finset ℕ) (n : ℕ → ℕ) : ℕ :=
  (∑ i ∈ S, n i) - I.card

/-- Content-formula eigenvalue of the head-tail transposition sum `J_a` on a horizontal
strip removing one bottom box from each column `i in I` (0-indexed). -/
def headTailJM (I : Finset ℕ) (n : ℕ → ℕ) : ℤ :=
  (∑ i ∈ I, ((i : ℤ) + 1 - (n i : ℤ))) - (I.card.choose 2 : ℤ)

/-- Total length of parent columns in `S` missed by the horizontal strip `I`. -/
def missedCols (S I : Finset ℕ) (n : ℕ → ℕ) : ℕ :=
  ∑ i ∈ S \ I, n i

/-- Eigenvalue lower bound `J_a >= b_a - sum_{i in I} n_i` from Section 2. -/
theorem headTailJM_ge (I : Finset ℕ) (n : ℕ → ℕ) :
    (I.card : ℤ) - ∑ i ∈ I, (n i : ℤ) ≤ headTailJM I n := by
  unfold headTailJM
  have hsplit : ∑ i ∈ I, ((i : ℤ) + 1 - (n i : ℤ)) =
      (∑ i ∈ I, ((i : ℤ) + 1)) - ∑ i ∈ I, (n i : ℤ) := by
    rw [sum_sub_distrib]
  rw [hsplit]
  have hchoose : ((I.card + I.card.choose 2 : ℕ) : ℤ) ≤ ((∑ i ∈ I, (i + 1) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (sum_succ_ge_card_add_choose_two I)
  rw [Nat.cast_sum] at hchoose
  push_cast at hchoose
  linarith

/-- Content subtraction inequality `L_a + J_a >= U_a` on any signed horizontal strip,
including the empty strip. -/
theorem content_subtraction {S I : Finset ℕ} (hIS : I ⊆ S) (n : ℕ → ℕ)
    (hn : ∀ i ∈ I, 1 ≤ n i) :
    (missedCols S I n : ℤ) ≤ (tailBoxes S I n : ℤ) + headTailJM I n := by
  have hsplit : ∑ i ∈ S, n i = missedCols S I n + ∑ i ∈ I, n i := by
    unfold missedCols
    rw [sum_sdiff hIS]
  have hcard : I.card ≤ ∑ i ∈ I, n i := by
    calc
      I.card = ∑ _i ∈ I, 1 := by simp
      _ ≤ ∑ i ∈ I, n i := sum_le_sum hn
  have hle : I.card ≤ ∑ i ∈ S, n i := hcard.trans (by omega)
  have htail : (tailBoxes S I n : ℤ) = (∑ i ∈ S, (n i : ℤ)) - (I.card : ℤ) := by
    unfold tailBoxes
    rw [Nat.cast_sub hle, Nat.cast_sum]
  have hsplitZ : (∑ i ∈ S, (n i : ℤ)) = (missedCols S I n : ℤ) + ∑ i ∈ I, (n i : ℤ) := by
    exact_mod_cast hsplit
  have hJM := headTailJM_ge I n
  linarith

/-- If the maximum column height `M > 0` does not drop after removing the horizontal
strip `I`, then at least one column of length `M` is missed, so `M <= U_a`. -/
theorem missed_tallest_column {S I : Finset ℕ} (_hIS : I ⊆ S) (n : ℕ → ℕ) {M : ℕ}
    (hMpos : 0 < M) (hM : ∀ i ∈ S, n i ≤ M)
    (hstay : ∃ j ∈ S, n j - (if j ∈ I then 1 else 0) = M) :
    M ≤ missedCols S I n := by
  obtain ⟨j, hjS, hjeq⟩ := hstay
  have hjnotI : j ∉ I := by
    intro hjI
    simp only [hjI, ite_true] at hjeq
    have := hM j hjS
    omega
  simp only [hjnotI, ite_false, Nat.sub_zero] at hjeq
  unfold missedCols
  calc
    M = n j := hjeq.symm
    _ ≤ ∑ i ∈ S \ I, n i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hjS, hjnotI⟩)

/-- If the missed columns satisfy `U <= 2 * m^2 * H` and a tallest column of height `M`
is missed (no height drop), then the total box count satisfies `s <= 4 * m^3 * H` (S Section 4). -/
theorem one_tall_bank_step_bound {S I : Finset ℕ} (hIS : I ⊆ S) (n : ℕ → ℕ) {H M : ℕ}
    (hm : 1 ≤ I.card) (hM : ∀ i ∈ S, n i ≤ M)
    (hU : missedCols S I n ≤ 2 * I.card ^ 2 * H)
    (hMle : M ≤ missedCols S I n) :
    ∑ i ∈ S, n i ≤ 4 * I.card ^ 3 * H := by
  have hsplit : ∑ i ∈ S, n i = missedCols S I n + ∑ i ∈ I, n i := by
    unfold missedCols
    rw [sum_sdiff hIS]
  have hsel : ∑ i ∈ I, n i ≤ I.card * M := by
    calc
      ∑ i ∈ I, n i ≤ ∑ _i ∈ I, M := sum_le_sum fun i hi => hM i (hIS hi)
      _ = I.card * M := by simp
  have hm3 : I.card ^ 2 ≤ I.card ^ 3 := by
    have : I.card ^ 2 * 1 ≤ I.card ^ 2 * I.card := Nat.mul_le_mul_left _ hm
    simpa [pow_succ] using this
  have h1 : I.card * M ≤ 2 * I.card ^ 3 * H := by
    calc
      I.card * M ≤ I.card * (2 * I.card ^ 2 * H) := Nat.mul_le_mul_left _ (hMle.trans hU)
      _ = 2 * I.card ^ 3 * H := by ring
  have h2 : missedCols S I n ≤ 2 * I.card ^ 3 * H := by
    calc
      missedCols S I n ≤ 2 * I.card ^ 2 * H := hU
      _ ≤ 2 * I.card ^ 3 * H := by
        exact Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 hm3)
  linarith

end SecantAboveThree
