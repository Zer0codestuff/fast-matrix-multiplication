import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace SecantQuant
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder

/-!
# Section 8 exact false-transfer counterexample and Section 6 spectral/Duhamel transfer

Unconditional formalization of:
1. Section 8 exact finite counterexample (for ALL `2 <= b < p`):
   In the permutation module `Fin p -> ℝ` with `F` the all-ones vector, `P` symmetrizing the
   last `b` positions, `Q` selecting the last `b` positions, and `pT` the sum of orthogonal
   projectors onto the negative-part Jucys-Murphy directions `u_j = (1,...,1, -j, 0,...,0)`
   for `p - b <= j < p`:
   - Literal Jucys-Murphy swap sum: `L_j u_j = -u_j`.
   - Pairwise orthogonality of `u_j` and `pT * pT = pT`, `pT` symmetric.
   - Commutations: `P ∘ Q = Q ∘ P` and `P ∘ pT = pT ∘ P`.
   - Reversed order fails: `Q (P (pT F)) = 0` while `pT (P (Q F)) ≠ 0`!
2. Section 6 spectral Lipschitz inequality (for any Hermitian matrix `J` and real `c`):
   `||(g(J) - g(c)) v|| <= sigma⁻¹ * ||(J - c) v||`.
3. Section 6 Duhamel unitary transfer inequality (for Hermitian matrices `T, G`):
   `||(exp(i u T) - exp(i u G)) v|| <= |u| * sup_s ||(T - G) (exp(i s G) v)||`.
4. Fourier cutoff transfer inequality and correct-order operator support inference.
-/

/-! ## Section 8 exact finite counterexample against reversed transfer -/

section FalseTransferCounterexample
variable (p b : ℕ)

/-- All-ones vector `F` in the permutation module `Fin p -> ℝ`. -/
def allOnes : Fin p → ℝ := fun _ => 1

/-- Projector `Q` selecting the last `b` positions (`p - b <= i`). -/
def selectLast (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => if p - b ≤ i.val then v i else 0

/-- Symmetrizer `P` averaging the last `b` positions (`p - b <= i`). -/
def symLast (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i =>
    if p - b ≤ i.val then
      (∑ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val), v k) / (b : ℝ)
    else
      v i

/-- Jucys-Murphy negative-part eigenvector `u_j` (0-indexed `j`, representing `(1,...,1, -j, 0,...,0)`
with `j` leading ones followed by `-j` at position `j` and zeros after). -/
def jmDir (j : Fin p) : Fin p → ℝ :=
  fun i => if i.val < j.val then 1 else if i.val = j.val then -(j.val : ℝ) else 0

/-- Literal Jucys-Murphy swap-sum operator `L_j` on the permutation module `Fin p -> ℝ`:
sum over `i < j` of the transposition `(i, j)` acting on coordinates. -/
def jmSwapSum (j : Fin p) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < j.val),
    v (Equiv.swap i j k)

/-- Exact Jucys-Murphy eigenvector check: `L_j (u_j) = -u_j` for every `j : Fin p`. -/
theorem jmSwapSum_jmDir (j : Fin p) : jmSwapSum p j (jmDir p j) = -jmDir p j := by
  funext k
  unfold jmSwapSum jmDir
  simp only [Pi.neg_apply]
  let S : Finset (Fin p) := Finset.univ.filter fun i => i.val < j.val
  have hScard : S.card = j.val := by
    have hbi : S.card = (Finset.range j.val).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbi, Finset.card_range]
  by_cases hkj : k.val < j.val
  · rw [if_pos hkj]
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
    rw [← Finset.add_sum_erase _ _ hkS]
    have hdiag : (if (Equiv.swap k j k).val < j.val then (1 : ℝ)
        else if (Equiv.swap k j k).val = j.val then -(j.val : ℝ) else 0) = -(j.val : ℝ) := by
      simp
    have hoff : ∀ i ∈ S.erase k,
        (if (Equiv.swap i j k).val < j.val then (1 : ℝ)
        else if (Equiv.swap i j k).val = j.val then -(j.val : ℝ) else 0) = 1 := by
      intro i hi
      have hne1 : k ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hne2 : k ≠ j := fun h => by subst h; exact lt_irrefl _ hkj
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, if_pos hkj]
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hkS,
      hScard, nsmul_eq_mul, mul_one]
    have hj1 : 1 ≤ j.val := by omega
    rw [Nat.cast_sub hj1, Nat.cast_one]
    ring
  · by_cases hkeq : k.val = j.val
    · have hkj_eq : k = j := Fin.ext hkeq
      subst hkj_eq
      rw [if_neg (lt_irrefl _), if_pos rfl]
      have hall : ∀ i ∈ S,
          (if (Equiv.swap i k k).val < k.val then (1 : ℝ)
          else if (Equiv.swap i k k).val = k.val then -(k.val : ℝ) else 0) = 1 := by
        intro i hi
        rw [Equiv.swap_apply_right, if_pos (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, hScard, nsmul_eq_mul, mul_one, neg_neg]
    · rw [if_neg hkj, if_neg hkeq, neg_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i.val < j.val := (Finset.mem_filter.mp hi).2
      have hne1 : k ≠ i := fun h => by subst h; exact hkj hi_lt
      have hne2 : k ≠ j := fun h => hkeq (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, if_neg hkj, if_neg hkeq]

/-- Euclidean inner product on `Fin p -> ℝ`. -/
def dotR (u v : Fin p → ℝ) : ℝ := ∑ i : Fin p, u i * v i

lemma dotR_jmDir_self (j : Fin p) :
    dotR p (jmDir p j) (jmDir p j) = (j.val : ℝ) * ((j.val : ℝ) + 1) := by
  unfold dotR jmDir
  let S : Finset (Fin p) := Finset.univ.filter fun i => i.val < j.val
  have hScard : S.card = j.val := by
    have hbi : S.card = (Finset.range j.val).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbi, Finset.card_range]
  have hsplit : ∑ i : Fin p, (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) *
      (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) =
      (∑ i ∈ S, (1 : ℝ)) + (-(j.val : ℝ)) * (-(j.val : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.val < j.val)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => by
        rw [if_pos (Finset.mem_filter.mp hi).2, mul_one]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hne
        have hnotlt : ¬ i.val < j.val := (Finset.mem_filter.mp hi).2
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        simp [hnotlt, hne']
      · intro hj; exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)).elim
  rw [hsplit, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
  ring

lemma dotR_jmDir_orth {j₁ j₂ : Fin p} (hne : j₁ ≠ j₂) :
    dotR p (jmDir p j₁) (jmDir p j₂) = 0 := by
  have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val :=
    lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hsym : ∀ a b : Fin p, a.val < b.val → dotR p (jmDir p a) (jmDir p b) = 0 := by
    intro a b hab
    unfold dotR jmDir
    let S : Finset (Fin p) := Finset.univ.filter fun i => i.val < a.val
    have hScard : S.card = a.val := by
      have hbi : S.card = (Finset.range a.val).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) a.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbi, Finset.card_range]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.val < a.val)]
    have h1 : ∑ i ∈ S, (if i.val < a.val then (1 : ℝ) else if i.val = a.val then -(a.val : ℝ) else 0) *
        (if i.val < b.val then (1 : ℝ) else if i.val = b.val then -(b.val : ℝ) else 0) = (a.val : ℝ) := by
      have hpt : ∀ i ∈ S, (if i.val < a.val then (1 : ℝ) else if i.val = a.val then -(a.val : ℝ) else 0) *
          (if i.val < b.val then (1 : ℝ) else if i.val = b.val then -(b.val : ℝ) else 0) = 1 := by
        intro i hi
        have hia := (Finset.mem_filter.mp hi).2
        rw [if_pos hia, if_pos (lt_trans hia hab), mul_one]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < a.val),
        (if i.val < a.val then (1 : ℝ) else if i.val = a.val then -(a.val : ℝ) else 0) *
        (if i.val < b.val then (1 : ℝ) else if i.val = b.val then -(b.val : ℝ) else 0) = -(a.val : ℝ) := by
      rw [Finset.sum_eq_single a]
      · rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hab, mul_one]
      · intro i hi hne
        have hnotlt : ¬ i.val < a.val := (Finset.mem_filter.mp hi).2
        have hne' : i.val ≠ a.val := fun h => hne (Fin.ext h)
        simp [hnotlt, hne']
      · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)).elim
    change (∑ i ∈ S, _) + _ = 0
    rw [h1, h2]; ring
  rcases hlt_or with h | h
  · exact hsym j₁ j₂ h
  · have := hsym j₂ j₁ h
    unfold dotR at this ⊢
    simpa [mul_comm] using this

/-- The operator `pT`: sum of orthogonal projections onto `jmDir p j` for `p - b <= j < p`. -/
def pTOp (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin p => p - b ≤ j.val),
    (dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j)) * jmDir p j i

/-- `pT` is an orthogonal projector: idempotent (`pT (pT v) = pT v`) and symmetric. -/
theorem pTOp_idempotent {p b : ℕ} (hbp : b < p) (v : Fin p → ℝ) :
    pTOp p b (pTOp p b v) = pTOp p b v := by
  let J : Finset (Fin p) := Finset.univ.filter fun j => p - b ≤ j.val
  have hnorm_ne : ∀ j ∈ J, dotR p (jmDir p j) (jmDir p j) ≠ 0 := by
    intro j hj
    rw [dotR_jmDir_self]
    have hj_pos : 0 < j.val := by
      have := (Finset.mem_filter.mp hj).2; omega
    have hj' : (0 : ℝ) < j.val := by exact_mod_cast hj_pos
    positivity
  have hdot : ∀ j ∈ J, dotR p (jmDir p j) (pTOp p b v) = dotR p (jmDir p j) v := by
    intro j hj
    unfold dotR pTOp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ k ∈ J, ∑ i : Fin p, _ = _
    rw [Finset.sum_eq_single j]
    · have hpull : ∑ i : Fin p, jmDir p j i *
          (dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j) * jmDir p j i) =
          (dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j)) *
            dotR p (jmDir p j) (jmDir p j) := by
        unfold dotR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, div_mul_cancel₀ _ (hnorm_ne j hj)]
      rfl
    · intro k hk hkj
      have hpull : ∑ i : Fin p, jmDir p j i *
          (dotR p (jmDir p k) v / dotR p (jmDir p k) (jmDir p k) * jmDir p k i) =
          (dotR p (jmDir p k) v / dotR p (jmDir p k) (jmDir p k)) *
            dotR p (jmDir p j) (jmDir p k) := by
        unfold dotR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, dotR_jmDir_orth p (Ne.symm hkj), mul_zero]
    · intro hnot; exact (hnot hj).elim
  funext i
  change ∑ j ∈ J, (dotR p (jmDir p j) (pTOp p b v) / dotR p (jmDir p j) (jmDir p j)) * jmDir p j i =
    ∑ j ∈ J, (dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j)) * jmDir p j i
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hdot j hj]

theorem pTOp_symmetric (v w : Fin p → ℝ) :
    dotR p (pTOp p b v) w = dotR p v (pTOp p b w) := by
  unfold dotR pTOp
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ i : Fin p, dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j) * jmDir p j i * w i =
      dotR p (jmDir p j) v / dotR p (jmDir p j) (jmDir p j) * dotR p (jmDir p j) w := by
    unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin p, v i * (dotR p (jmDir p j) w / dotR p (jmDir p j) (jmDir p j) * jmDir p j i) =
      dotR p (jmDir p j) w / dotR p (jmDir p j) (jmDir p j) * dotR p (jmDir p j) v := by
    unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

/-- `Q` and `P` commute on every vector `v`. -/
theorem selectLast_symLast_comm (v : Fin p → ℝ) :
    selectLast p b (symLast p b v) = symLast p b (selectLast p b v) := by
  funext i
  unfold selectLast symLast
  by_cases hi : p - b ≤ i.val
  · simp only [hi, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_filter.mp hk).2]
  · simp [hi]

/-- Closed-form characterization of `pTOp`: `pTOp v` subtracts from `v` its average on the
first `p - b` coordinates on those first coordinates, wait: more simply, for `p - b <= i`
`pTOp v i = v i - avg_{k < p - b} v k` and for `i < p - b`, `pTOp v i` equals the constant
`(avg_{k < p - b} v k - avg_all v) * ...`, specifically, `pTOp` is the projection onto the
subspace `V` of vectors constant on `i < p - b` with total sum `0`! -/
private lemma card_tail_eq {p b : ℕ} (hbp : b ≤ p) :
    (Finset.univ.filter fun k : Fin p => p - b ≤ k.val).card = b := by
  have hbi : (Finset.univ.filter fun k : Fin p => p - b ≤ k.val).card = (Finset.range b).card :=
    Finset.card_bij (fun k _ => k.val - (p - b))
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega))
      (fun m hm => ⟨⟨p - b + m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
        by simp only [Fin.val_mk]; omega⟩)
  rw [hbi, Finset.card_range]

private lemma card_head_eq {p b : ℕ} (hbp : b ≤ p) :
    (Finset.univ.filter fun k : Fin p => k.val < p - b).card = p - b := by
  have hbi : (Finset.univ.filter fun k : Fin p => k.val < p - b).card =
      (Finset.range (p - b)).card :=
    Finset.card_bij (fun k _ => k.val)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbi, Finset.card_range]

/-- Explicit closed form of `pTOp`: for `v : Fin p -> ℝ`,
- if `i < p - b`, `pTOp v i = -(sum_{k >= p - b} v k) / p + (b / (p * (p - b))) * (sum_{k < p - b} v k)`
  Wait: even simpler, let `m_0 = (sum_{k < p - b} v k) / (p - b)` and `m_all = (sum_k v k) / p`.
  Then:
  - for `i < p - b`: `pTOp v i = m_0 - m_all`
  - for `i >= p - b`: `pTOp v i = v i - m_all`! -/
theorem pTOp_closed_form {p b : ℕ} (hbp : b < p) (v : Fin p → ℝ) :
    let m0 := (∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val < p - b), v k) / ((p - b : ℕ) : ℝ)
    let mAll := (∑ k : Fin p, v k) / (p : ℝ)
    pTOp p b v = fun i => if i.val < p - b then m0 - mAll else v i - mAll := by
  intro m0 mAll
  -- Let w be the RHS. Check that (1) w lies in span{u_j : j >= p - b} (actually pTOp w = w),
  -- and (2) v - w is orthogonal to every u_j (j >= p - b), so pTOp v = pTOp w = w!
  -- Wait: even simpler! Show (1) v - w is orthogonal to every u_j (j >= p - b), AND
  -- (2) pTOp (w) = w by showing w is a linear combination of u_j (j >= p - b)!
  let w : Fin p → ℝ := fun i => if i.val < p - b then m0 - mAll else v i - mAll
  let J : Finset (Fin p) := Finset.univ.filter fun j => p - b ≤ j.val
  have hpb_pos : (0 : ℝ) < ((p - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - b by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hcard_head := card_head_eq (le_of_lt hbp)
  -- Check v - w is orthogonal to every jmDir p j with j ∈ J
  have horth_diff : ∀ j ∈ J, dotR p (jmDir p j) (fun i => v i - w i) = 0 := by
    intro j hj
    have hj_ge : p - b ≤ j.val := (Finset.mem_filter.mp hj).2
    unfold dotR jmDir
    -- Notice for i >= p - b, v i - w i = mAll (constant!)
    -- And for i < p - b, sum_{i < p - b} (v i - w i) = sum_{i < p - b} (v i - m0 + mAll) = (p - b) * mAll!
    have hsplit : ∑ i : Fin p,
        (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) *
          (v i - w i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), (v i - w i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin p => p - b ≤ i.val ∧ i.val < j.val), mAll) +
        (-(j.val : ℝ) * mAll) := by
      have h1 : ∀ i : Fin p,
          (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) *
            (v i - w i) =
          (if i.val < p - b then v i - w i else 0) +
          (if p - b ≤ i.val ∧ i.val < j.val then mAll else 0) +
          (if i = j then -(j.val : ℝ) * mAll else 0) := by
        intro i
        by_cases hi1 : i.val < p - b
        · have hij : i.val < j.val := lt_of_lt_of_le hi1 hj_ge
          have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
          simp [hi1, hij, hne, not_le.mpr hi1]
        · have hge : p - b ≤ i.val := not_lt.mp hi1
          have hwi : v i - w i = mAll := by simp [w, hi1]
          by_cases hi2 : i.val < j.val
          · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hi2
            simp [hi1, hge, hi2, hne, hwi]
          · by_cases hi3 : i = j
            · subst hi3; simp [hi1, hwi]
            · have hne_val : i.val ≠ j.val := fun h => hi3 (Fin.ext h)
              simp [hi1, hi2, hi3, hne_val]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hsing : ∑ i ∈ Finset.univ.filter (fun i : Fin p => i = j), -(j.val : ℝ) * mAll =
          -(j.val : ℝ) * mAll := by
        rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ j), Finset.sum_singleton]
      rw [hsing]
    rw [hsplit]
    have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), (v i - w i) =
        ((p - b : ℕ) : ℝ) * mAll := by
      have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b),
          v i - w i = v i - m0 + mAll := by
        intro i hi; simp [w, (Finset.mem_filter.mp hi).2]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, hcard_head, nsmul_eq_mul, nsmul_eq_mul]
      have hm0 : ((p - b : ℕ) : ℝ) * m0 =
          ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val < p - b), v k := by
        unfold m0; exact mul_div_cancel₀ _ hpb_pos.ne'
      linarith
    have hmid_card : (Finset.univ.filter fun i : Fin p => p - b ≤ i.val ∧ i.val < j.val).card =
        j.val - (p - b) := by
      have hbi : (Finset.univ.filter fun i : Fin p => p - b ≤ i.val ∧ i.val < j.val).card =
          (Finset.range (j.val - (p - b))).card :=
        Finset.card_bij (fun i _ => i.val - (p - b))
          (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by omega))
          (fun m hm => ⟨⟨p - b + m, by have := Finset.mem_range.mp hm; have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_range.mp hm; simp only [Fin.val_mk]; omega⟩,
            by simp only [Fin.val_mk]; omega⟩)
      rw [hbi, Finset.card_range]
    rw [hhead, Finset.sum_const, hmid_card, nsmul_eq_mul, Nat.cast_sub hj_ge]
    ring
  -- Check pTOp v = pTOp w
  have hpT_eq : pTOp p b v = pTOp p b w := by
    funext i
    unfold pTOp
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 2
    have hd := horth_diff j hj
    unfold dotR at hd ⊢
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hd
    linarith
  -- Check pTOp w = w by telescoping: notice for any vector w constant on < p - b with sum w = 0,
  -- pTOp w = w! Prove by showing dotR (w - pTOp w) (w - pTOp w) = 0? No, wait:
  -- Check directly by backward induction or orthogonal complement!
  -- Actually: let r = w - pTOp w. Show (1) r is orthogonal to every u_j (j >= p - b),
  -- (2) r is constant on i < p - b, and (3) sum r = 0!
  -- Wait: ANY vector r that is constant on i < p - b, has sum r = 0, and is orthogonal to all u_j
  -- (j >= p - b) MUST BE ZERO! (Proof by induction on j from p - b to p - 1: r(j) = c_head for all j!)
  -- THAT'S 15 LINES!
  let r : Fin p → ℝ := fun i => w i - pTOp p b w i
  have hr_orth : ∀ j ∈ J, dotR p (jmDir p j) r = 0 := by
    intro j hj
    have hnorm_ne : dotR p (jmDir p j) (jmDir p j) ≠ 0 := by
      rw [dotR_jmDir_self]
      have hj_pos : 0 < j.val := by have := (Finset.mem_filter.mp hj).2; omega
      have : (0 : ℝ) < j.val := by exact_mod_cast hj_pos
      positivity
    have hdot : dotR p (jmDir p j) (pTOp p b w) = dotR p (jmDir p j) w := by
      unfold dotR pTOp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      change ∑ k ∈ J, ∑ i : Fin p, _ = _
      rw [Finset.sum_eq_single j]
      · have hpull : ∑ i : Fin p, jmDir p j i *
            (dotR p (jmDir p j) w / dotR p (jmDir p j) (jmDir p j) * jmDir p j i) =
            (dotR p (jmDir p j) w / dotR p (jmDir p j) (jmDir p j)) *
              dotR p (jmDir p j) (jmDir p j) := by
          unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, div_mul_cancel₀ _ hnorm_ne]
        rfl
      · intro k hk hkj
        have hpull : ∑ i : Fin p, jmDir p j i *
            (dotR p (jmDir p k) w / dotR p (jmDir p k) (jmDir p k) * jmDir p k i) =
            (dotR p (jmDir p k) w / dotR p (jmDir p k) (jmDir p k)) *
              dotR p (jmDir p j) (jmDir p k) := by
          unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, dotR_jmDir_orth p (Ne.symm hkj), mul_zero]
      · intro hnot; exact (hnot hj).elim
    unfold dotR r
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change dotR p (jmDir p j) w - dotR p (jmDir p j) (pTOp p b w) = 0
    linarith
  have hr_const_head : ∀ i₁ i₂ : Fin p, i₁.val < p - b → i₂.val < p - b → r i₁ = r i₂ := by
    intro i₁ i₂ h1 h2
    simp only [r, w, if_pos h1, if_pos h2]
    congr 1
    unfold pTOp
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ge : p - b ≤ j.val := (Finset.mem_filter.mp hj).2
    simp only [jmDir, if_pos (lt_of_lt_of_le h1 hj_ge), if_pos (lt_of_lt_of_le h2 hj_ge)]
  have hr_sum : ∑ i : Fin p, r i = 0 := by
    have hw_sum : ∑ i : Fin p, w i = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.val < p - b)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), w i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), v i) -
            ((p - b : ℕ) : ℝ) * mAll := by
        have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), w i = m0 - mAll :=
          fun i hi => by simp [w, (Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard_head, nsmul_eq_mul, mul_sub]
        unfold m0; rw [mul_div_cancel₀ _ hpb_pos.ne']
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < p - b), w i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < p - b), v i) -
            (b : ℝ) * mAll := by
        have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < p - b), w i = v i - mAll :=
          fun i hi => by simp [w, (Finset.mem_filter.mp hi).2]
        have hcard_not : (Finset.univ.filter fun i : Fin p => ¬ i.val < p - b).card = b := by
          convert card_tail_eq (le_of_lt hbp) using 2
          ext k; simp [not_lt]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, hcard_not,
          nsmul_eq_mul]
      rw [h1, h2]
      have htot : (∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < p - b), v i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < p - b), v i) =
          ∑ i : Fin p, v i :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      have hmAll : (p : ℝ) * mAll = ∑ i : Fin p, v i := mul_div_cancel₀ _ hp_pos.ne'
      have hpb_add : ((p - b : ℕ) : ℝ) * mAll + (b : ℝ) * mAll = (p : ℝ) * mAll := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hbp)]
      linarith
    have hu_sum : ∀ j : Fin p, ∑ i : Fin p, jmDir p j i = 0 := by
      intro j
      unfold jmDir
      let S : Finset (Fin p) := Finset.univ.filter fun i => i.val < j.val
      have hScard : S.card = j.val := by
        have hbi : S.card = (Finset.range j.val).card :=
          Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun i₁ _ i₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [hbi, Finset.card_range]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.val < j.val)]
      have h1 : ∑ i ∈ S, (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) =
          (j.val : ℝ) := by
        have hpt : ∀ i ∈ S, (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) = 1 :=
          fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin p => ¬ i.val < j.val),
          (if i.val < j.val then (1 : ℝ) else if i.val = j.val then -(j.val : ℝ) else 0) = -(j.val : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hne
          have h1 := (Finset.mem_filter.mp hi).2
          have h2 : i.val ≠ j.val := fun h => hne (Fin.ext h)
          simp [h1, h2]
        · intro hj; exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)).elim
      change (∑ i ∈ S, _) + _ = 0
      rw [h1, h2]; ring
    have hpT_sum : ∑ i : Fin p, pTOp p b w i = 0 := by
      unfold pTOp
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hu_sum j, mul_zero]
    simp only [r, Finset.sum_sub_distrib, hw_sum, hpT_sum, sub_self]
  -- By strong induction on i.val, every r i equals c := r ⟨0, _⟩
  let c : ℝ := r ⟨0, by omega⟩
  have hr_eq_c : ∀ i : Fin p, r i = c := by
    intro i
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases hn : n < p - b
      · exact hr_const_head i ⟨0, by omega⟩ (h ▸ hn) (by simp; omega)
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have horth := hr_orth i hiJ
        unfold dotR jmDir at horth
        let S : Finset (Fin p) := Finset.univ.filter fun k => k.val < i.val
        have hScard : S.card = i.val := by
          have hbi : S.card = (Finset.range i.val).card :=
            Finset.card_bij (fun k _ => k.val)
              (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun k₁ _ k₂ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          rw [hbi, Finset.card_range]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p => k.val < i.val)] at horth
        have h1 : ∑ k ∈ S, (if k.val < i.val then (1 : ℝ) else if k.val = i.val then -(i.val : ℝ) else 0) * r k =
            (i.val : ℝ) * c := by
          have hpt : ∀ k ∈ S, (if k.val < i.val then (1 : ℝ) else if k.val = i.val then -(i.val : ℝ) else 0) * r k = c := by
            intro k hk
            have hklt : k.val < i.val := (Finset.mem_filter.mp hk).2
            rw [if_pos hklt, one_mul, ih k.val (h ▸ hklt) k rfl]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, nsmul_eq_mul]
        have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin p => ¬ k.val < i.val),
            (if k.val < i.val then (1 : ℝ) else if k.val = i.val then -(i.val : ℝ) else 0) * r k =
            -(i.val : ℝ) * r i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k hk hne
            have h1 := (Finset.mem_filter.mp hk).2
            have h2 : k.val ≠ i.val := fun h => hne (Fin.ext h)
            simp [h1, h2]
          · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)).elim
        change (∑ k ∈ S, _) + _ = 0 at horth
        rw [h1, h2] at horth
        have hi_pos : (0 : ℝ) < (i.val : ℝ) := by exact_mod_cast (show 0 < i.val by omega)
        nlinarith
  -- Since sum r = p * c = 0, c = 0, so r = 0, hence pTOp w = w!
  have hc0 : c = 0 := by
    have hsum_c : ∑ i : Fin p, r i = (p : ℝ) * c := by
      simp_rw [hr_eq_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_c] at hr_sum
    nlinarith
  rw [hpT_eq]
  funext i
  have hri : r i = 0 := (hr_eq_c i).trans hc0
  simp only [r] at hri
  linarith

/-- `pT` commutes with `P` (`symLast`) for every `2 <= b < p` (in fact `1 <= b < p`). -/
theorem pTOp_symLast_comm {p b : ℕ} (hb : 1 ≤ b) (hbp : b < p) (v : Fin p → ℝ) :
    pTOp p b (symLast p b v) = symLast p b (pTOp p b v) := by
  rw [pTOp_closed_form hbp (symLast p b v), pTOp_closed_form hbp v]
  have hcard_tail : (Finset.univ.filter fun k : Fin p => p - b ≤ k.val).card = b :=
    card_tail_eq (le_of_lt hbp)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsum_head :
      ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val < p - b), symLast p b v k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val < p - b), v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [symLast, not_le.mpr (Finset.mem_filter.mp hk).2]
  have hsum_tail :
      ∑ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val), symLast p b v k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val), v k := by
    have hpt : ∀ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val),
        symLast p b v k =
          (∑ j ∈ Finset.univ.filter (fun j : Fin p => p - b ≤ j.val), v j) / (b : ℝ) :=
      fun k hk => by simp [symLast, (Finset.mem_filter.mp hk).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard_tail, nsmul_eq_mul,
      mul_div_cancel₀ _ hb_pos.ne']
  have hsum_all : ∑ k : Fin p, symLast p b v k = ∑ k : Fin p, v k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p => k.val < p - b)]
    conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p => k.val < p - b)]
    have hnot : (Finset.univ.filter fun k : Fin p => ¬ k.val < p - b) =
        Finset.univ.filter fun k : Fin p => p - b ≤ k.val := by ext k; simp [not_lt]
    rw [hnot, hsum_head, hsum_tail]
  funext i
  rw [hsum_head, hsum_all]
  unfold symLast
  by_cases hi : p - b ≤ i.val
  · simp only [hi, not_lt.mpr hi, ↓reduceIte]
    have hpt : ∀ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val),
        (if k.val < p - b then
          (∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < p - b), v j) / ((p - b : ℕ) : ℝ) -
            (∑ j : Fin p, v j) / (p : ℝ)
        else v k - (∑ j : Fin p, v j) / (p : ℝ)) =
        v k - (∑ j : Fin p, v j) / (p : ℝ) :=
      fun k hk => by rw [ite_eq_right (not_lt.mpr (Finset.mem_filter.mp hk).2)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, hcard_tail,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hb_pos.ne']
  · have hilt : i.val < p - b := not_le.mp hi
    simp [hi, hilt]

/-- Section 8 exact counterexample (unconditional for ALL `2 <= b < p`):
`Q (P (pT F)) = 0` while `pT (P (Q F)) ≠ 0`, even though both `Q` and `pT` commute with `P`! -/
theorem section8_false_transfer_counterexample {p b : ℕ} (hb : 2 ≤ b) (hbp : b < p) :
    selectLast p b (symLast p b (pTOp p b (allOnes p))) = 0 ∧
    pTOp p b (symLast p b (selectLast p b (allOnes p))) ≠ 0 ∧
    selectLast p b (symLast p b (allOnes p)) = symLast p b (selectLast p b (allOnes p)) ∧
    (∀ v, selectLast p b (symLast p b v) = symLast p b (selectLast p b v)) ∧
    (∀ v, pTOp p b (symLast p b v) = symLast p b (pTOp p b v)) := by
  refine ⟨?_, ?_, selectLast_symLast_comm p b (allOnes p),
    selectLast_symLast_comm p b, pTOp_symLast_comm (by omega) hbp⟩
  · -- Q (P (pT F)) = 0 since pT F = 0
    have hpTF : pTOp p b (allOnes p) = 0 := by
      rw [pTOp_closed_form hbp]
      have hcard_head := card_head_eq (le_of_lt hbp)
      have hpb_pos : (0 : ℝ) < ((p - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - b by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      funext i
      simp only [allOnes, Finset.sum_const, hcard_head, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_self hpb_pos.ne', div_self hp_pos.ne', sub_self, ite_self]
      rfl
    rw [hpTF]
    funext i
    simp [selectLast, symLast]
  · -- pT (P (Q F)) ≠ 0: test at index i = ⟨p - b, _⟩ where value is 1 - b/p > 0
    intro hzero
    have hPQF : symLast p b (selectLast p b (allOnes p)) = selectLast p b (allOnes p) := by
      funext i
      unfold symLast selectLast allOnes
      by_cases hi : p - b ≤ i.val
      · rw [if_pos hi, if_pos hi]
        have hpt : ∀ k ∈ Finset.univ.filter (fun k : Fin p => p - b ≤ k.val),
            (if p - b ≤ k.val then (1 : ℝ) else 0) = 1 :=
          fun k hk => if_pos (Finset.mem_filter.mp hk).2
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_tail_eq (le_of_lt hbp), nsmul_eq_mul,
          mul_one, div_self (by exact_mod_cast (show b ≠ 0 by omega))]
      · rw [if_neg hi, if_neg hi]
    rw [hPQF, pTOp_closed_form hbp] at hzero
    let idx : Fin p := ⟨p - b, by omega⟩
    have heval := congrFun hzero idx
    have hnotlt : ¬ idx.val < p - b := by simp [idx]
    rw [if_neg hnotlt] at heval
    have hidx_val : selectLast p b (allOnes p) idx = 1 := by simp [selectLast, allOnes, idx]
    have hsum_QF : ∑ k : Fin p, selectLast p b (allOnes p) k = (b : ℝ) := by
      unfold selectLast allOnes
      rw [← Finset.sum_filter, Finset.sum_const, card_tail_eq (le_of_lt hbp), nsmul_eq_mul, mul_one]
    rw [hidx_val, hsum_QF] at heval
    have hbp' : (b : ℝ) < (p : ℝ) := by exact_mod_cast hbp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hlt : (b : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hbp'
    have hne : (1 : ℝ) - (b : ℝ) / (p : ℝ) ≠ 0 := by linarith
    exact hne heval

end FalseTransferCounterexample

/-! ## Section 6 spectral Lipschitz inequality, Duhamel formula, and cutoff transfer -/

section SpectralDuhamel
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Section 6 scalar ramp cutoff `g(x) = min(1, (-x - t_*)_+ / sigma)`. -/
def gCutoff (tStar σ x : ℝ) : ℝ :=
  min 1 (max 0 ((-x - tStar) / σ))

/-- `gCutoff` is `sigma⁻¹`-Lipschitz on `ℝ`. -/
theorem gCutoff_lipschitz (tStar : ℝ) {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    |gCutoff tStar σ x - gCutoff tStar σ y| ≤ σ⁻¹ * |x - y| := by
  unfold gCutoff
  have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  calc
    |min 1 (max 0 ((-x - tStar) / σ)) - min 1 (max 0 ((-y - tStar) / σ))|
        ≤ |max 0 ((-x - tStar) / σ) - max 0 ((-y - tStar) / σ)| := h1 _ _
    _ ≤ |(-x - tStar) / σ - (-y - tStar) / σ| := h2 _ _
    _ = |(y - x) / σ| := by congr 1; ring
    _ = σ⁻¹ * |x - y| := by
      rw [abs_div, abs_of_pos hσ, abs_sub_comm, div_eq_inv_mul]

/-- Functional calculus `f(A)` of a Hermitian matrix `A` via its spectral decomposition. -/
def hermFunc (f : ℝ → ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal (f ∘ hA.eigenvalues))

/-- Euclidean vector norm `sqrt (sum_i ||v i||^2)` on `n -> ℂ`. -/
def vecNorm (v : n → ℂ) : ℝ := Real.sqrt (∑ i : n, ‖v i‖ ^ 2)

lemma vecNorm_nonneg (v : n → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma vecNorm_sq (v : n → ℂ) : (vecNorm v) ^ 2 = ∑ i : n, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Unitary matrices preserve `vecNorm`. -/
lemma vecNorm_unitary_mulVec (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    vecNorm ((U : Matrix n n ℂ) *ᵥ v) = vecNorm v := by
  have hsq : ∑ i : n, ‖((U : Matrix n n ℂ) *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
    have hdot : star ((U : Matrix n n ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix n n ℂ) *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    have heq : ∀ w : n → ℂ, (star w ⬝ᵥ w).re = ∑ i : n, ‖w i‖ ^ 2 := by
      intro w
      unfold dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rwa [heq, heq] at hre
  unfold vecNorm
  rw [hsq]

/-- Section 6 scalar spectral Lipschitz inequality (unconditional):
if `f : ℝ -> ℝ` is `L`-Lipschitz (`L >= 0`) and `J` is Hermitian, then for every `c : ℝ` and `v`,
`||(f(J) - f(c) • 1) v|| <= L * ||(J - c • 1) v||`. -/
theorem spectral_lipschitz {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (c : ℝ) (v : n → ℂ) :
    vecNorm ((hermFunc (fun x => (f x : ℂ)) hJ - ((f c : ℂ) • (1 : Matrix n n ℂ))) *ᵥ v) ≤
      L * vecNorm ((J - ((c : ℂ) • (1 : Matrix n n ℂ))) *ᵥ v) := by
  set U := hJ.eigenvectorUnitary
  set w : n → ℂ := (star (U : Matrix n n ℂ)) *ᵥ v
  have h1 : hermFunc (fun x => (f x : ℂ)) hJ - ((f c : ℂ) • (1 : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((f (hJ.eigenvalues i) - f c : ℝ) : ℂ)) *
        star (U : Matrix n n ℂ) := by
    unfold hermFunc
    simp only [Unitary.conjStarAlgAut_apply]
    have hdiag_const : Matrix.diagonal (fun _ : n => (f c : ℂ)) = (f c : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hone : (f c : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ => (f c : ℂ)) * star (U : Matrix n n ℂ) := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
        Unitary.coe_mul_star_self]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply]
    split_ifs <;> simp
  have h2 : J - ((c : ℂ) • (1 : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((hJ.eigenvalues i - c : ℝ) : ℂ)) *
        star (U : Matrix n n ℂ) := by
    conv_lhs => rw [hJ.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    have hdiag_const : Matrix.diagonal (fun _ : n => (c : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hone : (c : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ => (c : ℂ)) * star (U : Matrix n n ℂ) := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
        Unitary.coe_mul_star_self]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> simp
  rw [h1, h2]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [vecNorm_unitary_mulVec, vecNorm_unitary_mulVec]
  change vecNorm (Matrix.diagonal (fun i => ((f (hJ.eigenvalues i) - f c : ℝ) : ℂ)) *ᵥ w) ≤
    L * vecNorm (Matrix.diagonal (fun i => ((hJ.eigenvalues i - c : ℝ) : ℂ)) *ᵥ w)
  have hsq : ∑ i : n, ‖(Matrix.diagonal (fun i => ((f (hJ.eigenvalues i) - f c : ℝ) : ℂ)) *ᵥ w) i‖ ^ 2 ≤
      L ^ 2 * ∑ i : n, ‖(Matrix.diagonal (fun i => ((hJ.eigenvalues i - c : ℝ) : ℂ)) *ᵥ w) i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hl := hlip (hJ.eigenvalues i) c
    have hl2 : |f (hJ.eigenvalues i) - f c| ^ 2 ≤ L ^ 2 * |hJ.eigenvalues i - c| ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rwa [mul_pow] at h
    nlinarith [sq_nonneg ‖w i‖]
  unfold vecNorm
  calc
    Real.sqrt (∑ i : n, ‖(Matrix.diagonal (fun i => ((f (hJ.eigenvalues i) - f c : ℝ) : ℂ)) *ᵥ w) i‖ ^ 2)
        ≤ Real.sqrt (L ^ 2 * ∑ i : n, ‖(Matrix.diagonal (fun i => ((hJ.eigenvalues i - c : ℝ) : ℂ)) *ᵥ w) i‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (L ^ 2) * Real.sqrt _ := Real.sqrt_mul (sq_nonneg L) _
    _ = L * Real.sqrt _ := by rw [Real.sqrt_sq hL]

/-- Corollary for `gCutoff`: `||(gCutoff(J) - gCutoff(c)) v|| <= sigma⁻¹ * ||(J - c) v||`. -/
theorem spectral_gCutoff_lipschitz {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (tStar : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (v : n → ℂ) :
    vecNorm ((hermFunc (fun x => (gCutoff tStar σ x : ℂ)) hJ -
      ((gCutoff tStar σ c : ℂ) • (1 : Matrix n n ℂ))) *ᵥ v) ≤
      σ⁻¹ * vecNorm ((J - ((c : ℂ) • (1 : Matrix n n ℂ))) *ᵥ v) :=
  spectral_lipschitz hJ (gCutoff tStar σ) (inv_nonneg.mpr hσ.le) (gCutoff_lipschitz tStar hσ) c v

/-- Unitary group `U_A(t) = exp(i * t * A)` of a Hermitian matrix `A`, defined spectrally. -/
def hermExp {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  hermFunc (fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) hA

lemma hermExp_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) : hermExp hA 0 = 1 := by
  unfold hermExp hermFunc
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, Matrix.diagonal_one, Matrix.mul_one, ← Unitary.coe_star,
    Unitary.coe_mul_star_self]

lemma hermExp_unitary {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    hermExp hA t ∈ Matrix.unitaryGroup n ℂ := by
  unfold hermExp hermFunc
  set U := hA.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal fun i => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ))
  have hD_star : Dᴴ * D = 1 ∧ D * Dᴴ = 1 := by
    have hpt : ∀ i : n, star (Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ)) = 1 := by
      intro i
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have : -Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ) +
          Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    constructor
    · ext i j
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Function.comp_apply, Pi.star_apply]
      split_ifs with h
      · subst h; exact hpt i
      · rfl
    · ext i j
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Function.comp_apply, Pi.star_apply]
      split_ifs with h
      · subst h; rw [mul_comm]; exact hpt i
      · rfl
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Unitary.conjStarAlgAut_apply]
  have hstar : star ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * star D * (star U : Matrix n n ℂ) := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  change star ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ)) = 1
  rw [hstar]
  calc
    ((U : Matrix n n ℂ) * star D * (star U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ))
        = (U : Matrix n n ℂ) * star D * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
            D * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (star D * D) * (star U : Matrix n n ℂ) := by
      rw [Unitary.coe_star_mul_self, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [show star D * D = 1 from hD_star.1, Matrix.mul_one, ← Unitary.coe_star,
        Unitary.coe_mul_star_self]

lemma vecNorm_hermExp_mulVec {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) (v : n → ℂ) :
    vecNorm (hermExp hA t *ᵥ v) = vecNorm v :=
  vecNorm_unitary_mulVec ⟨hermExp hA t, hermExp_unitary hA t⟩ v

private lemma hermFunc_entry {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) (i j : n) :
    hermFunc f hA i j =
      ∑ k : n, (hA.eigenvectorUnitary : Matrix n n ℂ) i k * f (hA.eigenvalues k) *
        ((star hA.eigenvectorUnitary : Matrix n n ℂ)) k j := by
  unfold hermFunc
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  rfl

lemma hasDerivAt_hermExp_entry {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => hermExp hA s i j)
      ((Complex.I • (A * hermExp hA t)) i j) t := by
  set U := hA.eigenvectorUnitary
  have hexp : ∀ s : ℝ, hermExp hA s i j =
      ∑ k : n, (U : Matrix n n ℂ) i k *
        Complex.exp (Complex.I * (s : ℂ) * (hA.eigenvalues k : ℂ)) *
        ((star U : Matrix n n ℂ)) k j := fun s =>
    hermFunc_entry hA (fun x => Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) i j
  have hderiv_sum : HasDerivAt (fun s : ℝ => ∑ k : n, (U : Matrix n n ℂ) i k *
      Complex.exp (Complex.I * (s : ℂ) * (hA.eigenvalues k : ℂ)) *
      ((star U : Matrix n n ℂ)) k j)
      (∑ k : n, (U : Matrix n n ℂ) i k *
        (Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ)) *
          (Complex.I * (hA.eigenvalues k : ℂ))) *
        ((star U : Matrix n n ℂ)) k j) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) * (hA.eigenvalues k : ℂ))
        (Complex.I * (hA.eigenvalues k : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h2 := (h1.const_mul Complex.I).mul_const (hA.eigenvalues k : ℂ)
      simpa using h2
    exact ((hlin.cexp).const_mul _).mul_const _
  have hEq : (∑ k : n, (U : Matrix n n ℂ) i k *
      (Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ)) *
        (Complex.I * (hA.eigenvalues k : ℂ))) *
      ((star U : Matrix n n ℂ)) k j) = (Complex.I • (A * hermExp hA t)) i j := by
    have hA_mul : A * hermExp hA t =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun k =>
          (hA.eigenvalues k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
          (star U : Matrix n n ℂ) := by
      have hspec : A = (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ) := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
      have hexpM : hermExp hA t = (U : Matrix n n ℂ) *
          Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
          (star U : Matrix n n ℂ) := by
        unfold hermExp hermFunc
        rw [Unitary.conjStarAlgAut_apply]; rfl
      calc
        A * hermExp hA t
            = ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U : Matrix n n ℂ)) *
                ((U : Matrix n n ℂ) * Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
                  (star U : Matrix n n ℂ)) := by rw [hexpM]; exact congrArg (· * _) hspec
        _ = (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
              (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * Matrix.diagonal (fun k =>
              (hA.eigenvalues k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
              (star U : Matrix n n ℂ) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          have hassoc : (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ))) *
              (star U : Matrix n n ℂ) =
              (U : Matrix n n ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues k : ℂ)))) *
              (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.diagonal_mul_diagonal]
          rfl
    rw [Matrix.smul_apply, smul_eq_mul, hA_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    ring
  simpa only [← hexp, hEq] using hderiv_sum

private lemma continuous_sum_fin {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_fin {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ u : ℝ, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_sum_fin s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Section 6 Duhamel unitary transfer inequality (unconditional):
for Hermitian matrices `T, G`, vector `F`, and real `u`, if
`||(T - G) (exp(i s G) F)|| <= E0` for all `s` between `0` and `u`, then
`||(exp(i u T) - exp(i u G)) F|| <= |u| * E0`. -/
theorem duhamel_unitary_bound {T G : Matrix n n ℂ} (hT : T.IsHermitian) (hG : G.IsHermitian)
    (F : n → ℂ) (u E0 : ℝ) (hE0 : 0 ≤ E0)
    (hbound : ∀ s ∈ Set.uIcc 0 u, vecNorm ((T - G) *ᵥ (hermExp hG s *ᵥ F)) ≤ E0) :
    vecNorm ((hermExp hT u - hermExp hG u) *ᵥ F) ≤ |u| * E0 := by
  -- Define vector-valued path γ(s) = exp(i (u - s) T) * exp(i s G) * F on [0, u]
  let γ : ℝ → EuclideanSpace ℂ n := fun s =>
    WithLp.toLp 2 (hermExp hT (u - s) *ᵥ (hermExp hG s *ᵥ F))
  let δ : ℝ → EuclideanSpace ℂ n := fun s =>
    WithLp.toLp 2 ((-Complex.I) • (hermExp hT (u - s) *ᵥ ((T - G) *ᵥ (hermExp hG s *ᵥ F))))
  have hnorm_eq : ∀ v : n → ℂ, ‖WithLp.toLp 2 v‖ = vecNorm v := fun v => by
    rw [EuclideanSpace.norm_eq]; rfl
  -- Derivative of each coordinate of γ(s) equals the corresponding coordinate of δ(s)
  have hderiv_coord : ∀ (s : ℝ) (i : n), HasDerivAt (fun t : ℝ => (γ t).ofLp i) ((δ s).ofLp i) s := by
    intro s i
    -- Express (γ t) i = ∑ j, ∑ k, hermExp hT (u - t) i j * hermExp hG t j k * F k
    have hexp : ∀ t : ℝ, (γ t).ofLp i =
        ∑ j : n, hermExp hT (u - t) i j * (hermExp hG t *ᵥ F) j := fun t => rfl
    have hmulG : ∀ j : n, HasDerivAt (fun t : ℝ => (hermExp hG t *ᵥ F) j)
        (((Complex.I • (G * hermExp hG s)) *ᵥ F) j) s := by
      intro j
      exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_hermExp_entry hG s j k).mul_const (F k)
    have hT_sub : ∀ j : n, HasDerivAt (fun t : ℝ => hermExp hT (u - t) i j)
        ((-Complex.I • (T * hermExp hT (u - s))) i j) s := by
      intro j
      have hsub : HasDerivAt (fun t : ℝ => u - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub u
      have h1 := (hasDerivAt_hermExp_entry hT (u - s) i j).scomp s hsub
      simpa [Function.comp_def, neg_smul] using h1
    have hprod := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hT_sub j).fun_mul (hmulG j)
    -- Simplify the derivative sum to (-I) * (hermExp hT (u - s) * (T - G) * hermExp hG s * F) i
    have hT_comm : T * hermExp hT (u - s) = hermExp hT (u - s) * T := by
      set U := hT.eigenvectorUnitary
      set DT : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues)
      set DE : Matrix n n ℂ := Matrix.diagonal (fun k => Complex.exp (Complex.I * ((u - s : ℝ) : ℂ) * (hT.eigenvalues k : ℂ)))
      have hspec : T = (U : Matrix n n ℂ) * DT * (star U : Matrix n n ℂ) := by
        simpa [U, DT, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
      have hexpM : hermExp hT (u - s) = (U : Matrix n n ℂ) * DE * (star U : Matrix n n ℂ) := by
        unfold hermExp hermFunc
        rw [Unitary.conjStarAlgAut_apply]; rfl
      have h1 : T * hermExp hT (u - s) = (U : Matrix n n ℂ) * (DT * DE) * (star U : Matrix n n ℂ) := by
        calc
          T * hermExp hT (u - s)
              = ((U : Matrix n n ℂ) * DT * (star U : Matrix n n ℂ)) *
                  ((U : Matrix n n ℂ) * DE * (star U : Matrix n n ℂ)) := by
                rw [hexpM]; exact congrArg (· * _) hspec
          _ = (U : Matrix n n ℂ) * DT * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                DE * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n ℂ) * (DT * DE) * (star U : Matrix n n ℂ) := by
            rw [Unitary.coe_star_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      have h2 : hermExp hT (u - s) * T = (U : Matrix n n ℂ) * (DE * DT) * (star U : Matrix n n ℂ) := by
        calc
          hermExp hT (u - s) * T
              = ((U : Matrix n n ℂ) * DE * (star U : Matrix n n ℂ)) *
                  ((U : Matrix n n ℂ) * DT * (star U : Matrix n n ℂ)) := by
                rw [hexpM]; exact congrArg (_ * ·) hspec
          _ = (U : Matrix n n ℂ) * DE * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                DT * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n ℂ) * (DE * DT) * (star U : Matrix n n ℂ) := by
            rw [Unitary.coe_star_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      rw [h1, h2]
      congr 2
      simp only [DT, DE, Matrix.diagonal_mul_diagonal]
      congr 1; funext k; exact mul_comm _ _
    have hsimp : (∑ j : n, ((-Complex.I • (T * hermExp hT (u - s))) i j * (hermExp hG s *ᵥ F) j +
        hermExp hT (u - s) i j * (((Complex.I • (G * hermExp hG s)) *ᵥ F) j))) = (δ s).ofLp i := by
      rw [Finset.sum_add_distrib]
      have hA : ∑ j : n, (-Complex.I • (T * hermExp hT (u - s))) i j * (hermExp hG s *ᵥ F) j =
          (-Complex.I) * ((hermExp hT (u - s) * T) *ᵥ (hermExp hG s *ᵥ F)) i := by
        rw [hT_comm]
        change ∑ j : n, (-Complex.I • (hermExp hT (u - s) * T)) i j * (hermExp hG s *ᵥ F) j =
          (-Complex.I) * ∑ j : n, (hermExp hT (u - s) * T) i j * (hermExp hG s *ᵥ F) j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      have hB : ∑ j : n, hermExp hT (u - s) i j * (((Complex.I • (G * hermExp hG s)) *ᵥ F) j) =
          Complex.I * ((hermExp hT (u - s) * G) *ᵥ (hermExp hG s *ᵥ F)) i := by
        have hstep : ∀ j : n, ((Complex.I • (G * hermExp hG s)) *ᵥ F) j =
            Complex.I * (G *ᵥ (hermExp hG s *ᵥ F)) j := by
          intro j
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
        simp_rw [hstep]
        rw [← Matrix.mulVec_mulVec]
        change ∑ j : n, hermExp hT (u - s) i j * (Complex.I * (G *ᵥ (hermExp hG s *ᵥ F)) j) =
          Complex.I * ∑ j : n, hermExp hT (u - s) i j * (G *ᵥ (hermExp hG s *ᵥ F)) j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hA, hB]
      simp only [δ, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    simpa only [← hexp, hsimp] using hprod
  -- Lift coordinatewise derivative to EuclideanSpace ℂ n via basis sum (fast & no timeouts)
  have hbasis_rep : ∀ v : EuclideanSpace ℂ n, v = ∑ i : n, (v.ofLp i) • WithLp.toLp 2 (Pi.single i (1 : ℂ)) := by
    intro v
    ext j
    simp [Pi.single_apply]
  have hderiv : ∀ s : ℝ, HasDerivAt γ (δ s) s := by
    intro s
    have hsum : HasDerivAt (fun t : ℝ => ∑ i : n, (γ t).ofLp i •
        (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ n))
        (∑ i : n, (δ s).ofLp i • (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ n)) s :=
      HasDerivAt.fun_sum fun i _ =>
        (hderiv_coord s i).smul_const (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ n)
    have heq1 : (fun t : ℝ => ∑ i : n, (γ t).ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℂ))) = γ :=
      funext fun t => (hbasis_rep (γ t)).symm
    have heq2 : (∑ i : n, (δ s).ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℂ))) = δ s :=
      (hbasis_rep (δ s)).symm
    rwa [heq1, heq2] at hsum
  have hcont : Continuous δ := by
    have heq : δ = fun s => ∑ i : n, (δ s).ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℂ)) :=
      funext fun s => hbasis_rep (δ s)
    rw [heq]
    refine continuous_sum_fin _ _ fun i _ => ?_
    have hcoord_cont : Continuous fun s : ℝ => (δ s).ofLp i := by
      have hcT : ∀ j : n, Continuous fun s : ℝ => hermExp hT (u - s) i j := by
        intro j
        have h : ∀ s : ℝ, hermExp hT (u - s) i j =
            ∑ m : n, (hT.eigenvectorUnitary : Matrix n n ℂ) i m *
              Complex.exp (Complex.I * ((u - s : ℝ) : ℂ) * (hT.eigenvalues m : ℂ)) *
              ((star hT.eigenvectorUnitary : Matrix n n ℂ)) m j := fun s =>
          hermFunc_entry hT (fun x => Complex.exp (Complex.I * ((u - s : ℝ) : ℂ) * (x : ℂ))) i j
        simp_rw [h]; fun_prop
      have hcG : ∀ k l : n, Continuous fun s : ℝ => hermExp hG s k l := by
        intro k l
        have h : ∀ s : ℝ, hermExp hG s k l =
            ∑ m : n, (hG.eigenvectorUnitary : Matrix n n ℂ) k m *
              Complex.exp (Complex.I * (s : ℂ) * (hG.eigenvalues m : ℂ)) *
              ((star hG.eigenvectorUnitary : Matrix n n ℂ)) m l := fun s =>
          hermFunc_entry hG (fun x => Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) k l
        simp_rw [h]; fun_prop
      have hform : ∀ s : ℝ, (δ s).ofLp i =
          (-Complex.I) * ∑ j : n, hermExp hT (u - s) i j *
            ∑ k : n, (T - G) j k * ∑ l : n, hermExp hG s k l * F l := by
        intro s; rfl
      simp_rw [hform]
      exact continuous_const.mul (continuous_sum_fin _ _ fun j _ =>
        (hcT j).mul (continuous_sum_fin _ _ fun k _ =>
          continuous_const.mul (continuous_sum_fin _ _ fun l _ =>
            (hcG k l).mul continuous_const)))
    exact hcoord_cont.smul continuous_const
  -- Apply FTC on [0, u]: γ(u) - γ(0) = ∫ s in 0..u, δ(s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hcont.intervalIntegrable 0 u)
  -- Norm bound on δ(s) for s ∈ uIcc 0 u
  have hδ_norm : ∀ s ∈ Set.uIcc 0 u, ‖δ s‖ ≤ E0 := by
    intro s hs
    rw [hnorm_eq]
    have hsmul : vecNorm ((-Complex.I) • (hermExp hT (u - s) *ᵥ ((T - G) *ᵥ (hermExp hG s *ᵥ F)))) =
        vecNorm (hermExp hT (u - s) *ᵥ ((T - G) *ᵥ (hermExp hG s *ᵥ F))) := by
      unfold vecNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => by
        simp [Pi.smul_apply, norm_mul]
    rw [hsmul, vecNorm_hermExp_mulVec]
    exact hbound s hs
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => hδ_norm s (Set.uIoc_subset_uIcc hs))
  rw [hftc, sub_zero] at hint_bound
  -- Notice γ(0) = hermExp hT u *ᵥ F and γ(u) = hermExp hG u *ᵥ F
  have hγ0 : γ 0 = WithLp.toLp 2 (hermExp hT u *ᵥ F) := by
    ext i; simp [γ, hermExp_zero]
  have hγu : γ u = WithLp.toLp 2 (hermExp hG u *ᵥ F) := by
    ext i; simp [γ, hermExp_zero]
  rw [hγu, hγ0] at hint_bound
  have hsub : ‖WithLp.toLp 2 (hermExp hG u *ᵥ F) - WithLp.toLp 2 (hermExp hT u *ᵥ F)‖ =
      vecNorm ((hermExp hT u - hermExp hG u) *ᵥ F) := by
    rw [norm_sub_rev, ← hnorm_eq]
    congr 1
    ext i
    simp [Matrix.sub_mulVec]
  rw [hsub, mul_comm E0 |u|] at hint_bound
  exact hint_bound

/-- Fourier cutoff transfer inequality (Section 6, unconditional):
if `χ(x) = ∫ u, χ̂(u) * exp(i u x) du` with integrable `χ̂` and finite first absolute moment
`M1 = ∫ |u| * ||χ̂(u)|| du`, and `||(T - G) exp(i s G) F|| <= E0` for all `s : ℝ`, then
`||(χ(T) - χ(G)) F|| <= M1 * E0`. -/
theorem fourier_cutoff_transfer {T G : Matrix n n ℂ} (hT : T.IsHermitian) (hG : G.IsHermitian)
    (F : n → ℂ) (χ : ℝ → ℂ) (χhat : ℝ → ℂ) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hrep : ∀ x : ℝ, χ x = ∫ u : ℝ, χhat u * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)))
    (hint0 : Integrable χhat)
    (hint1 : Integrable (fun u : ℝ => |u| * ‖χhat u‖))
    (hbound : ∀ s : ℝ, vecNorm ((T - G) *ᵥ (hermExp hG s *ᵥ F)) ≤ E0) :
    vecNorm ((hermFunc χ hT - hermFunc χ hG) *ᵥ F) ≤
      (∫ u : ℝ, |u| * ‖χhat u‖) * E0 := by
  let g : ℝ → EuclideanSpace ℂ n := fun u =>
    χhat u • WithLp.toLp 2 ((hermExp hT u - hermExp hG u) *ᵥ F)
  have hnorm_eq : ∀ v : n → ℂ, ‖WithLp.toLp 2 v‖ = vecNorm v := fun v => by
    rw [EuclideanSpace.norm_eq]; rfl
  have hcexp_norm : ∀ (u x : ℝ), ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
    intro u x
    have : Complex.I * (u : ℂ) * (x : ℂ) = (((u * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  -- Coordinatewise integral representation of hermFunc χ hA *ᵥ F
  have hcoord_rep : ∀ {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n),
      Integrable (fun u : ℝ => χhat u * (hermExp hA u *ᵥ F) i) ∧
      (hermFunc χ hA *ᵥ F) i = ∫ u : ℝ, χhat u * (hermExp hA u *ᵥ F) i := by
    intro A hA i
    set U := hA.eigenvectorUnitary
    have hexp_χ : (hermFunc χ hA *ᵥ F) i =
        ∑ k : n, ∑ j : n, ((U : Matrix n n ℂ) i k * ((star U : Matrix n n ℂ)) k j * F j) *
          χ (hA.eigenvalues k) := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [hermFunc_entry hA χ i, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hexp_u : ∀ u : ℝ, χhat u * (hermExp hA u *ᵥ F) i =
        ∑ k : n, ∑ j : n, ((U : Matrix n n ℂ) i k * ((star U : Matrix n n ℂ)) k j * F j) *
          (χhat u * Complex.exp (Complex.I * (u : ℂ) * (hA.eigenvalues k : ℂ))) := by
      intro u
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp_rw [show ∀ j, hermExp hA u i j =
        ∑ k : n, (U : Matrix n n ℂ) i k * Complex.exp (Complex.I * (u : ℂ) * (hA.eigenvalues k : ℂ)) *
          ((star U : Matrix n n ℂ)) k j from fun j =>
            hermFunc_entry hA (fun x => Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) i j,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hint_term : ∀ k : n,
        Integrable (fun u : ℝ => χhat u * Complex.exp (Complex.I * (u : ℂ) * (hA.eigenvalues k : ℂ))) := by
      intro k
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => χhat u * Complex.exp (Complex.I * (u : ℂ) * (hA.eigenvalues k : ℂ))) :=
        hint0.aestronglyMeasurable.mul (by fun_prop)
      refine hint0.norm.mono' hmeas (ae_of_all _ fun u => ?_)
      rw [norm_mul, hcexp_norm, mul_one]
    have hint_all : Integrable (fun u : ℝ => χhat u * (hermExp hA u *ᵥ F) i) := by
      simp_rw [hexp_u]
      exact integrable_sum_fin _ _ fun k _ => integrable_sum_fin _ _ fun j _ =>
        (hint_term k).const_mul _
    refine ⟨hint_all, ?_⟩
    rw [hexp_χ]
    simp_rw [hexp_u]
    rw [integral_sum_fin _ _ (fun k _ => integrable_sum_fin _ _ fun j _ => (hint_term k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_sum_fin _ _ (fun j _ => (hint_term k).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hrep (hA.eigenvalues k)]
  -- Vector integrability and exact vector integral identity via basis expansion
  have hbasis_rep : ∀ v : EuclideanSpace ℂ n, v = ∑ i : n, (v.ofLp i) • WithLp.toLp 2 (Pi.single i (1 : ℂ)) := by
    intro v; ext j; simp [Pi.single_apply]
  have hcoord_eq : ∀ (i : n) (u : ℝ), (g u).ofLp i =
      χhat u * (hermExp hT u *ᵥ F) i - χhat u * (hermExp hG u *ᵥ F) i := by
    intro i u
    simp only [g, PiLp.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have hg_coord_int : ∀ i : n, Integrable (fun u : ℝ => (g u).ofLp i) := by
    intro i
    simp_rw [hcoord_eq i]
    exact (hcoord_rep hT i).1.sub (hcoord_rep hG i).1
  have hg_basis_int : ∀ i : n, Integrable (fun u : ℝ =>
      (g u).ofLp i • (WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) : EuclideanSpace ℂ n)) :=
    fun i => (hg_coord_int i).smul_const _
  have hg_int : Integrable g := by
    have heq : g = fun u => ∑ i : n, (g u).ofLp i • (WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) : EuclideanSpace ℂ n) :=
      funext fun u => hbasis_rep (g u)
    rw [heq]
    exact integrable_sum_fin _ _ fun i _ => hg_basis_int i
  have hg_eq : ∫ u : ℝ, g u = WithLp.toLp 2 ((hermFunc χ hT - hermFunc χ hG) *ᵥ F) := by
    have heq : g = fun u => ∑ i : n, (g u).ofLp i • (WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) : EuclideanSpace ℂ n) :=
      funext fun u => hbasis_rep (g u)
    rw [heq, integral_sum_fin _ _ (fun i _ => hg_basis_int i)]
    have hsmul_int : ∀ i : n,
        ∫ u : ℝ, (g u).ofLp i • (WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) : EuclideanSpace ℂ n) =
          ((hermFunc χ hT - hermFunc χ hG) *ᵥ F) i • (WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) : EuclideanSpace ℂ n) := by
      intro i
      rw [integral_smul_const]
      congr 1
      simp_rw [hcoord_eq i]
      rw [integral_sub (hcoord_rep hT i).1 (hcoord_rep hG i).1,
        ← (hcoord_rep hT i).2, ← (hcoord_rep hG i).2]
      simp [Matrix.sub_mulVec]
    simp_rw [hsmul_int]
    exact (hbasis_rep (WithLp.toLp 2 ((hermFunc χ hT - hermFunc χ hG) *ᵥ F))).symm
  -- Pointwise norm bound ||g u|| <= |u| * ||χhat u|| * E0 via Duhamel
  have hpt_norm : ∀ u : ℝ, ‖g u‖ ≤ (|u| * ‖χhat u‖) * E0 := by
    intro u
    have hg_norm : ‖g u‖ = ‖χhat u‖ * vecNorm ((hermExp hT u - hermExp hG u) *ᵥ F) := by
      rw [show g u = χhat u • WithLp.toLp 2 ((hermExp hT u - hermExp hG u) *ᵥ F) from rfl,
        norm_smul, hnorm_eq]
    rw [hg_norm]
    have hduh := duhamel_unitary_bound hT hG F u E0 hE0 (fun s _ => hbound s)
    calc
      ‖χhat u‖ * vecNorm ((hermExp hT u - hermExp hG u) *ᵥ F)
          ≤ ‖χhat u‖ * (|u| * E0) := mul_le_mul_of_nonneg_left hduh (norm_nonneg _)
      _ = (|u| * ‖χhat u‖) * E0 := by ring
  calc
    vecNorm ((hermFunc χ hT - hermFunc χ hG) *ᵥ F)
        = ‖WithLp.toLp 2 ((hermFunc χ hT - hermFunc χ hG) *ᵥ F)‖ := (hnorm_eq _).symm
    _ = ‖∫ u : ℝ, g u‖ := by rw [hg_eq]
    _ ≤ ∫ u : ℝ, ‖g u‖ := norm_integral_le_integral_norm g
    _ ≤ ∫ u : ℝ, (|u| * ‖χhat u‖) * E0 :=
      integral_mono hg_int.norm (hint1.mul_const E0) hpt_norm
    _ = (∫ u : ℝ, |u| * ‖χhat u‖) * E0 := integral_mul_const E0 _

/-- Correct-order operator support inference (Section 6, guarding against Section 8):
If `Q` and `P` are contractions (`vecNorm (Q v) <= vecNorm v`, `vecNorm (P v) <= vecNorm v`),
`Q (P (χ(G) F)) = P (Q F)`, `||(χ(T) - χ(G)) F|| < ||P (Q F)||`, and `χ(T)` commutes with `P`,
then `Q (P (χ(T) F)) ≠ 0` and hence `χ(T) (P F) ≠ 0`. -/
theorem correct_order_support_inference
    {P Q chiT chiG : Matrix n n ℂ} {F : n → ℂ}
    (hP : ∀ v, vecNorm (P *ᵥ v) ≤ vecNorm v)
    (hQ : ∀ v, vecNorm (Q *ᵥ v) ≤ vecNorm v)
    (hcomm : chiT * P = P * chiT)
    (halign : Q *ᵥ (P *ᵥ (chiG *ᵥ F)) = P *ᵥ (Q *ᵥ F))
    (hgap : vecNorm ((chiT - chiG) *ᵥ F) < vecNorm (P *ᵥ (Q *ᵥ F))) :
    Q *ᵥ (P *ᵥ (chiT *ᵥ F)) ≠ 0 ∧ chiT *ᵥ (P *ᵥ F) ≠ 0 := by
  have hQP_ne : Q *ᵥ (P *ᵥ (chiT *ᵥ F)) ≠ 0 := by
    intro hzero
    have hdiff : P *ᵥ (Q *ᵥ F) = Q *ᵥ (P *ᵥ ((chiG - chiT) *ᵥ F)) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, halign, hzero, sub_zero]
    have hle : vecNorm (P *ᵥ (Q *ᵥ F)) ≤ vecNorm ((chiT - chiG) *ᵥ F) := by
      calc
        vecNorm (P *ᵥ (Q *ᵥ F)) = vecNorm (Q *ᵥ (P *ᵥ ((chiG - chiT) *ᵥ F))) := by rw [hdiff]
        _ ≤ vecNorm (P *ᵥ ((chiG - chiT) *ᵥ F)) := hQ _
        _ ≤ vecNorm ((chiG - chiT) *ᵥ F) := hP _
        _ = vecNorm ((chiT - chiG) *ᵥ F) := by
          unfold vecNorm
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.sub_mulVec, Pi.sub_apply]
          rw [norm_sub_rev]
    linarith
  refine ⟨hQP_ne, ?_⟩
  intro hzero
  apply hQP_ne
  rw [Matrix.mulVec_mulVec (M := P), ← hcomm, ← Matrix.mulVec_mulVec, hzero,
    Matrix.mulVec_zero]

end SpectralDuhamel
end SecantQuant
