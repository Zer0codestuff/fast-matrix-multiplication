import SecantQuant.Potential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

noncomputable section
namespace SecantQuant
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

/-!
# Section 3 nested scale separation, pigeonhole stage selection, and Markov concentration

Unconditional formalization of Section 3:
1. Nested scale recurrence `hScale L M 0 = L`, `hScale L M (i + 1) = M * (hScale L M i)^2`,
   with exact closed form `M * hScale L M i = (M * L)^(2^i)` and logarithmic bound.
2. Stage count `T0 K = ceil(200 / epsParam K) = 2 * 10^6 * K` and pigeonhole stage selection
   achieving intervening-stage weight `<= eps * m / 100`.
3. Nested Young-diagram shell removal content identity (verifying C (7) and (8) for whole
   first-column and first-row removals in alternating/nested order).
4. Slot failure probability bound (Eq. 6) `O(l^3 / p + l^2 / h)`.
5. Leading eigencomponent trace-discard bound for PSD matrices:
   `tr V - maxEig V <= sqrt ((tr V)^2 - tr (V^2))` when `tr V <= 1`.
6. Quantitative Markov concentration (Eqs. 7-8) on any probability space:
   producing a measure `>= 1/2` event where `D_* <= m (1 + eps) I` and
   `sum w_i (D_*)_{ii} >= (1 - eps) m`.
-/

/-- The nested scale recurrence `h_0 = L`, `h_{i+1} = M * h_i^2`. -/
def hScale (L M : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => M * (hScale L M i) ^ 2

/-- Exact algebraic closed form: `M * h_i = (M * L)^(2^i)`. -/
theorem mul_hScale_eq (L M : ℕ) : ∀ i, M * hScale L M i = (M * L) ^ (2 ^ i)
  | 0 => by simp [hScale]
  | i + 1 => by
    rw [hScale]
    conv_rhs => rw [pow_succ, pow_mul]
    rw [← mul_hScale_eq L M i]
    ring

lemma hScale_pos {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) : ∀ i, 1 ≤ hScale L M i
  | 0 => hL
  | i + 1 => by
    rw [hScale]
    have hi := hScale_pos hL hM i
    nlinarith

lemma hScale_mono {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) : Monotone (hScale L M) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [hScale]
  have hi := hScale_pos hL hM i
  nlinarith

lemma log_hScale_le {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) (i : ℕ) :
    Real.log (hScale L M i : ℝ) ≤ (2 : ℝ) ^ i * Real.log ((M : ℝ) * (L : ℝ)) := by
  have h1 : (hScale L M i : ℝ) ≤ ((M : ℝ) * (L : ℝ)) ^ (2 ^ i) := by
    have hpos : 1 ≤ M := hM
    have hle : hScale L M i ≤ M * hScale L M i := Nat.le_mul_of_pos_left _ hpos
    rw [mul_hScale_eq] at hle
    exact_mod_cast hle
  have hpos : (0 : ℝ) < hScale L M i := by exact_mod_cast hScale_pos hL hM i
  calc
    Real.log (hScale L M i : ℝ) ≤ Real.log (((M : ℝ) * (L : ℝ)) ^ (2 ^ i)) :=
      Real.log_le_log hpos h1
    _ = ((2 ^ i : ℕ) : ℝ) * Real.log ((M : ℝ) * (L : ℝ)) := Real.log_pow _ _
    _ = (2 : ℝ) ^ i * Real.log ((M : ℝ) * (L : ℝ)) := by push_cast; rfl

/-- Stage count `T_0 = ceil(200 / eps)`. -/
def T0Param (K : ℕ) : ℕ := ⌈200 / epsParam K⌉₊

theorem T0Param_eq {K : ℕ} (hK : 1 ≤ K) : T0Param K = 2000000 * K := by
  unfold T0Param epsParam
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : 200 / (1 / (10 ^ 4 * (K : ℝ))) = ((2000000 * K : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hval, Nat.ceil_natCast]

/-- Pigeonhole stage selection (Section 3):
if `T_0 >= 200 / eps` stages have nonnegative costs summing to at most `2 * m`,
then some stage has cost at most `eps * m / 100`. -/
theorem pigeonhole_stage {T : ℕ} (hT : 0 < T) {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    (hT_ge : 200 / ε ≤ (T : ℝ)) (cost : Fin T → ℝ)
    (hsum : ∑ i : Fin T, cost i ≤ 2 * m) :
    ∃ i : Fin T, cost i ≤ ε * m / 100 := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hT⟩⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ cost hne
  refine ⟨i, ?_⟩
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have havg : (T : ℝ) * cost i ≤ 2 * m := by
    calc
      (T : ℝ) * cost i = ∑ _j : Fin T, cost i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin T, cost j := Finset.sum_le_sum fun j _ => hmin j (Finset.mem_univ j)
      _ ≤ 2 * m := hsum
  have h200 : 200 ≤ ε * (T : ℝ) := by
    rw [div_le_iff₀ hε] at hT_ge
    linarith
  have hle1 : cost i ≤ 2 * m / (T : ℝ) := (le_div_iff₀' hT_pos).mpr havg
  have hle2 : 2 * m / (T : ℝ) ≤ ε * m / 100 := by
    rw [div_le_div_iff₀ hT_pos (by positivity)]
    nlinarith
  exact hle1.trans hle2

/-- Weighted stage incidence bound: when each item `t` of nonnegative weight `w t` meets at most
`2` stages among `Fin T`, the total stage cost sum is at most `2 * sum_t w t`, so some stage has
cost at most `2 * (sum_t w t) / T`. -/
theorem weighted_stage_cut {B T : ℕ} (hT : 0 < T) (w : Fin B → ℝ) (hw : ∀ t, 0 ≤ w t)
    (meets : Fin B → Finset (Fin T)) (hdeg : ∀ t, (meets t).card ≤ 2) :
    ∃ j : Fin T, (T : ℝ) * (∑ t ∈ Finset.univ.filter (fun t => j ∈ meets t), w t) ≤
      2 * ∑ t, w t := by
  let cost (j : Fin T) : ℝ := ∑ t ∈ Finset.univ.filter (fun t => j ∈ meets t), w t
  have hsum : ∑ j : Fin T, cost j ≤ 2 * ∑ t, w t := by
    have hswap : ∑ j : Fin T, cost j = ∑ t : Fin B, ((meets t).card : ℝ) * w t := by
      unfold cost
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      congr 1
      ext j
      simp
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h2 : ((meets t).card : ℝ) ≤ 2 := by exact_mod_cast hdeg t
    exact mul_le_mul_of_nonneg_right h2 (hw t)
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hT⟩⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ cost hne
  refine ⟨j, ?_⟩
  calc
    (T : ℝ) * cost j = ∑ _i : Fin T, cost j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin T, cost i := Finset.sum_le_sum fun i _ => hmin i (Finset.mem_univ i)
    _ ≤ 2 * ∑ t, w t := hsum

/-! ## Nested Young-diagram shell removal content identities (C (7)-(8)) -/

/-- Total content sum `sum_{row i, col j < shape_i} (j - i)` of a Young diagram represented as
a list of row lengths. -/
def shapeContent (shape : List ℕ) : ℤ :=
  (shape.zipIdx.map fun ⟨w, i⟩ => ((w.choose 2 : ℕ) : ℤ) - (i : ℤ) * (w : ℤ)).sum

/-- Total box count of a Young diagram. -/
def shapeSize (shape : List ℕ) : ℕ := shape.sum

private lemma shapeContent_shift (shape : List ℕ) (k : ℕ) :
    (shape.zipIdx k |>.map fun ⟨w, i⟩ => ((w.choose 2 : ℕ) : ℤ) - (i : ℤ) * (w : ℤ)).sum =
      shapeContent shape - (k : ℤ) * (shapeSize shape : ℤ) := by
  induction shape generalizing k with
  | nil => simp [shapeContent, shapeSize]
  | cons w rest ih =>
    have h0 : shapeContent (w :: rest) =
        ((w.choose 2 : ℕ) : ℤ) + (shapeContent rest - (shapeSize rest : ℤ)) := by
      unfold shapeContent
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.cast_zero, zero_mul, sub_zero]
      rw [ih 1]
      have hdef : (List.map (fun x : ℕ × ℕ => ((x.1.choose 2 : ℕ) : ℤ) - (x.2 : ℤ) * (x.1 : ℤ))
          (rest.zipIdx 0)).sum = shapeContent rest := rfl
      rw [hdef]
      ring
    have hsz : (shapeSize (w :: rest) : ℤ) = (w : ℤ) + (shapeSize rest : ℤ) := by
      simp [shapeSize]
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    rw [ih (k + 1), h0, hsz]
    push_cast
    ring

/-- Removing the first row of a Young diagram changes total content by
`choose(w, 2) - |rest|` (corresponding to `sign = +1`). -/
theorem shapeContent_remove_first_row (w : ℕ) (rest : List ℕ) :
    shapeContent (w :: rest) - shapeContent rest - ((w.choose 2 : ℕ) : ℤ) =
      -(shapeSize rest : ℤ) := by
  have h : shapeContent (w :: rest) =
      ((w.choose 2 : ℕ) : ℤ) + (shapeContent rest - (shapeSize rest : ℤ)) := by
    unfold shapeContent
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.cast_zero, zero_mul, sub_zero]
    rw [shapeContent_shift rest 1]
    have hdef : (List.map (fun x : ℕ × ℕ => ((x.1.choose 2 : ℕ) : ℤ) - (x.2 : ℤ) * (x.1 : ℤ))
        (rest.zipIdx 0)).sum = shapeContent rest := rfl
    rw [hdef]
    ring
  linarith

/-- Removing the first column (all rows positive, decreasing each row length by 1) changes
total content by `-choose(len, 2) + |nxt|` (corresponding to `sign = -1`). -/
theorem shapeContent_remove_first_col (shape : List ℕ) (hpos : ∀ w ∈ shape, 1 ≤ w) :
    let nxt := shape.map (· - 1)
    shapeContent shape - shapeContent nxt + ((shape.length.choose 2 : ℕ) : ℤ) =
      (shapeSize nxt : ℤ) := by
  induction shape with
  | nil => simp [shapeContent, shapeSize]
  | cons w rest ih =>
    have hw : 1 ≤ w := hpos w (by simp)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have ih' := ih hrest
    dsimp only at ih' ⊢
    have hrow1 := shapeContent_remove_first_row w rest
    have hrow2 := shapeContent_remove_first_row (w - 1) (rest.map (· - 1))
    have hchoose_w : ((w.choose 2 : ℕ) : ℤ) - (((w - 1).choose 2 : ℕ) : ℤ) = ((w - 1 : ℕ) : ℤ) := by
      cases w with
      | zero => omega
      | succ m =>
        rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
        ring
    have hchoose_len : (((rest.length + 1).choose 2 : ℕ) : ℤ) =
        ((rest.length.choose 2 : ℕ) : ℤ) + (rest.length : ℤ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have hsize : (shapeSize rest : ℤ) - (shapeSize (rest.map (· - 1)) : ℤ) = (rest.length : ℤ) := by
      clear hrow1 hrow2 ih' ih hchoose_w hchoose_len hpos hw
      induction rest with
      | nil => simp [shapeSize]
      | cons a tl iht =>
        have ha : 1 ≤ a := hrest a (by simp)
        have htl := iht (fun x hx => hrest x (by simp [hx]))
        simp only [List.map_cons, List.length_cons, shapeSize, List.sum_cons, Nat.cast_add,
          Nat.cast_one] at htl ⊢
        have hsub : (a : ℤ) - ((a - 1 : ℕ) : ℤ) = 1 := by omega
        linarith
    have hsz_cons : (shapeSize ((w - 1) :: rest.map (· - 1)) : ℤ) =
        ((w - 1 : ℕ) : ℤ) + (shapeSize (rest.map (· - 1)) : ℤ) := by
      simp [shapeSize]
    simp only [List.map_cons, List.length_cons]
    rw [hsz_cons]
    linarith

/-! ## Section 3 Eq. (6) slot failure probability and Eq. (7)-(8) trace/Markov bounds -/

/-- Slot failure probability bound (Eq. 6):
if `s = 3 * p / (h + 1)`, non-repeating odd triples contribute at most `(6 * l)^3` slots,
and pair-plus-residual occurrences contribute at most `(6 * l)^2 * s` slots, then the
combined non-useful slot fraction is at most `216 * l^3 / p + 108 * l^2 / h`. -/
theorem slot_failure_prob_bound {p l h : ℕ} (hp : 0 < p) (hh : 0 < h)
    {badTriples badPairs : ℕ}
    (ht : badTriples ≤ (6 * l) ^ 3)
    (hpr : badPairs ≤ (6 * l) ^ 2 * (3 * p / (h + 1))) :
    ((badTriples + badPairs : ℕ) : ℝ) / (p : ℝ) ≤
      216 * (l : ℝ) ^ 3 / (p : ℝ) + 108 * (l : ℝ) ^ 2 / (h : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ht' : (badTriples : ℝ) ≤ 216 * (l : ℝ) ^ 3 := by
    have : (badTriples : ℝ) ≤ ((6 * l) ^ 3 : ℕ) := by exact_mod_cast ht
    push_cast at this
    linarith
  have hs' : ((3 * p / (h + 1) : ℕ) : ℝ) ≤ 3 * (p : ℝ) / (h : ℝ) := by
    have h1 : ((3 * p / (h + 1) : ℕ) : ℝ) ≤ (3 * p : ℝ) / ((h + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (3 * p) (h + 1)
    have h2 : (3 * (p : ℝ)) / ((h + 1 : ℕ) : ℝ) ≤ 3 * (p : ℝ) / (h : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hh'
      push_cast; linarith
    exact h1.trans h2
  have hpr' : (badPairs : ℝ) ≤ 108 * (l : ℝ) ^ 2 * (p : ℝ) / (h : ℝ) := by
    have h1 : (badPairs : ℝ) ≤ ((6 * l) ^ 2 : ℕ) * ((3 * p / (h + 1) : ℕ) : ℝ) := by
      exact_mod_cast hpr
    calc
      (badPairs : ℝ) ≤ ((6 * l) ^ 2 : ℕ) * (3 * (p : ℝ) / (h : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
      _ = 108 * (l : ℝ) ^ 2 * (p : ℝ) / (h : ℝ) := by push_cast; ring
  rw [Nat.cast_add, add_div]
  refine add_le_add (div_le_div_of_nonneg_right ht' hp'.le) ?_
  calc
    (badPairs : ℝ) / (p : ℝ) ≤ (108 * (l : ℝ) ^ 2 * (p : ℝ) / (h : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_right hpr' hp'.le
    _ = 108 * (l : ℝ) ^ 2 / (h : ℝ) := by field_simp

/-- PSD leading eigencomponent truncation bound (Section 3):
for any positive semidefinite matrix `V` with `tr V <= 1`, the trace remaining after
keeping only its leading eigenvalue `lambda_max` satisfies
`tr V - lambda_max <= sqrt ((tr V)^2 - tr (V^2))`. -/
theorem psd_discarded_trace_le_sqrt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {V : Matrix n n ℂ} (hV : V.PosSemidef) (htr : V.trace.re ≤ 1) :
    let eigs := hV.isHermitian.eigenvalues₀
    let top := eigs ⟨0, Fintype.card_pos⟩
    V.trace.re - top ≤ Real.sqrt ((V.trace.re) ^ 2 - (V * V).trace.re) := by
  intro eigs top
  have hnn : ∀ i, 0 ≤ eigs i := fun i => by
    have heq : eigs i = hV.isHermitian.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) := by
      simp [eigs, Matrix.IsHermitian.eigenvalues]
    rw [heq]
    exact hV.eigenvalues_nonneg _
  have htop : ∀ i, eigs i ≤ top := fun i =>
    hV.isHermitian.eigenvalues₀_antitone (Fin.zero_le i)
  have htr_eq : V.trace.re = ∑ i, eigs i := by
    have h1 := hV.isHermitian.trace_eq_sum_eigenvalues
    have hre : V.trace.re = ∑ i, hV.isHermitian.eigenvalues i := by
      rw [h1]
      simp [Complex.re_sum]
    rw [hre]
    unfold Matrix.IsHermitian.eigenvalues
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl
  have hsq_eq : (V * V).trace.re = ∑ i, eigs i ^ 2 := by
    have hspec := hV.isHermitian.spectral_theorem
    set U := hV.isHermitian.eigenvectorUnitary
    set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues)
    have hVV : V * V = (U : Matrix n n ℂ) * (D * D) * (star U : Matrix n n ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      calc
        ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ) * D * (star U : Matrix n n ℂ))
            = (U : Matrix n n ℂ) * D * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                D * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * (D * D) * (star U : Matrix n n ℂ) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    have htr2 : (V * V).trace = (D * D).trace := by
      rw [hVV, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [htr2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have hpt : ∀ i : n, ((hV.isHermitian.eigenvalues i : ℂ) *
        (hV.isHermitian.eigenvalues i : ℂ)).re = (hV.isHermitian.eigenvalues i) ^ 2 := by
      intro i; norm_cast; rw [sq]
    simp_rw [hpt]
    unfold Matrix.IsHermitian.eigenvalues
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl
  have htr_nn : 0 ≤ V.trace.re := by rw [htr_eq]; exact Finset.sum_nonneg fun i _ => hnn i
  have hrem_nn : 0 ≤ V.trace.re - top := by
    rw [htr_eq]
    have hle : top ≤ ∑ i, eigs i :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _)
    linarith
  have htr2_le : (V * V).trace.re ≤ top * V.trace.re := by
    rw [hsq_eq, htr_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (htop i) (hnn i)
  have hsq_le : (V.trace.re - top) ^ 2 ≤ (V.trace.re) ^ 2 - (V * V).trace.re := by
    have h1 : (V.trace.re - top) ^ 2 ≤ (V.trace.re - top) * V.trace.re := by
      have : V.trace.re - top ≤ V.trace.re := by linarith [hnn ⟨0, Fintype.card_pos⟩]
      nlinarith
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Quantitative Markov concentration (Section 3, Eqs. 7-8):
On any probability space `(Ω, μ)`, given nonnegative random variables `disc` (weighted discarded
mass) and `errSq` (`||D_all - diag(N_i/p)||_F^2`) with small expectations
`E[disc] <= (eps * m) / 8` and `E[errSq] <= (eps * m / 4)^2 / 4`, the good event
`{disc <= eps * m / 2} ∩ {errSq <= (eps * m / 4)^2}` has probability at least `1 / 2`. -/
theorem markov_concentration_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {disc errSq : Ω → ℝ} {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hd_nn : ∀ ω, 0 ≤ disc ω) (he_nn : ∀ ω, 0 ≤ errSq ω)
    (hd_int : Integrable disc μ) (he_int : Integrable errSq μ)
    (hd_exp : ∫ ω, disc ω ∂μ ≤ ε * m / 8)
    (he_exp : ∫ ω, errSq ω ∂μ ≤ (ε * m / 4) ^ 2 / 4) :
    (1 / 2 : ENNReal) ≤
      μ {ω | disc ω ≤ ε * m / 2 ∧ errSq ω ≤ (ε * m / 4) ^ 2} := by
  have hgood_compl :
      {ω | disc ω ≤ ε * m / 2 ∧ errSq ω ≤ (ε * m / 4) ^ 2}ᶜ ⊆
        {ω | ε * m / 2 ≤ disc ω} ∪ {ω | (ε * m / 4) ^ 2 ≤ errSq ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hω
    rcases hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hmarkov1 : μ {ω | ε * m / 2 ≤ disc ω} ≤ ENNReal.ofReal (1 / 4) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hd_nn) hd_int (ε * m / 2)
    have hpos : 0 < ε * m / 2 := by positivity
    have hreal : (μ {ω | ε * m / 2 ≤ disc ω}).toReal ≤ 1 / 4 := by
      have h2 : (ε * m / 2) * (μ {ω | ε * m / 2 ≤ disc ω}).toReal ≤ ε * m / 8 :=
        h1.trans hd_exp
      nlinarith
    have hfin : μ {ω | ε * m / 2 ≤ disc ω} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmarkov2 : μ {ω | (ε * m / 4) ^ 2 ≤ errSq ω} ≤ ENNReal.ofReal (1 / 4) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ he_nn) he_int ((ε * m / 4) ^ 2)
    have hpos : 0 < (ε * m / 4) ^ 2 := by positivity
    have hreal : (μ {ω | (ε * m / 4) ^ 2 ≤ errSq ω}).toReal ≤ 1 / 4 := by
      have h2 : (ε * m / 4) ^ 2 * (μ {ω | (ε * m / 4) ^ 2 ≤ errSq ω}).toReal ≤
          (ε * m / 4) ^ 2 / 4 := h1.trans he_exp
      nlinarith
    have hfin : μ {ω | (ε * m / 4) ^ 2 ≤ errSq ω} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  set G := {ω | disc ω ≤ ε * m / 2 ∧ errSq ω ≤ (ε * m / 4) ^ 2}
  have hcompl_le : μ Gᶜ ≤ ENNReal.ofReal (1 / 2) := by
    calc
      μ Gᶜ ≤ μ ({ω | ε * m / 2 ≤ disc ω} ∪ {ω | (ε * m / 4) ^ 2 ≤ errSq ω}) :=
        measure_mono hgood_compl
      _ ≤ μ {ω | ε * m / 2 ≤ disc ω} + μ {ω | (ε * m / 4) ^ 2 ≤ errSq ω} :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hmarkov1 hmarkov2
      _ = ENNReal.ofReal (1 / 2) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have huniv : (1 : ENNReal) ≤ μ G + μ Gᶜ := by
    calc
      (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ G + μ Gᶜ := measure_union_le _ _
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [hhalf]
  have hsum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hlt : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤ μ G + ENNReal.ofReal (1 / 2) := by
    calc
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := hsum
      _ ≤ μ G + μ Gᶜ := huniv
      _ ≤ μ G + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hcompl_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hlt

/-- Pointwise consequence on the good Markov event (Section 3, Eq. 8):
If `0 <= D_* <= D_all`, `||D_all - diag(N/p)||_F <= eps * m / 4`, `N_i / p <= m`,
`sum w_i (N_i / p) >= m - sigma`, `sigma <= eps * m / 4`, and the weighted discarded mass
`sum w_i (D_all - D_*)_{ii} <= eps * m / 2`, then:
1. `D_* <= m * (1 + eps) • 1` (in Loewner order), and
2. `sum w_i (D_*)_{ii}.re >= (1 - eps) * m`. -/
theorem good_event_eq8 {I : Type*} [Fintype I] [DecidableEq I]
    {Dstar Dall : Matrix I I ℂ} {N w : I → ℝ} {ε m σ : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hw : InSimplex w)
    (hDstar_le : Dstar ≤ Dall)
    (hDall_herm : Dall.IsHermitian)
    (hN_le : ∀ i, N i ≤ m)
    (hN_wt : m - σ ≤ ∑ i, w i * N i)
    (hσ_le : σ ≤ ε * m / 4)
    (hdisc : ∑ i, w i * (Dall i i - Dstar i i).re ≤ ε * m / 2)
    (herr : ∑ i, ∑ j, ‖Dall i j - (Matrix.diagonal (fun k => (N k : ℂ))) i j‖ ^ 2 ≤
      (ε * m / 4) ^ 2) :
    Dstar ≤ ((m * (1 + ε) : ℝ) : ℂ) • (1 : Matrix I I ℂ) ∧
      (1 - ε) * m ≤ ∑ i, w i * (Dstar i i).re := by
  set E : Matrix I I ℂ := Dall - Matrix.diagonal (fun k => (N k : ℂ))
  have hE_herm : E.IsHermitian := by
    apply Matrix.IsHermitian.sub hDall_herm
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; simp [Matrix.diagonal_apply]
  -- Entrywise bound |E i i| <= eps * m / 4
  have herrE : ∑ k : I, ∑ j : I, ‖E k j‖ ^ 2 ≤ (ε * m / 4) ^ 2 := herr
  have hE_diag : ∀ i, |(E i i).re| ≤ ε * m / 4 := by
    intro i
    have hsq : ‖E i i‖ ^ 2 ≤ (ε * m / 4) ^ 2 := by
      have h1 : ‖E i i‖ ^ 2 ≤ ∑ j : I, ‖E i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : I => ‖E i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : ∑ j : I, ‖E i j‖ ^ 2 ≤ ∑ k : I, ∑ j : I, ‖E k j‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : I => ∑ j : I, ‖E k j‖ ^ 2)
          (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact (h1.trans h2).trans herrE
    have hpos_rhs : 0 ≤ ε * m / 4 := by positivity
    have hnorm : ‖E i i‖ ≤ ε * m / 4 := by nlinarith [norm_nonneg (E i i)]
    exact (Complex.abs_re_le_norm (E i i)).trans hnorm
  constructor
  · -- Operator bound: E <= (eps * m / 4) • 1 and diag(N) <= m • 1
    have hE_le : E ≤ ((ε * m / 4 : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
      rw [Matrix.le_iff]
      have hsub_herm : (((ε * m / 4 : ℝ) : ℂ) • (1 : Matrix I I ℂ) - E).IsHermitian := by
        apply Matrix.IsHermitian.sub _ hE_herm
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsub_herm, fun x => ?_⟩
      -- ⟨x, E x⟩ <= ||E||_F * ||x||^2 <= (eps*m/4) * ||x||^2
      have hxnorm : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hbound : (star x ⬝ᵥ E *ᵥ x).re ≤ (ε * m / 4) * ∑ i, ‖x i‖ ^ 2 := by
        have hcs1 : ‖star x ⬝ᵥ E *ᵥ x‖ ≤
            Real.sqrt (∑ i, ∑ j, ‖E i j‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) := by
          have hexp : star x ⬝ᵥ E *ᵥ x = ∑ i, ∑ j, E i j * (star (x i) * x j) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hexp]
          have htri : ‖∑ i, ∑ j, E i j * (star (x i) * x j)‖ ≤
              ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) := by
            calc
              ‖∑ i, ∑ j, E i j * (star (x i) * x j)‖
                  ≤ ∑ i, ‖∑ j, E i j * (star (x i) * x j)‖ := norm_sum_le _ _
              _ ≤ ∑ i, ∑ j, ‖E i j * (star (x i) * x j)‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
              _ = ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_mul, norm_star]
          -- Cauchy-Schwarz over I × I
          have hprod_sum : ∑ p : I × I, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) ≤
              Real.sqrt (∑ p : I × I, ‖E p.1 p.2‖ ^ 2) *
                Real.sqrt (∑ p : I × I, (‖x p.1‖ * ‖x p.2‖) ^ 2) := by
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
              (fun p => ‖E p.1 p.2‖) (fun p => ‖x p.1‖ * ‖x p.2‖)
            have h1 : 0 ≤ ∑ p : I × I, ‖E p.1 p.2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            calc
              _ ≤ Real.sqrt ((∑ p : I × I, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖)) ^ 2) :=
                Real.le_sqrt_of_sq_le le_rfl
              _ ≤ Real.sqrt ((∑ p : I × I, ‖E p.1 p.2‖ ^ 2) *
                    (∑ p : I × I, (‖x p.1‖ * ‖x p.2‖) ^ 2)) := Real.sqrt_le_sqrt hsq
              _ = _ := Real.sqrt_mul h1 _
          have hE_eq : ∑ p : I × I, ‖E p.1 p.2‖ ^ 2 = ∑ i, ∑ j, ‖E i j‖ ^ 2 :=
            Fintype.sum_prod_type _
          have hx_eq : ∑ p : I × I, (‖x p.1‖ * ‖x p.2‖) ^ 2 = (∑ i, ‖x i‖ ^ 2) ^ 2 := by
            rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hpair : ∑ p : I × I, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) =
              ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) := Fintype.sum_prod_type _
          rw [hpair, hE_eq, hx_eq, Real.sqrt_sq hxnorm] at hprod_sum
          exact htri.trans hprod_sum
        have hEfrob : Real.sqrt (∑ i, ∑ j, ‖E i j‖ ^ 2) ≤ ε * m / 4 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, herr⟩
        exact (Complex.re_le_norm _).trans (hcs1.trans (mul_le_mul_of_nonneg_right hEfrob hxnorm))
      have hdot_one : star x ⬝ᵥ (((ε * m / 4 : ℝ) : ℂ) • (1 : Matrix I I ℂ)) *ᵥ x =
          (((ε * m / 4) * ∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hHerm_im : (star x ⬝ᵥ E *ᵥ x).im = 0 := by
        have hconj : star (star x ⬝ᵥ E *ᵥ x) = star x ⬝ᵥ E *ᵥ x := by
          simp only [dotProduct, Matrix.mulVec, star_sum, Finset.mul_sum, star_mul', star_star,
            Pi.star_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (E j i) = E i j := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hE_herm i) j
          rw [hij]
          ring
        have him := congrArg Complex.im hconj
        simp only [RCLike.star_def, Complex.conj_im] at him
        linarith
      rw [Matrix.sub_mulVec, dotProduct_sub, hdot_one]
      rw [Complex.nonneg_iff]
      constructor
      · simp only [Complex.sub_re, Complex.ofReal_re]
        linarith
      · simp only [Complex.sub_im, Complex.ofReal_im, hHerm_im, sub_zero]
    have hdiag_le : Matrix.diagonal (fun k => (N k : ℂ)) ≤ (m : ℂ) • (1 : Matrix I I ℂ) := by
      rw [Matrix.le_iff]
      have eq : (m : ℂ) • (1 : Matrix I I ℂ) - Matrix.diagonal (fun k => (N k : ℂ)) =
          Matrix.diagonal (fun k => ((m - N k : ℝ) : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [eq]
      exact Matrix.PosSemidef.diagonal fun i => by simpa [Complex.nonneg_iff] using sub_nonneg.mpr (hN_le i)
    have hDall_le : Dall ≤ ((m * (1 + ε) : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
      have h1 : Dall = Matrix.diagonal (fun k => (N k : ℂ)) + E := by simp [E]
      rw [h1]
      have hsum := add_le_add hdiag_le hE_le
      have hcap : (m : ℂ) • (1 : Matrix I I ℂ) + ((ε * m / 4 : ℝ) : ℂ) • (1 : Matrix I I ℂ) ≤
          ((m * (1 + ε) : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
        rw [← add_smul, Matrix.le_iff, ← sub_smul]
        have hpos : (0 : ℝ) ≤ m * (1 + ε) - (m + ε * m / 4) := by nlinarith
        have hcmplx : ((m * (1 + ε) : ℝ) : ℂ) - ((m : ℂ) + ((ε * m / 4 : ℝ) : ℂ)) =
            ((m * (1 + ε) - (m + ε * m / 4) : ℝ) : ℂ) := by push_cast; ring
        rw [hcmplx]
        exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
          (Complex.nonneg_iff.mpr ⟨by simpa using hpos, by simp⟩)
      exact hsum.trans hcap
    exact hDstar_le.trans hDall_le
  · -- Weighted trace lower bound: sum w_i (D_*)_{ii}.re >= (1 - eps) * m
    have hdiff_all : ∑ i, w i * (N i - (Dall i i).re) ≤ ε * m / 4 := by
      calc
        ∑ i, w i * (N i - (Dall i i).re)
            ≤ ∑ i, w i * (ε * m / 4) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
          have hEi : (E i i).re = (Dall i i).re - N i := by simp [E]
          have habs := hE_diag i
          rw [hEi] at habs
          linarith [(abs_le.mp habs).1]
        _ = (∑ i, w i) * (ε * m / 4) := (Finset.sum_mul _ _ _).symm
        _ = ε * m / 4 := by rw [hw.2, one_mul]
    have hsplit : ∑ i, w i * N i - ∑ i, w i * (Dstar i i).re =
        ∑ i, w i * (N i - (Dall i i).re) + ∑ i, w i * (Dall i i - Dstar i i).re := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.sub_re]
      ring
    linarith

end SecantQuant
