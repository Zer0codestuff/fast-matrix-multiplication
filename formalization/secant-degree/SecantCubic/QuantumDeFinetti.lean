import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Exchangeable-State (Quantum de Finetti) Representation on a Single Compact Kernel Space

Unconditional formalization of the exchangeable-state representation theorem from Section 5:
- Explicit informationally complete POVM `{E_0, E_{a,b}}` on `Fin D` (`D² + 1` effects)
  with exact linear reconstruction `reconMat` and explicit dual expansion of every matrix
- Exchangeable sampling collision bound (`O(b² / N)`) between sampling with and without
  replacement on `Fin N → M`
- Uniform convergence of multivariate Bernstein polynomials on the compact simplex `Δ M`
- Finite-dimensional Quantum de Finetti (`finite_quantum_de_finetti`): every limit of
  `b`-site marginals of permutation-invariant `N`-site density matrices is a mixture of
  `A^{⊗ b}` over a Borel probability measure on density matrices
- Single-space nested Quantum de Finetti (`nested_quantum_de_finetti`): embeds increasing
  truncations `F L ⊆ α` into the single compact second-countable Hausdorff space
  `SubStateSpace α` of sub-normalized positive kernels on countable `α`, producing ONE
  Borel probability measure `μ` via sequential Banach-Alaoglu + Riesz-Markov-Kakutani
- Second-countable support lemma (`exists_support_point`, `integral_pos_of_support_point`)
  allowing single-point extraction without measurable selection.
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix Filter Topology MeasureTheory CompactlySupportedContinuousMap TopologicalSpace
open scoped Classical ComplexConjugate ComplexOrder ENNReal CompactlySupported

namespace QuantumDeFinetti

/-! ## Second-Countable Support Point Extraction -/

/-- Topological support of a Borel measure `μ`: points every open neighborhood of which has
positive measure. -/
def topSupport {K : Type*} [TopologicalSpace K] [MeasurableSpace K] (μ : Measure K) : Set K :=
  { x : K | ∀ U : Set K, IsOpen U → x ∈ U → 0 < μ U }

theorem ae_mem_topSupport {K : Type*} [TopologicalSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] (μ : Measure K) :
    ∀ᵐ x ∂μ, x ∈ topSupport μ := by
  rw [ae_iff]
  let B := TopologicalSpace.countableBasis K
  let Z : Set (Set K) := { U ∈ B | μ U = 0 }
  have hsub : { x : K | x ∉ topSupport μ } ⊆ ⋃ U ∈ Z, U := by
    intro x hx
    simp only [Set.mem_setOf_eq, topSupport, not_forall, not_lt, nonpos_iff_eq_zero] at hx
    obtain ⟨V, hVopen, hxV, hV0⟩ := hx
    obtain ⟨U, hUB, hxU, hUV⟩ :=
      (TopologicalSpace.isBasis_countableBasis K).exists_subset_of_mem_open hxV hVopen
    have hU0 : μ U = 0 := le_antisymm ((measure_mono hUV).trans hV0.le) bot_le
    exact Set.mem_biUnion ⟨hUB, hU0⟩ hxU
  have hZcount : Z.Countable := (TopologicalSpace.countable_countableBasis K).mono fun _ h => h.1
  have hnull : μ (⋃ U ∈ Z, U) = 0 :=
    (measure_biUnion_null_iff hZcount).mpr fun U hU => hU.2
  exact measure_mono_null hsub hnull

/-- Given a Borel probability measure `μ` on a second-countable space `K` and a full-measure
property `E`, there exists a point `x₀ ∈ E ∩ topSupport μ`. -/
theorem exists_support_point {K : Type*} [TopologicalSpace K]
    [SecondCountableTopology K] [MeasurableSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {E : Set K} (hE : ∀ᵐ x ∂μ, x ∈ E) :
    ∃ x₀ ∈ E, x₀ ∈ topSupport μ := by
  have hboth : ∀ᵐ x ∂μ, x ∈ E ∧ x ∈ topSupport μ := hE.and (ae_mem_topSupport μ)
  obtain ⟨x₀, hxE, hxS⟩ := hboth.exists
  exact ⟨x₀, hxE, hxS⟩

/-- A continuous nonnegative function positive at a support point has strictly positive integral. -/
theorem integral_pos_of_support_point {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {f : K → ℝ} (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    {x₀ : K} (hsupp : x₀ ∈ topSupport μ) (hpos : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  let U : Set K := { x : K | f x₀ / 2 < f x }
  have hUopen : IsOpen U := isOpen_lt continuous_const hcont
  have hx0U : x₀ ∈ U := by change f x₀ / 2 < f x₀; linarith
  have hUpos : 0 < μ U := hsupp U hUopen hx0U
  have hUreal : 0 < μ.real U := ENNReal.toReal_pos hUpos.ne' (measure_ne_top μ U)
  have hint : Integrable f μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : (f x₀ / 2) * μ.real U ≤ ∫ x in U, f x ∂μ := by
    have hconst : ∫ _ in U, (f x₀ / 2) ∂μ = (f x₀ / 2) * μ.real U := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ U)) hint.integrableOn
      hUopen.measurableSet fun x hx => le_of_lt hx
  have h2 : ∫ x in U, f x ∂μ ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hint (Eventually.of_forall hnn)
  have hprod : 0 < (f x₀ / 2) * μ.real U := mul_pos (half_pos hpos) hUreal
  linarith

/-! ## Weak-* Compactness + Riesz-Markov-Kakutani Probability Limits on Compact Metrizable Spaces -/

/-- Convert a bounded positive `WeakDual ℝ C(K, ℝ)` into a `PositiveLinearMap` on `C_c(K, ℝ)`. -/
def toCompactPosLinear {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) (hpos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := φ f.toContinuousMap
  map_add' f g := φ.map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := φ.map_smul c f.toContinuousMap
  monotone' f g hfg := by
    have hsub : 0 ≤ φ (g.toContinuousMap - f.toContinuousMap) :=
      hpos _ fun x => sub_nonneg.mpr (hfg x)
    rw [map_sub] at hsub
    linarith

/-- Build a continuous linear functional `StrongDual ℝ C(K, ℝ)` from a finite convex combination
of point evaluations `∑ w, p w • f (x w)`. -/
def discreteFunctional {K W : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype W]
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1) (x : W → K) :
    StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑ w, p w * f (x w)
      map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
    1
    (fun f => by
      rw [one_mul]
      calc
        |∑ w, p w * f (x w)| ≤ ∑ w, |p w * f (x w)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w, p w * |f (x w)| := by
          refine Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hp w)]
        _ ≤ ∑ w, p w * ‖f‖ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (x w)) (hp w)
        _ = (∑ w, p w) * ‖f‖ := (Finset.sum_mul ..).symm
        _ = ‖f‖ := by rw [hsum, one_mul])

theorem discreteFunctional_norm_le {K W : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype W]
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1) (x : W → K) :
    ‖discreteFunctional p hp hsum x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Any sequence of positive unit-norm functionals `Λ_n : StrongDual ℝ C(K, ℝ)` with `Λ_n 1 = 1`
on a compact second-countable Hausdorff space `K` has a subsequence converging weakly to
integration against a regular Borel probability measure `μ` on `K`. -/
theorem exists_weakStar_measure_limit {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (Λ : ℕ → StrongDual ℝ C(K, ℝ))
    (hnorm : ∀ n, ‖Λ n‖ ≤ 1)
    (hpos : ∀ n (f : C(K, ℝ)), (∀ x, 0 ≤ f x) → 0 ≤ Λ n f)
    (hone : ∀ n, Λ n (ContinuousMap.const K 1) = 1) :
    ∃ (φ : ℕ → ℕ) (μ : Measure K), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      ∀ f : C(K, ℝ), Tendsto (fun n => Λ (φ n) f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hcomp : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1) :=
    WeakDual.isSeqCompact_closedBall ℝ C(K, ℝ) (0 : StrongDual ℝ C(K, ℝ)) 1
  have hmem : ∀ n, WeakDual.toStrongDual.symm (Λ n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1 := by
    intro n
    rw [Set.mem_preimage, LinearEquiv.apply_symm_apply]
    exact (@mem_closedBall_zero_iff (StrongDual ℝ C(K, ℝ)) _ (Λ n) 1).mpr (hnorm n)
  obtain ⟨ψ, _, φ, hφ, hlim⟩ := hcomp hmem
  let L : StrongDual ℝ C(K, ℝ) := WeakDual.toStrongDual ψ
  have heval : ∀ f : C(K, ℝ), Tendsto (fun n => Λ (φ n) f) atTop (𝓝 (L f)) := by
    intro f
    have hcont := WeakDual.eval_continuous (𝕜 := ℝ) (E := C(K, ℝ)) f
    have h1 := (hcont.tendsto ψ).comp hlim
    simpa [L, Function.comp_def] using h1
  have hLpos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f := fun f hf =>
    ge_of_tendsto (heval f) (Eventually.of_forall fun n => hpos (φ n) f hf)
  have hLone : L (ContinuousMap.const K 1) = 1 :=
    tendsto_nhds_unique (heval (ContinuousMap.const K 1))
      (by simp only [hone]; exact tendsto_const_nhds)
  let Λpos : C_c(K, ℝ) →ₚ[ℝ] ℝ := toCompactPosLinear L hLpos
  let μ : Measure K := RealRMK.rieszMeasure Λpos
  have hint : ∀ f : C(K, ℝ), ∫ x, f x ∂μ = L f := fun f =>
    RealRMK.integral_rieszMeasure Λpos (continuousMapEquiv f)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 := hint (ContinuousMap.const K 1)
    rw [hLone] at h1
    simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    have hfin : μ Set.univ ≠ ⊤ := by
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λpos
        (f := continuousMapEquiv (ContinuousMap.const K 1))
        (fun _ => zero_le_one) (K := Set.univ) isCompact_univ (fun _ _ => rfl)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h1
  exact ⟨φ, μ, hφ, hprob, fun f => by rw [hint f]; exact heval f⟩

/-! ## Explicit Informationally Complete POVM on `Fin D` -/

section ExplicitPOVM

variable {D : ℕ}

/-- Explicit rank-1 matrix `v vᴴ`. -/
def rankOneMat {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ := fun i j => v i * conj (v j)

theorem rankOneMat_conjTranspose {ι : Type*} (v : ι → ℂ) : (rankOneMat v)ᴴ = rankOneMat v := by
  ext i j
  simp [rankOneMat, conjTranspose_apply, mul_comm]

theorem rankOneMat_dotProduct {ι : Type*} [Fintype ι] (v x : ι → ℂ) :
    star x ⬝ᵥ (rankOneMat v *ᵥ x) =
      conj (∑ i, conj (v i) * x i) * (∑ i, conj (v i) * x i) := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat, Pi.star_apply, RCLike.star_def,
    map_sum, map_mul, starRingEnd_self_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem rankOneMat_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (rankOneMat v).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  rw [rankOneMat_dotProduct, mul_comm, Complex.mul_conj]
  exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩

theorem rankOneMat_trace_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * rankOneMat v).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, RCLike.star_def]
  simp only [rankOneMat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem rankOneMat_quad_le {ι : Type*} [Fintype ι] (v x : ι → ℂ) :
    (star x ⬝ᵥ (rankOneMat v *ᵥ x)).re ≤
      (∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (x i)) := by
  rw [rankOneMat_dotProduct, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hcs : Complex.normSq (∑ i, conj (v i) * x i) ≤
      (∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (x i)) := by
    have hdiff : 0 ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (v i * x j - v j * x i) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, Complex.normSq (v i * x j - v j * x i) =
        2 * ((∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (x i)) -
          Complex.normSq (∑ i, conj (v i) * x i)) := by
      have hC : ((∑ i : ι, ∑ j : ι, Complex.normSq (v i * x j - v j * x i) : ℝ) : ℂ) =
          (2 : ℂ) * (((∑ i, Complex.normSq (v i) : ℝ) : ℂ) * ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) -
            ((Complex.normSq (∑ i, conj (v i) * x i) : ℝ) : ℂ)) := by
        simp only [Complex.ofReal_sum, ← Complex.mul_conj]
        simp only [map_sub, map_mul, map_sum, starRingEnd_self_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        have h1 : ∀ i j : ι,
            (v i * x j - v j * x i) * (conj (v i) * conj (x j) - conj (v j) * conj (x i)) =
            (v i * conj (v i)) * (x j * conj (x j)) + (v j * conj (v j)) * (x i * conj (x i)) -
            (conj (v i) * x i) * (v j * conj (x j)) - (v i * conj (x i)) * (conj (v j) * x j) := by
          intro i j; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ i : ι, ∑ j : ι, (v j * conj (v j)) * (x i * conj (x i)) =
            ∑ i : ι, ∑ j : ι, (v i * conj (v i)) * (x j * conj (x j)) := by
          rw [Finset.sum_comm]
        have hs2 : ∑ i : ι, ∑ j : ι, (v i * conj (x i)) * (conj (v j) * x j) =
            ∑ i : ι, ∑ j : ι, (conj (v i) * x i) * (v j * conj (x j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hs1, hs2]; ring
      exact_mod_cast hC
    linarith
  exact hcs

/-- The `D²` unit vectors indexed by `Fin D × Fin D`:
- `(a, a)`: `e_a`
- `(a, b)` with `a < b`: `(e_a + e_b) / √2`
- `(a, b)` with `b < a`: `(e_b + i e_a) / √2`. -/
def povmVec (p : Fin D × Fin D) (k : Fin D) : ℂ :=
  if p.1 = p.2 then
    if k = p.1 then 1 else 0
  else if p.1 < p.2 then
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0))
  else
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if k = p.2 then 1 else 0) + Complex.I * (if k = p.1 then 1 else 0))

theorem povmVec_normSq (p : Fin D × Fin D) : ∑ k : Fin D, Complex.normSq (povmVec p k) = 1 := by
  unfold povmVec
  by_cases h1 : p.1 = p.2
  · simp [h1]
  · by_cases h2 : p.1 < p.2
    · have hne : p.1 ≠ p.2 := h1
      simp only [if_neg h1, if_pos h2, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum]
      have hsum : ∑ k : Fin D, Complex.normSq ((if k = p.1 then (1 : ℂ) else 0) +
          (if k = p.2 then 1 else 0)) = 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
        have h0 : ∑ k ∈ (Finset.univ.erase p.1).erase p.2,
            Complex.normSq ((if k = p.1 then (1 : ℂ) else 0) + (if k = p.2 then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk2 := (Finset.mem_erase.mp hk).1
            have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1, hk2]
        rw [h0, add_zero, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]; norm_num
      rw [hsum]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      linarith
    · have hne : p.1 ≠ p.2 := h1
      simp only [if_neg h1, if_neg h2, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum]
      have hsum : ∑ k : Fin D, Complex.normSq ((if k = p.2 then (1 : ℂ) else 0) +
          Complex.I * (if k = p.1 then 1 else 0)) = 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
        have h0 : ∑ k ∈ (Finset.univ.erase p.1).erase p.2,
            Complex.normSq ((if k = p.2 then (1 : ℂ) else 0) + Complex.I * (if k = p.1 then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk2 := (Finset.mem_erase.mp hk).1
            have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1, hk2]
        rw [h0, add_zero, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]
        simp [Complex.normSq_I]; norm_num
      rw [hsum]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      linarith

/-- The `D² + 1` informationally complete POVM effects on `Fin D` (`D > 0`). -/
def povmE (D : ℕ) : Option (Fin D × Fin D) → Matrix (Fin D) (Fin D) ℂ
  | some p => (((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ) • rankOneMat (povmVec p)
  | none => 1 - ∑ p : Fin D × Fin D, (((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ) • rankOneMat (povmVec p)

theorem sum_povmE (D : ℕ) : ∑ m : Option (Fin D × Fin D), povmE D m = 1 := by
  rw [Fintype.sum_option]
  simp [povmE]

theorem povmE_posSemidef (D : ℕ) (m : Option (Fin D × Fin D)) : (povmE D m).PosSemidef := by
  cases m with
  | some p =>
    refine (rankOneMat_posSemidef (povmVec p)).smul ?_
    exact Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one (sq_nonneg _), rfl⟩
  | none =>
    rw [posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    have hHerm : (povmE D none)ᴴ = povmE D none := by
      simp only [povmE, conjTranspose_sub, conjTranspose_one, conjTranspose_sum,
        conjTranspose_smul, rankOneMat_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
    have him : (star x ⬝ᵥ (povmE D none *ᵥ x)).im = 0 :=
      (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hHerm x)
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    simp only [povmE, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul,
      Complex.sub_re, Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hnorm : (star x ⬝ᵥ x).re = ∑ k : Fin D, Complex.normSq (x k) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hnorm]
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp
    · have hD2 : (0 : ℝ) < (D ^ 2 : ℝ) := by positivity
      have hle : ∑ p : Fin D × Fin D, (1 / (D ^ 2 : ℝ)) * (star x ⬝ᵥ (rankOneMat (povmVec p) *ᵥ x)).re ≤
          ∑ _p : Fin D × Fin D, (1 / (D ^ 2 : ℝ)) * (∑ k : Fin D, Complex.normSq (x k)) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hq := rankOneMat_quad_le (povmVec p) x
        rwa [povmVec_normSq p, one_mul] at hq
      have hconst : ∑ _p : Fin D × Fin D, (1 / (D ^ 2 : ℝ)) * (∑ k : Fin D, Complex.normSq (x k)) =
          ∑ k : Fin D, Complex.normSq (x k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        have hcard : ((D * D : ℕ) : ℝ) = (D ^ 2 : ℝ) := by push_cast; ring
        rw [hcard, ← mul_assoc, mul_one_div_cancel hD2.ne', one_mul]
      linarith

/-- Explicit trace formulas for `A * rankOneMat (povmVec p)`. -/
theorem trace_mul_povmVec_diag (A : Matrix (Fin D) (Fin D) ℂ) (a : Fin D) :
    (A * rankOneMat (povmVec (a, a))).trace = A a a := by
  rw [rankOneMat_trace_mul]
  simp [dotProduct, Matrix.mulVec, povmVec]

theorem trace_mul_povmVec_lt (A : Matrix (Fin D) (Fin D) ℂ) {a b : Fin D} (hab : a < b) :
    (A * rankOneMat (povmVec (a, b))).trace =
      (1 / 2 : ℂ) * (A a a + A a b + A b a + A b b) := by
  rw [rankOneMat_trace_mul]
  have hne : a ≠ b := ne_of_lt hab
  have hsum : ∀ f : Fin D → ℂ,
      ∑ k : Fin D, f k * ((if k = a then (1 : ℂ) else 0) + (if k = b then 1 else 0)) = f a + f b := by
    intro f
    simp_rw [mul_add, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b)]
  have hvec : ∀ i : Fin D, (A *ᵥ povmVec (a, b)) i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A i a + A i b) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, povmVec, if_neg hne, if_pos hab]
    have h1 : ∀ k, A i k * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if k = a then 1 else 0) + (if k = b then 1 else 0))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A i k * ((if k = a then 1 else 0) + (if k = b then 1 else 0))) := by
      intro k; ring
    simp_rw [h1, ← Finset.mul_sum, hsum]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, hvec, povmVec, if_neg hne, if_pos hab,
    map_mul, Complex.conj_ofReal, map_add, apply_ite conj, map_one, map_zero]
  have h2 : ∀ k, ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if k = a then (1 : ℂ) else 0) + (if k = b then 1 else 0)) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A k a + A k b)) =
      (((1 / Real.sqrt 2) * (1 / Real.sqrt 2) : ℝ) : ℂ) *
        ((A k a + A k b) * ((if k = a then 1 else 0) + (if k = b then 1 else 0))) := by
    intro k; push_cast; ring
  simp_rw [h2, ← Finset.mul_sum, hsum]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]; push_cast; ring

theorem trace_mul_povmVec_gt (A : Matrix (Fin D) (Fin D) ℂ) {a b : Fin D} (hab : a < b) :
    (A * rankOneMat (povmVec (b, a))).trace =
      (1 / 2 : ℂ) * (A a a + Complex.I * A a b - Complex.I * A b a + A b b) := by
  rw [rankOneMat_trace_mul]
  have hne : b ≠ a := ne_of_gt hab
  have hnot : ¬ b < a := not_lt_of_gt hab
  have hsum1 : ∀ f : Fin D → ℂ,
      ∑ k : Fin D, f k * ((if k = a then (1 : ℂ) else 0) + Complex.I * (if k = b then 1 else 0)) =
      f a + Complex.I * f b := by
    intro f
    have hpt : ∀ k, f k * ((if k = a then (1 : ℂ) else 0) + Complex.I * (if k = b then 1 else 0)) =
        (if k = a then f k else 0) + Complex.I * (if k = b then f k else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b)]
  have hsum2 : ∀ f : Fin D → ℂ,
      ∑ k : Fin D, ((if k = a then (1 : ℂ) else 0) - Complex.I * (if k = b then 1 else 0)) * f k =
      f a - Complex.I * f b := by
    intro f
    have hpt : ∀ k, ((if k = a then (1 : ℂ) else 0) - Complex.I * (if k = b then 1 else 0)) * f k =
        (if k = a then f k else 0) - Complex.I * (if k = b then f k else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b)]
  have hvec : ∀ i : Fin D, (A *ᵥ povmVec (b, a)) i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A i a + Complex.I * A i b) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, povmVec, if_neg hne, if_neg hnot]
    have h1 : ∀ k, A i k * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if k = a then 1 else 0) + Complex.I * (if k = b then 1 else 0))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (A i k * ((if k = a then 1 else 0) + Complex.I * (if k = b then 1 else 0))) := by
      intro k; ring
    simp_rw [h1, ← Finset.mul_sum, hsum1]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, hvec, povmVec, if_neg hne, if_neg hnot,
    map_mul, Complex.conj_ofReal, map_add, Complex.conj_I, apply_ite conj, map_one, map_zero]
  have h2 : ∀ k, ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if k = a then (1 : ℂ) else 0) + -Complex.I * (if k = b then 1 else 0)) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A k a + Complex.I * A k b)) =
      (((1 / Real.sqrt 2) * (1 / Real.sqrt 2) : ℝ) : ℂ) *
        (((if k = a then (1 : ℂ) else 0) - Complex.I * (if k = b then 1 else 0)) *
          (A k a + Complex.I * A k b)) := by
    intro k; push_cast; ring
  simp_rw [h2, ← Finset.mul_sum, hsum2]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]; push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * (-A b b) * hI2

/-- Explicit linear reconstruction of a Hermitian matrix `reconMat D z` from `z : Option (Fin D × Fin D) → ℝ`. -/
def reconMat (D : ℕ) (z : Option (Fin D × Fin D) → ℝ) : Matrix (Fin D) (Fin D) ℂ := fun a b =>
  let d2 : ℝ := (D ^ 2 : ℝ)
  if a = b then ((d2 * z (some (a, a)) : ℝ) : ℂ)
  else if a < b then
    (((d2 * z (some (a, b)) - (d2 * z (some (a, a)) + d2 * z (some (b, b))) / 2) : ℝ) : ℂ) +
      Complex.I * (((((d2 * z (some (a, a)) + d2 * z (some (b, b))) / 2 - d2 * z (some (b, a))) : ℝ) : ℂ))
  else
    (((d2 * z (some (b, a)) - (d2 * z (some (b, b)) + d2 * z (some (a, a))) / 2) : ℝ) : ℂ) -
      Complex.I * (((((d2 * z (some (b, b)) + d2 * z (some (a, a))) / 2 - d2 * z (some (a, b))) : ℝ) : ℂ))

theorem reconMat_conjTranspose (D : ℕ) (z : Option (Fin D × Fin D) → ℝ) :
    (reconMat D z)ᴴ = reconMat D z := by
  ext a b
  simp only [conjTranspose_apply, reconMat]
  by_cases h1 : a = b
  · subst h1; simp
  · have h1' : b ≠ a := Ne.symm h1
    by_cases h2 : a < b
    · have h2' : ¬ b < a := not_lt_of_gt h2
      simp only [if_neg h1, if_neg h1', if_pos h2, if_neg h2', RCLike.star_def,
        map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · have h2' : b < a := lt_of_le_of_ne (not_lt.mp h2) h1'
      simp only [if_neg h1, if_neg h1', if_neg h2, if_pos h2', RCLike.star_def,
        map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring

/-- Exact POVM expectation identity: `Tr(reconMat D z * povmE D (some p)) = z (some p)`
IDENTICALLY for EVERY `z : Option (Fin D × Fin D) → ℝ` (`D > 0`)! -/
theorem trace_reconMat_povmE {D : ℕ} (hD : 0 < D) (z : Option (Fin D × Fin D) → ℝ)
    (p : Fin D × Fin D) :
    (reconMat D z * povmE D (some p)).trace = (z (some p) : ℂ) := by
  have hD2 : ((D ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [povmE, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rcases p with ⟨a, b⟩
  by_cases h1 : a = b
  · subst h1
    rw [trace_mul_povmVec_diag, reconMat, if_pos rfl]
    push_cast; field_simp [hD2]
  · by_cases h2 : a < b
    · rw [trace_mul_povmVec_lt _ h2]
      have h1' : b ≠ a := Ne.symm h1
      have h2' : ¬ b < a := not_lt_of_gt h2
      simp only [reconMat, if_pos rfl, if_neg h1, if_neg h1', if_pos h2, if_neg h2']
      push_cast; field_simp [hD2]; ring
    · have h2' : b < a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      have h1' : b ≠ a := Ne.symm h1
      rw [trace_mul_povmVec_gt _ h2']
      simp only [reconMat, if_pos rfl, if_neg h1, if_neg h1', if_pos h2', if_neg h2]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      have hnum : ((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) +
        Complex.I * (((D ^ 2 : ℂ) * (z (some (b, a)) : ℂ) - ((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) +
          (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) / 2) +
          Complex.I * (((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) + (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) / 2 -
            (D ^ 2 : ℂ) * (z (some (a, b)) : ℂ))) -
        Complex.I * (((D ^ 2 : ℂ) * (z (some (b, a)) : ℂ) - ((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) +
          (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) / 2) -
          Complex.I * (((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) + (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) / 2 -
            (D ^ 2 : ℂ) * (z (some (a, b)) : ℂ))) +
        (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) =
        2 * (D ^ 2 : ℂ) * (z (some (a, b)) : ℂ) := by
        linear_combination (2 * (((D ^ 2 : ℂ) * (z (some (b, b)) : ℂ) + (D ^ 2 : ℂ) * (z (some (a, a)) : ℂ)) / 2 -
          (D ^ 2 : ℂ) * (z (some (a, b)) : ℂ))) * hI2
      rw [hnum]
      field_simp [hD2]

/-- Explicit expansion of EVERY matrix unit `E_{ab}` as a linear combination of `povmE D (some p)`. -/
def unitCoeff (D : ℕ) (a b : Fin D) (p : Fin D × Fin D) : ℂ :=
  let d2 : ℂ := ((D ^ 2 : ℝ) : ℂ)
  if a = b then
    if p = (a, a) then d2 else 0
  else if a < b then
    (if p = (a, b) then d2 else 0) +
    (if p = (b, a) then Complex.I * d2 else 0) -
    (if p = (a, a) then ((1 + Complex.I) / 2) * d2 else 0) -
    (if p = (b, b) then ((1 + Complex.I) / 2) * d2 else 0)
  else
    (if p = (b, a) then d2 else 0) -
    (if p = (a, b) then Complex.I * d2 else 0) -
    (if p = (a, a) then ((1 - Complex.I) / 2) * d2 else 0) -
    (if p = (b, b) then ((1 - Complex.I) / 2) * d2 else 0)

theorem single_eq_sum_povmE {D : ℕ} (hD : 0 < D) (a b : Fin D) :
    Matrix.single a b (1 : ℂ) = ∑ p : Fin D × Fin D, unitCoeff D a b p • povmE D (some p) := by
  have hD2 : ((D : ℂ) ^ 2) ≠ 0 := by positivity
  have hscale : ∀ p : Fin D × Fin D, ((D ^ 2 : ℝ) : ℂ) • povmE D (some p) = rankOneMat (povmVec p) := by
    intro p; simp only [povmE, smul_smul]; push_cast; rw [mul_one_div_cancel hD2, one_smul]
  have hdiag : ∀ x : Fin D, rankOneMat (povmVec (x, x)) = Matrix.single x x (1 : ℂ) := by
    intro x; ext i j
    simp only [rankOneMat, povmVec, ite_eq_left rfl, Matrix.single_apply, eq_comm (a := x)]
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]
  have hlt : ∀ {x y : Fin D}, x < y →
      rankOneMat (povmVec (x, y)) =
        (1 / 2 : ℂ) • (Matrix.single x x 1 + Matrix.single x y 1 + Matrix.single y x 1 + Matrix.single y y 1) := by
    intro x y hxy
    have hne : x ≠ y := ne_of_lt hxy
    ext i j
    have hxi : (x = i) ↔ (i = x) := eq_comm
    have hyi : (y = i) ↔ (i = y) := eq_comm
    have hxj : (x = j) ↔ (j = x) := eq_comm
    have hyj : (y = j) ↔ (j = y) := eq_comm
    simp only [rankOneMat, povmVec, ite_eq_right hne, ite_eq_left hxy, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, map_add, apply_ite conj,
      map_one, map_zero, hxi, hyi, hxj, hyj]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      have h2 : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast h1
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using h2
    by_cases hi1 : i = x <;> by_cases hi2 : i = y <;> by_cases hj1 : j = x <;> by_cases hj2 : j = y
    all_goals first
      | (exfalso; exact hne (hi1.symm.trans hi2))
      | (exfalso; exact hne (hj1.symm.trans hj2))
      | (simp [hi1, hi2, hj1, hj2, hne, hne.symm, Complex.ofReal_inv, one_div]; try exact hsq)
  have hgt : ∀ {x y : Fin D}, x < y →
      rankOneMat (povmVec (y, x)) =
        (1 / 2 : ℂ) • (Matrix.single x x 1 - Complex.I • Matrix.single x y 1 +
          Complex.I • Matrix.single y x 1 + Matrix.single y y 1) := by
    intro x y hxy
    have hne : y ≠ x := ne_of_gt hxy
    have hnot : ¬ y < x := not_lt_of_gt hxy
    ext i j
    have hxi : (x = i) ↔ (i = x) := eq_comm
    have hyi : (y = i) ↔ (i = y) := eq_comm
    have hxj : (x = j) ↔ (j = x) := eq_comm
    have hyj : (y = j) ↔ (j = y) := eq_comm
    simp only [rankOneMat, povmVec, ite_eq_right hne, ite_eq_right hnot, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, map_add,
      Complex.conj_I, apply_ite conj, map_one, map_zero, hxi, hyi, hxj, hyj]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      have h2 : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast h1
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using h2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases hi1 : i = x <;> by_cases hi2 : i = y <;> by_cases hj1 : j = x <;> by_cases hj2 : j = y
    all_goals first
      | (exfalso; exact hne (hi2.symm.trans hi1))
      | (exfalso; exact hne (hj2.symm.trans hj1))
      | (simp [hi1, hi2, hj1, hj2, hne, hne.symm, Complex.ofReal_inv, one_div];
         try first
           | exact hsq
           | linear_combination Complex.I * hsq
           | linear_combination (-Complex.I) * hsq
           | linear_combination -(Complex.I * Complex.I) * hsq - (2 : ℂ)⁻¹ * hI2)
  unfold unitCoeff
  by_cases h1 : a = b
  · subst h1
    simp only [if_pos rfl, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hscale, hdiag]
  · by_cases h2 : a < b
    · simp only [if_neg h1, if_pos h2, sub_smul, add_smul, ite_smul, zero_smul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      have hmul : ∀ (c : ℂ) (p : Fin D × Fin D), (c * ((D ^ 2 : ℝ) : ℂ)) • povmE D (some p) =
          c • rankOneMat (povmVec p) := fun c p => by rw [mul_smul, hscale]
      rw [hscale, hmul, hmul, hmul, hlt h2, hgt h2, hdiag a, hdiag b]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((1 / 2 : ℂ) * Matrix.single a b (1 : ℂ) i j -
        (1 / 2 : ℂ) * Matrix.single b a (1 : ℂ) i j) * hI2
    · have h2' : b < a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      simp only [if_neg h1, if_neg h2, sub_smul, add_smul, ite_smul, zero_smul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      have hmul : ∀ (c : ℂ) (p : Fin D × Fin D), (c * ((D ^ 2 : ℝ) : ℂ)) • povmE D (some p) =
          c • rankOneMat (povmVec p) := fun c p => by rw [mul_smul, hscale]
      rw [hscale, hmul, hmul, hmul, hlt h2', hgt h2', hdiag a, hdiag b]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(1 / 2 : ℂ) * Matrix.single b a (1 : ℂ) i j +
        (1 / 2 : ℂ) * Matrix.single a b (1 : ℂ) i j) * hI2

/-- Every matrix `B` on `Fin D` expands explicitly in `{povmE D (some p)}`. -/
def expandCoeff (D : ℕ) (B : Matrix (Fin D) (Fin D) ℂ) (p : Fin D × Fin D) : ℂ :=
  ∑ a : Fin D, ∑ b : Fin D, B a b * unitCoeff D a b p

theorem eq_sum_expandCoeff {D : ℕ} (hD : 0 < D) (B : Matrix (Fin D) (Fin D) ℂ) :
    B = ∑ p : Fin D × Fin D, expandCoeff D B p • povmE D (some p) := by
  have h1 : B = ∑ a : Fin D, ∑ b : Fin D, B a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  conv_lhs => rw [h1]
  simp_rw [single_eq_sum_povmE hD, Finset.smul_sum, smul_smul, expandCoeff, Finset.sum_smul]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Consequently, `Tr(reconMat D z * B) = ∑ p, expandCoeff D B p * z (some p)` IDENTICALLY! -/
theorem trace_reconMat_mul {D : ℕ} (hD : 0 < D) (z : Option (Fin D × Fin D) → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) :
    (reconMat D z * B).trace = ∑ p : Fin D × Fin D, expandCoeff D B p * (z (some p) : ℂ) := by
  conv_lhs => rw [eq_sum_expandCoeff hD B]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_reconMat_povmE hD z p]

/-- And any entry `(a, b)` of `A` equals `∑ p, unitCoeff D b a p * Tr(A * povmE D (some p))`. -/
theorem entry_eq_sum_trace_povmE {D : ℕ} (hD : 0 < D) (A : Matrix (Fin D) (Fin D) ℂ) (a b : Fin D) :
    A a b = ∑ p : Fin D × Fin D, unitCoeff D b a p * (A * povmE D (some p)).trace := by
  have htr : (A * Matrix.single b a (1 : ℂ)).trace = A a b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [Ne.symm hj]) (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  rw [← htr, single_eq_sum_povmE hD b a, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Tensor product of `b` matrices on `Fin D`. -/
def kronMat {ι : Type*} {b : ℕ} (M : Fin b → Matrix ι ι ℂ) :
    Matrix (Fin b → ι) (Fin b → ι) ℂ :=
  fun w w' => ∏ r : Fin b, M r (w r) (w' r)

theorem kronMat_posSemidef {ι : Type*} [Fintype ι] {b : ℕ} {M : Fin b → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).PosSemidef) : (kronMat M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have hspec : ∀ r : Fin b, M r = ∑ k : ι,
      (((hM r).1.eigenvalues k : ℝ) : ℂ) •
        rankOneMat (fun i => ((hM r).1.eigenvectorUnitary : Matrix ι ι ℂ) i k) := by
    intro r
    have hst := (hM r).1.spectral_theorem
    ext i j
    conv_lhs => rw [hst]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, rankOneMat, smul_eq_mul, RCLike.star_def,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hkron : kronMat M = ∑ f : Fin b → ι,
      (((∏ r : Fin b, (hM r).1.eigenvalues (f r)) : ℝ) : ℂ) •
        rankOneMat (fun w : Fin b → ι => ∏ r : Fin b,
          ((hM r).1.eigenvectorUnitary : Matrix ι ι ℂ) (w r) (f r)) := by
    ext w w'
    simp only [kronMat, Matrix.sum_apply, Matrix.smul_apply, rankOneMat, smul_eq_mul,
      map_prod, Complex.ofReal_prod]
    have hpt : ∀ r : Fin b, M r (w r) (w' r) = ∑ k : ι,
        (((hM r).1.eigenvalues k : ℝ) : ℂ) *
          (((hM r).1.eigenvectorUnitary : Matrix ι ι ℂ) (w r) k *
            conj (((hM r).1.eigenvectorUnitary : Matrix ι ι ℂ) (w' r) k)) := by
      intro r
      conv_lhs => rw [hspec r]
      simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneMat, smul_eq_mul]
    simp_rw [hpt, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hkron, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun f _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun r _ => (hM r).eigenvalues_nonneg (f r), rfl⟩) ?_
  exact (rankOneMat_posSemidef _).dotProduct_mulVec_nonneg x

theorem trace_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hspec : B = ∑ k : ι,
      (((hB.1.eigenvalues k : ℝ) : ℂ)) •
        rankOneMat (fun i => (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) i k) := by
    ext i j
    conv_lhs => rw [hB.1.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, rankOneMat, smul_eq_mul, RCLike.star_def,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hspec, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, rankOneMat_trace_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hB.eigenvalues_nonneg k, rfl⟩) (hA.dotProduct_mulVec_nonneg _)

/-- Multi-site entry expansion: every entry `(w, w')` of a `b`-site matrix `A` is an explicit
linear combination of `Tr(A * kronMat (fun r => povmE D (some (p r))))`. -/
theorem multi_entry_eq_sum_trace_povmE {D b : ℕ} (hD : 0 < D)
    (A : Matrix (Fin b → Fin D) (Fin b → Fin D) ℂ) (w w' : Fin b → Fin D) :
    A w w' = ∑ p : Fin b → Fin D × Fin D,
      (∏ r : Fin b, unitCoeff D (w' r) (w r) (p r)) *
        (A * kronMat (fun r => povmE D (some (p r)))).trace := by
  have hsingle : Matrix.single w' w (1 : ℂ) = kronMat (fun r => Matrix.single (w' r) (w r) (1 : ℂ)) := by
    ext u v
    simp only [Matrix.single_apply, kronMat]
    by_cases h : w' = u ∧ w = v
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right h]
      symm
      have hex : ∃ r : Fin b, ¬ (w' r = u r ∧ w r = v r) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  have htr : (A * Matrix.single w' w (1 : ℂ)).trace = A w w' := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single w (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single w' (fun j _ hj => by simp [Ne.symm hj]) (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  have hkron : kronMat (fun r => Matrix.single (w' r) (w r) (1 : ℂ)) =
      ∑ p : Fin b → Fin D × Fin D,
        (∏ r : Fin b, unitCoeff D (w' r) (w r) (p r)) •
          kronMat (fun r => povmE D (some (p r))) := by
    ext u v
    simp only [kronMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hpt : ∀ r : Fin b, Matrix.single (w' r) (w r) (1 : ℂ) (u r) (v r) =
        ∑ q : Fin D × Fin D, unitCoeff D (w' r) (w r) q * povmE D (some q) (u r) (v r) := by
      intro r; rw [single_eq_sum_povmE hD (w' r) (w r)]; simp [Matrix.sum_apply]
    simp_rw [hpt, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [← htr, hsingle, hkron, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end ExplicitPOVM

/-! ## Compact Simplex, Collision Bound, and Multivariate Bernstein Polynomials -/

section SimplexBernstein

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The compact probability simplex `Δ M` on a finite alphabet `M`. -/
abbrev Simplex (M : Type*) [Fintype M] : Type _ :=
  { z : M → ℝ // (∀ m, 0 ≤ z m) ∧ ∑ m : M, z m = 1 }

instance instMeasurableSpaceSimplex : MeasurableSpace (Simplex M) := borel (Simplex M)
instance instBorelSpaceSimplex : BorelSpace (Simplex M) := ⟨rfl⟩

instance : CompactSpace (Simplex M) := by
  refine (isCompact_iff_compactSpace (s := { z : M → ℝ | (∀ m, 0 ≤ z m) ∧ ∑ m : M, z m = 1 })).mp ?_
  have hclosed : IsClosed { z : M → ℝ | (∀ m, 0 ≤ z m) ∧ ∑ m : M, z m = 1 } := by
    have h1 : IsClosed { z : M → ℝ | ∀ m, 0 ≤ z m } := by
      have heq : { z : M → ℝ | ∀ m, 0 ≤ z m } = ⋂ m : M, { z : M → ℝ | 0 ≤ z m } := by ext z; simp
      rw [heq]
      exact isClosed_iInter fun m => isClosed_le (continuous_const : Continuous fun _ : M → ℝ => (0 : ℝ)) (continuous_apply m)
    have h2 : IsClosed { z : M → ℝ | ∑ m : M, z m = 1 } :=
      isClosed_eq (continuous_finsetSum (X := M → ℝ) (M := ℝ) Finset.univ fun m _ => continuous_apply m)
        (continuous_const : Continuous fun _ : M → ℝ => (1 : ℝ))
    exact h1.inter h2
  have hsub : { z : M → ℝ | (∀ m, 0 ≤ z m) ∧ ∑ m : M, z m = 1 } ⊆
      Set.pi Set.univ fun _ : M => Set.Icc (0 : ℝ) 1 := by
    rintro z ⟨hnn, hsum⟩ m _
    exact ⟨hnn m, (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ m)).trans_eq hsum⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Empirical frequency vector of a word `w : Fin n → M` (for `n > 0`). -/
def empFreq {n : ℕ} (hn : 0 < n) (w : Fin n → M) : Simplex M :=
  ⟨fun m => ((Finset.univ.filter fun t : Fin n => w t = m).card : ℝ) / (n : ℝ),
   fun m => by positivity, by
     rw [← Finset.sum_div]
     have hcard : ∑ m : M, (Finset.univ.filter fun t : Fin n => w t = m).card = n := by
       simpa using (Finset.sum_fiberwise Finset.univ w (fun _ => (1 : ℕ)))
     rw [← Nat.cast_sum, hcard, div_self (Nat.cast_ne_zero.mpr hn.ne')]⟩

/-- Multivariate Bernstein polynomial on `Simplex M` summed directly over `w : Fin n → M`. -/
def bernstein {n : ℕ} (hn : 0 < n) (g : Simplex M → ℝ) (z : Simplex M) : ℝ :=
  ∑ w : Fin n → M, g (empFreq hn w) * ∏ t : Fin n, z.1 (w t)

theorem bernstein_weights_sum {n : ℕ} (z : Simplex M) :
    ∑ w : Fin n → M, ∏ t : Fin n, z.1 (w t) = 1 := by
  rw [← Fintype.prod_sum, Finset.prod_eq_one fun _ _ => z.2.2]

theorem bernstein_coord_variance {n : ℕ} (hn : 0 < n) (z : Simplex M) (m : M) :
    ∑ w : Fin n → M, ((empFreq hn w).1 m - z.1 m) ^ 2 * (∏ t : Fin n, z.1 (w t)) ≤
      1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let xFn (a : M) : ℝ := (if a = m then 1 else 0) - z.1 m
  have hdiff : ∀ w : Fin n → M, (empFreq hn w).1 m - z.1 m = (∑ t : Fin n, xFn (w t)) / (n : ℝ) := by
    intro w
    simp only [empFreq, xFn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hnR.ne']
    congr 2
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  simp_rw [hdiff, div_pow, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  have h1 : ∀ t₁ t₂ : Fin n, t₁ ≠ t₂ →
      ∑ w : Fin n → M, xFn (w t₁) * xFn (w t₂) * ∏ t : Fin n, z.1 (w t) = 0 := by
    intro t₁ t₂ hne
    have hfactor : ∀ w : Fin n → M,
        xFn (w t₁) * xFn (w t₂) * ∏ t : Fin n, z.1 (w t) =
        ∏ t : Fin n, (if t = t₁ then xFn (w t) * z.1 (w t)
          else if t = t₂ then xFn (w t) * z.1 (w t) else z.1 (w t)) := by
      intro w
      conv_rhs =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
      have hL : ∏ t : Fin n, z.1 (w t) =
          z.1 (w t₁) * (z.1 (w t₂) * ∏ t ∈ (Finset.univ.erase t₁).erase t₂, z.1 (w t)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
      rw [hL, if_pos rfl, if_neg hne.symm, if_pos rfl]
      have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂,
          (if t = t₁ then xFn (w t) * z.1 (w t)
            else if t = t₂ then xFn (w t) * z.1 (w t) else z.1 (w t)) =
          ∏ t ∈ (Finset.univ.erase t₁).erase t₂, z.1 (w t) :=
        Finset.prod_congr rfl fun t ht => by
          have ht2 := (Finset.mem_erase.mp ht).1
          have ht1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [ht1, ht2]
      rw [hrest]; ring
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun t a => if t = t₁ then xFn a * z.1 a
      else if t = t₂ then xFn a * z.1 a else z.1 a)]
    refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
    simp only [if_pos rfl, xFn]
    have hmean : ∑ a : M, ((if a = m then (1 : ℝ) else 0) - z.1 m) * z.1 a = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, z.2.2, mul_one, sub_self]
    exact hmean
  have h2 : ∀ t₀ : Fin n,
      ∑ w : Fin n → M, xFn (w t₀) * xFn (w t₀) * ∏ t : Fin n, z.1 (w t) ≤ 1 := by
    intro t₀
    have hle : ∀ w : Fin n → M, xFn (w t₀) * xFn (w t₀) * ∏ t : Fin n, z.1 (w t) ≤ ∏ t : Fin n, z.1 (w t) := by
      intro w
      have hzm : 0 ≤ z.1 m ∧ z.1 m ≤ 1 :=
        ⟨z.2.1 m, (Finset.single_le_sum (fun k _ => z.2.1 k) (Finset.mem_univ m)).trans_eq z.2.2⟩
      have hXle : xFn (w t₀) * xFn (w t₀) ≤ 1 := by
        unfold xFn; split_ifs <;> nlinarith
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun t _ => z.2.1 (w t)) hXle
    exact (Finset.sum_le_sum fun w _ => hle w).trans_eq (bernstein_weights_sum z)
  have hexp : ∑ w : Fin n → M, (∑ t : Fin n, xFn (w t)) ^ 2 * ∏ t : Fin n, z.1 (w t) =
      ∑ t₁ : Fin n, ∑ t₂ : Fin n, ∑ w : Fin n → M, xFn (w t₁) * xFn (w t₂) * ∏ t : Fin n, z.1 (w t) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
  rw [hexp]
  have hdiag_sum : ∑ t₁ : Fin n, ∑ t₂ : Fin n,
      ∑ w : Fin n → M, xFn (w t₁) * xFn (w t₂) * ∏ t : Fin n, z.1 (w t) =
      ∑ t₁ : Fin n, ∑ w : Fin n → M, xFn (w t₁) * xFn (w t₁) * ∏ t : Fin n, z.1 (w t) := by
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_eq_single t₁ (fun t₂ _ hne => h1 t₁ t₂ hne.symm)
      (fun hn => (hn (Finset.mem_univ t₁)).elim)]
  rw [hdiag_sum]
  have hsum_le : ∑ t₁ : Fin n, ∑ w : Fin n → M, xFn (w t₁) * xFn (w t₁) * ∏ t : Fin n, z.1 (w t) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _t₁ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t₁ _ => h2 t₁
      _ = (n : ℝ) := by simp
  have hrhs : 1 / (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) := by field_simp [hnR.ne']
  linarith

/-- Uniform convergence of multivariate Bernstein polynomials on `Simplex M`. -/
theorem bernstein_tendsto_uniform (g : C(Simplex M, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n (hn : 0 < n), N₀ ≤ n → ∀ z : Simplex M, |bernstein hn g z - g z| < ε := by
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  -- Uniform bound `C ≥ 1` on `|g z|` on compact `Simplex M`.
  let C : ℝ := ‖g‖ + 1
  have hCpos : 0 < C := by positivity
  have hg_le : ∀ z : Simplex M, |g z| ≤ C := fun z => by
    have := ContinuousMap.norm_coe_le_norm g z
    rw [Real.norm_eq_abs] at this; linarith
  -- Choose `N₀` so that `2 * C * |M| / (N₀ * δ²) < ε / 2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C * (Fintype.card M : ℝ) / (ε * δ ^ 2))
  refine ⟨max N₀ 1, fun n hn hge z => ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : bernstein hn g z - g z =
      ∑ w : Fin n → M, (g (empFreq hn w) - g z) * ∏ t : Fin n, z.1 (w t) := by
    unfold bernstein
    have hg1 : g z = ∑ w : Fin n → M, g z * ∏ t : Fin n, z.1 (w t) := by
      rw [← Finset.mul_sum, bernstein_weights_sum (n := n) z, mul_one]
    conv_lhs => rhs; rw [hg1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hsub]
  have habs : |∑ w : Fin n → M, (g (empFreq hn w) - g z) * ∏ t : Fin n, z.1 (w t)| ≤
      ∑ w : Fin n → M, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun w _ => by
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun t _ => z.2.1 (w t))]
  -- Split into `dist (empFreq hn w) z < δ` and `δ ≤ dist (empFreq hn w) z`!
  let Near := Finset.univ.filter fun w : Fin n → M => dist (empFreq hn w) z < δ
  let Far := Finset.univ.filter fun w : Fin n → M => ¬ dist (empFreq hn w) z < δ
  have hsplit : ∑ w : Fin n → M, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t) =
      (∑ w ∈ Near, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t)) +
      (∑ w ∈ Far, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hNear : ∑ w ∈ Near, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t) ≤ ε / 2 := by
    calc
      _ ≤ ∑ w ∈ Near, (ε / 2) * ∏ t : Fin n, z.1 (w t) :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right
          (le_of_lt (by simpa [Real.dist_eq] using hδ (Finset.mem_filter.mp hw).2))
          (Finset.prod_nonneg fun t _ => z.2.1 (w t))
      _ ≤ ∑ w : Fin n → M, (ε / 2) * ∏ t : Fin n, z.1 (w t) :=
        Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (half_pos hε).le
          (Finset.prod_nonneg fun t _ => z.2.1 (w t))
      _ = ε / 2 := by rw [← Finset.mul_sum, bernstein_weights_sum, mul_one]
  -- For `w ∈ Far`, `δ ≤ dist (empFreq w) z = sup_m |empFreq w m - z m|`, so `δ² ≤ ∑_m (empFreq w m - z m)²`!
  have hFar_sq : ∀ w ∈ Far, δ ^ 2 ≤ ∑ m : M, ((empFreq hn w).1 m - z.1 m) ^ 2 := by
    intro w hw
    have hge_d : δ ≤ dist (empFreq hn w) z := not_lt.mp (Finset.mem_filter.mp hw).2
    have hlt_imp : ∃ m : M, δ ≤ |(empFreq hn w).1 m - z.1 m| := by
      by_contra hall; push Not at hall
      have hdist : dist (empFreq hn w) z < δ := by
        change dist (empFreq hn w).1 z.1 < δ
        rw [dist_pi_lt_iff hδpos]
        intro m
        simpa [Real.dist_eq] using hall m
      linarith
    obtain ⟨m, hm⟩ := hlt_imp
    have h1 : δ ^ 2 ≤ ((empFreq hn w).1 m - z.1 m) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδpos.le hm 2
    exact h1.trans (Finset.single_le_sum (f := fun k : M => ((empFreq hn w).1 k - z.1 k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ m))
  have hFar : ∑ w ∈ Far, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t) < ε / 2 := by
    have hprob : ∑ w ∈ Far, ∏ t : Fin n, z.1 (w t) ≤ (Fintype.card M : ℝ) / (n * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * δ ^ 2)]
      have h1 : δ ^ 2 * ∑ w ∈ Far, ∏ t : Fin n, z.1 (w t) ≤
          ∑ w : Fin n → M, (∑ m : M, ((empFreq hn w).1 m - z.1 m) ^ 2) * ∏ t : Fin n, z.1 (w t) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (hFar_sq w hw)
          (Finset.prod_nonneg fun t _ => z.2.1 (w t))).trans ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun w =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.prod_nonneg fun t _ => z.2.1 (w t))
      have h2 : ∑ w : Fin n → M, (∑ m : M, ((empFreq hn w).1 m - z.1 m) ^ 2) * ∏ t : Fin n, z.1 (w t) ≤
          (Fintype.card M : ℝ) / (n : ℝ) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ _m : M, (1 / (n : ℝ)) := Finset.sum_le_sum fun m _ => bernstein_coord_variance hn z m
          _ = (Fintype.card M : ℝ) / (n : ℝ) := by simp [div_eq_mul_inv]
      have h3 : δ ^ 2 * ∑ w ∈ Far, ∏ t : Fin n, z.1 (w t) ≤ (Fintype.card M : ℝ) / (n : ℝ) :=
        h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 hnR.le
      rw [mul_div_cancel₀ _ hnR.ne'] at h4
      linarith
    have hdiff_le : ∀ w : Fin n → M, |g (empFreq hn w) - g z| ≤ 2 * C := fun w => by
      have h1 := abs_sub_le (g (empFreq hn w)) 0 (g z)
      simp only [sub_zero, zero_sub, abs_neg] at h1
      linarith [hg_le (empFreq hn w), hg_le z]
    have hstep : ∑ w ∈ Far, |g (empFreq hn w) - g z| * ∏ t : Fin n, z.1 (w t) ≤
        2 * C * ((Fintype.card M : ℝ) / (n * δ ^ 2)) := by
      calc
        _ ≤ ∑ w ∈ Far, (2 * C) * ∏ t : Fin n, z.1 (w t) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hdiff_le w)
            (Finset.prod_nonneg fun t _ => z.2.1 (w t))
        _ = 2 * C * ∑ w ∈ Far, ∏ t : Fin n, z.1 (w t) := (Finset.mul_sum ..).symm
        _ ≤ 2 * C * ((Fintype.card M : ℝ) / (n * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
    have hlt : 2 * C * ((Fintype.card M : ℝ) / (n * δ ^ 2)) < ε / 2 := by
      have hn_gt : 4 * C * (Fintype.card M : ℝ) / (ε * δ ^ 2) < (n : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left _ _) hge))
      rw [div_lt_iff₀ (by positivity : 0 < ε * δ ^ 2)] at hn_gt
      have hgoal : 4 * C * (Fintype.card M : ℝ) < ε * (n * δ ^ 2) := by linarith
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity : (0 : ℝ) < n * δ ^ 2) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hstep hlt
  linarith

/-- Collision bound: for a permutation-invariant probability law `P` on `Fin N → M`,
sampling `b` coordinates with replacement (`empFreq` monomial expectation) differs from
sampling without replacement (exact `b`-site marginal) by at most `b² / N`. -/
theorem collision_bound {N b : ℕ} (hb : b ≤ N) (hN : 0 < N)
    (P : (Fin N → M) → ℝ) (hPnn : ∀ w, 0 ≤ P w) (hPsum : ∑ w, P w = 1)
    (hPinv : ∀ (π : Perm (Fin N)) (w : Fin N → M), P (w ∘ π) = P w)
    (m : Fin b → M) :
    |∑ w : Fin N → M, P w * (∏ r : Fin b, (empFreq hN w).1 (m r)) -
      ∑ w : Fin N → M, if (∀ r : Fin b, w ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r) then P w else 0| ≤
      ((b ^ 2 : ℕ) : ℝ) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let marg : ℝ := ∑ w : Fin N → M,
    if (∀ r : Fin b, w ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r) then P w else 0
  have hmarg_mem : 0 ≤ marg ∧ marg ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hPnn w; exact le_rfl], ?_⟩
    exact (Finset.sum_le_sum fun w _ => by split_ifs <;> [exact le_rfl; exact hPnn w]).trans_eq hPsum
  -- Expand `∏ r, empFreq w (m r) = (1 / N^b) * ∑ f : Fin b → Fin N, 1_{∀ r, w (f r) = m r}`.
  have hexp : ∑ w : Fin N → M, P w * (∏ r : Fin b, (empFreq hN w).1 (m r)) =
      (∑ f : Fin b → Fin N, ∑ w : Fin N → M, if (∀ r : Fin b, w (f r) = m r) then P w else 0) /
        ((N : ℝ) ^ b) := by
    have hpt : ∀ w : Fin N → M, ∏ r : Fin b, (empFreq hN w).1 (m r) =
        (∑ f : Fin b → Fin N, if (∀ r : Fin b, w (f r) = m r) then (1 : ℝ) else 0) / ((N : ℝ) ^ b) := by
      intro w
      unfold empFreq
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hcard : ∀ r : Fin b, ((Finset.univ.filter fun t : Fin N => w t = m r).card : ℝ) =
          ∑ t : Fin N, if w t = m r then (1 : ℝ) else 0 := fun r => by
        rw [Finset.card_filter, Nat.cast_sum]; simp
      simp_rw [hcard, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : ∀ r : Fin b, w (f r) = m r
      · rw [if_pos hf, Finset.prod_eq_one fun r _ => if_pos (hf r)]
      · rw [if_neg hf]
        push Not at hf
        obtain ⟨r, hr⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
    simp_rw [hpt, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_comm
  -- Every injective `f : Fin b → Fin N` contributes EXACTLY `marg` by permutation invariance!
  let Inj := Finset.univ.filter fun f : Fin b → Fin N => Function.Injective f
  let Coll := Finset.univ.filter fun f : Fin b → Fin N => ¬ Function.Injective f
  have hinj_val : ∀ f ∈ Inj,
      (∑ w : Fin N → M, if (∀ r : Fin b, w (f r) = m r) then P w else 0) = marg := by
    intro f hf
    have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    -- Extend `f` to a permutation `π : Perm (Fin N)` mapping `⟨r, _⟩ ↦ f r`!
    let S := Finset.univ.image f
    let T := Finset.univ.filter fun k : Fin N => k.val < b
    have hS : S.card = b := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hT : T.card = b := by
      have hbi : T.card = (Finset.range b).card :=
        Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hb⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbi, Finset.card_range]
    have hcompl : (Finset.univ \ T).card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
        hT, hS]
    let eRest : ↥(Finset.univ \ T) ≃ ↥(Finset.univ \ S) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl])
    let fwd : Fin N → Fin N := fun k =>
      if hk : k.val < b then f ⟨k.val, hk⟩
      else (eRest ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hk (Finset.mem_filter.mp hm).2⟩⟩).1
    have hfwd_inj : Function.Injective fwd := by
      intro x y hxy
      by_cases hx : x.val < b <;> by_cases hy : y.val < b
      · simp only [fwd, dif_pos hx, dif_pos hy] at hxy
        exact Fin.ext (congrArg (Fin.val : Fin b → ℕ) (hfinj hxy))
      · simp only [fwd, dite_eq_left hx, dite_eq_right hy] at hxy
        let y' : ↥(Finset.univ \ T) := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hy (Finset.mem_filter.mp hm).2⟩⟩
        have hnotS := (Finset.mem_sdiff.mp (eRest y').2).2
        exact absurd (hxy ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨x.val, hx⟩ : Fin b))) hnotS
      · simp only [fwd, dite_eq_right hx, dite_eq_left hy] at hxy
        let x' : ↥(Finset.univ \ T) := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hx (Finset.mem_filter.mp hm).2⟩⟩
        have hnotS := (Finset.mem_sdiff.mp (eRest x').2).2
        exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨y.val, hy⟩ : Fin b))) hnotS
      · simp only [fwd, dif_neg hx, dif_neg hy] at hxy
        exact congrArg Subtype.val (eRest.injective (Subtype.ext hxy))
    let π : Perm (Fin N) := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfwd_inj, rfl⟩)
    have hπ : ∀ r : Fin b, π ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = f r := fun r => by
      simp [π, fwd, r.isLt]
    let compEquiv : (Fin N → M) ≃ (Fin N → M) :=
      { toFun := fun w => w ∘ π
        invFun := fun w => w ∘ π.symm
        left_inv := fun w => by funext k; simp
        right_inv := fun w => by funext k; simp }
    refine Fintype.sum_equiv compEquiv _ _ fun w => ?_
    change (if ∀ r : Fin b, w (f r) = m r then P w else 0) =
      if ∀ r : Fin b, (w ∘ π) ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r then P (w ∘ π) else 0
    simp only [Function.comp_apply, hπ, hPinv π w]
  -- Count non-injective maps: `Coll.card ≤ b² * N^(b - 1)` (in fact `Coll.card * N ≤ b² * N^b`)!
  have hColl_bound : (Coll.card : ℝ) ≤ ((b ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ b / (N : ℝ) := by
    -- Every non-injective `f` has a collision pair `(r₁, r₂)` with `r₁ < r₂` and `f r₁ = f r₂`!
    have hsub : Coll ⊆ Finset.biUnion (Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2)
        (fun p => Finset.univ.filter fun f : Fin b → Fin N => f p.1 = f p.2) := by
      intro f hf
      have hnot := (Finset.mem_filter.mp hf).2
      unfold Function.Injective at hnot; push Not at hnot
      obtain ⟨r₁, r₂, heq, hne⟩ := hnot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(r₂, r₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
    have hfiber : ∀ p : Fin b × Fin b, p.1 < p.2 →
        (Finset.univ.filter fun f : Fin b → Fin N => f p.1 = f p.2).card * N = N ^ b := by
      intro ⟨r₁, r₂⟩ hlt
      have hne : r₁ ≠ r₂ := ne_of_lt hlt
      -- Bijection `(Fin b → Fin N) ≃ {f | f r₁ = f r₂} × Fin N` via `f ↦ (update f r₂ (f r₁), f r₂)`!
      let F := Finset.univ.filter fun f : Fin b → Fin N => f r₁ = f r₂
      have hcard_eq : (F ×ˢ (Finset.univ : Finset (Fin N))).card = (Finset.univ : Finset (Fin b → Fin N)).card := by
        refine Finset.card_bij (fun x _ => Function.update x.1 r₂ x.2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨f1, y1⟩ h1 ⟨f2, y2⟩ h2 heq
          have hy : y1 = y2 := by
            have := congrFun heq r₂; simpa using this
          subst hy
          refine Prod.ext (funext fun r => ?_) rfl
          by_cases hr : r = r₂
          · subst hr
            have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            rw [← h1', ← h2']
            have := congrFun heq r₁; simpa [hne] using this
          · have := congrFun heq r; simpa [hr] using this
        · intro g _
          refine ⟨(Function.update g r₂ (g r₁), g r₂), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne]⟩, Finset.mem_univ _⟩, ?_⟩
          funext r; by_cases hr : r = r₂ <;> simp [hr]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_eq
      exact hcard_eq
    have hNat : Coll.card * N ≤ b ^ 2 * N ^ b := by
      calc
        Coll.card * N ≤ (Finset.biUnion (Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2)
            (fun p => Finset.univ.filter fun f : Fin b → Fin N => f p.1 = f p.2)).card * N :=
          Nat.mul_le_mul_right N (Finset.card_le_card hsub)
        _ ≤ (∑ p ∈ Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2,
            (Finset.univ.filter fun f : Fin b → Fin N => f p.1 = f p.2).card) * N :=
          Nat.mul_le_mul_right N Finset.card_biUnion_le
        _ = ∑ p ∈ Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2,
            (Finset.univ.filter fun f : Fin b → Fin N => f p.1 = f p.2).card * N :=
          Finset.sum_mul ..
        _ = ∑ _p ∈ Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2, N ^ b :=
          Finset.sum_congr rfl fun p hp => hfiber p (Finset.mem_filter.mp hp).2
        _ = (Finset.univ.filter fun p : Fin b × Fin b => p.1 < p.2).card * N ^ b := by simp
        _ ≤ (Finset.univ : Finset (Fin b × Fin b)).card * N ^ b :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = b ^ 2 * N ^ b := by simp [sq]
    rw [le_div_iff₀ hNR]
    exact_mod_cast hNat
  -- Combine `Inj` and `Coll` sums!
  rw [hexp]
  have hsplit : (∑ f : Fin b → Fin N, ∑ w : Fin N → M, if (∀ r : Fin b, w (f r) = m r) then P w else 0) =
      (Inj.card : ℝ) * marg +
      ∑ f ∈ Coll, ∑ w : Fin N → M, if (∀ r : Fin b, w (f r) = m r) then P w else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin b → Fin N => Function.Injective f)]
    congr 1
    rw [Finset.sum_congr rfl hinj_val, Finset.sum_const, nsmul_eq_mul]
  have hcard_sum : (Inj.card : ℝ) + (Coll.card : ℝ) = (N : ℝ) ^ b := by
    have h1 : Inj.card + Coll.card = (Finset.univ : Finset (Fin b → Fin N)).card := by
      have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin b → Fin N)))
        (p := fun f : Fin b → Fin N => Function.Injective f) (f := fun _ => (1 : ℕ))
      simpa [Inj, Coll] using this
    have h2 : (Finset.univ : Finset (Fin b → Fin N)).card = N ^ b := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [h2] at h1
    exact_mod_cast h1
  let SColl := ∑ f ∈ Coll, ∑ w : Fin N → M, if (∀ r : Fin b, w (f r) = m r) then P w else 0
  have hSColl_mem : 0 ≤ SColl ∧ SColl ≤ (Coll.card : ℝ) := by
    refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => by
      split_ifs <;> [exact hPnn w; exact le_rfl], ?_⟩
    calc
      SColl ≤ ∑ _f ∈ Coll, (1 : ℝ) := Finset.sum_le_sum fun f _ =>
        (Finset.sum_le_sum fun w _ => by split_ifs <;> [exact le_rfl; exact hPnn w]).trans_eq hPsum
      _ = (Coll.card : ℝ) := by simp
  have hdiff : ((Inj.card : ℝ) * marg + SColl) / ((N : ℝ) ^ b) - marg =
      (SColl - (Coll.card : ℝ) * marg) / ((N : ℝ) ^ b) := by
    have hNb : (N : ℝ) ^ b ≠ 0 := by positivity
    have hInj : (Inj.card : ℝ) = (N : ℝ) ^ b - (Coll.card : ℝ) := by linarith
    rw [hInj]; field_simp [hNb]; ring
  rw [hsplit, hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ b)]
  have hnum : |SColl - (Coll.card : ℝ) * marg| ≤ (Coll.card : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hNb : (0 : ℝ) < (N : ℝ) ^ b := by positivity
  calc
    |SColl - (Coll.card : ℝ) * marg| / (N : ℝ) ^ b ≤ (Coll.card : ℝ) / (N : ℝ) ^ b :=
      div_le_div_of_nonneg_right hnum hNb.le
    _ ≤ (((b ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ b / (N : ℝ)) / (N : ℝ) ^ b :=
      div_le_div_of_nonneg_right hColl_bound hNb.le
    _ = ((b ^ 2 : ℕ) : ℝ) / (N : ℝ) := by field_simp [hNR.ne', hNb.ne']

end SimplexBernstein

/-! ## Partial Traces and Finite-Dimensional Quantum de Finetti -/

section FiniteDeFinetti

/-- Concatenate a `b`-word and an `(N - b)`-word into an `N`-word (for `b ≤ N`). -/
def concatWord {ι : Type*} {N b : ℕ} (hb : b ≤ N) (w : Fin b → ι) (u : Fin (N - b) → ι) :
    Fin N → ι :=
  fun k => if hk : k.val < b then w ⟨k.val, hk⟩ else u ⟨k.val - b, by omega⟩

/-- `b`-site partial trace of an `N`-site matrix `σ` (for `b ≤ N`). -/
def partialTrace {ι : Type*} [Fintype ι] {N b : ℕ} (hb : b ≤ N)
    (σ : Matrix (Fin N → ι) (Fin N → ι) ℂ) : Matrix (Fin b → ι) (Fin b → ι) ℂ :=
  fun w w' => ∑ u : Fin (N - b) → ι, σ (concatWord hb w u) (concatWord hb w' u)

theorem partialTrace_posSemidef {ι : Type*} [Fintype ι] {N b : ℕ} (hb : b ≤ N)
    {σ : Matrix (Fin N → ι) (Fin N → ι) ℂ} (hσ : σ.PosSemidef) :
    (partialTrace hb σ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have hsum : star x ⬝ᵥ (partialTrace hb σ *ᵥ x) =
      ∑ u : Fin (N - b) → ι,
        let y : (Fin N → ι) → ℂ := fun z =>
          if (∀ k : Fin (N - b), z ⟨b + k.val, by omega⟩ = u k) then
            x (fun r : Fin b => z ⟨r.val, lt_of_lt_of_le r.isLt hb⟩)
          else 0
        star y ⬝ᵥ (σ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, partialTrace, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext w'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    let e : (Fin b → ι) × (Fin (N - b) → ι) ≃ (Fin N → ι) :=
      { toFun := fun p => concatWord hb p.1 p.2
        invFun := fun z => (fun r => z ⟨r.val, lt_of_lt_of_le r.isLt hb⟩,
          fun k => z ⟨b + k.val, by omega⟩)
        left_inv := fun ⟨w, v⟩ => Prod.ext (funext fun r => by simp [concatWord, r.isLt])
          (funext fun k => by simp [concatWord, show ¬ b + k.val < b by omega])
        right_inv := fun z => funext fun t => by
          by_cases ht : t.val < b
          · simp [concatWord, ht]
          · simp only [concatWord, dif_neg ht]
            congr 1; apply Fin.ext; dsimp; omega }
    have hRHS : ∀ f : (Fin N → ι) → (Fin N → ι) → ℂ,
        ∑ z : Fin N → ι, ∑ z' : Fin N → ι, f z z' =
        ∑ p : (Fin b → ι) × (Fin (N - b) → ι), ∑ q : (Fin b → ι) × (Fin (N - b) → ι), f (e p) (e q) := by
      intro f
      refine Fintype.sum_equiv e.symm _ _ fun z => ?_
      refine Fintype.sum_equiv e.symm _ _ fun z' => ?_
      simp
    rw [hRHS]
    simp only [Fintype.sum_prod_type]
    have hfilt : ∀ (w : Fin b → ι) (v : Fin (N - b) → ι),
        (∀ k : Fin (N - b), concatWord hb w v ⟨b + k.val, by omega⟩ = u k) ↔ v = u := by
      intro w v
      constructor
      · intro h; funext k; simpa [concatWord, show ¬ b + k.val < b by omega] using h k
      · rintro rfl k; simp [concatWord, show ¬ b + k.val < b by omega]
    have hsimp : ∀ w v w' v',
        conj (if (∀ k : Fin (N - b), concatWord hb w v ⟨b + k.val, by omega⟩ = u k) then
          x (fun r => concatWord hb w v ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) else 0) *
        (σ (concatWord hb w v) (concatWord hb w' v') *
          if (∀ k : Fin (N - b), concatWord hb w' v' ⟨b + k.val, by omega⟩ = u k) then
            x (fun r => concatWord hb w' v' ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) else 0) =
        if v = u ∧ v' = u then conj (x w) * (σ (concatWord hb w u) (concatWord hb w' u) * x w') else 0 := by
      intro w v w' v'
      simp only [hfilt]
      by_cases hv : v = u <;> by_cases hv' : v' = u <;>
        simp [hv, hv', concatWord]
    simp_rw [e, Equiv.coe_fn_mk, hsimp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single u (fun v _ hvu => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hvu])
      (fun hn => (hn (Finset.mem_univ u)).elim)]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.sum_eq_single u (fun v' _ hvu' => by simp [hvu']) (fun hn => (hn (Finset.mem_univ u)).elim),
      ite_eq_left ⟨rfl, rfl⟩]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ => hσ.dotProduct_mulVec_nonneg _

theorem trace_partialTrace_mul_kron {ι : Type*} [Fintype ι] {N b : ℕ} (hb : b ≤ N)
    (σ : Matrix (Fin N → ι) (Fin N → ι) ℂ) (M : Fin b → Matrix ι ι ℂ) :
    (partialTrace hb σ * kronMat M).trace =
      (σ * kronMat (fun k : Fin N => if hk : k.val < b then M ⟨k.val, hk⟩ else 1)).trace := by
  let e : (Fin b → ι) × (Fin (N - b) → ι) ≃ (Fin N → ι) :=
    { toFun := fun p => concatWord hb p.1 p.2
      invFun := fun z => (fun r => z ⟨r.val, lt_of_lt_of_le r.isLt hb⟩,
        fun k => z ⟨b + k.val, by omega⟩)
      left_inv := fun ⟨w, v⟩ => Prod.ext (funext fun r => by simp [concatWord, r.isLt])
        (funext fun k => by simp [concatWord, show ¬ b + k.val < b by omega])
      right_inv := fun z => funext fun t => by
        by_cases ht : t.val < b
        · simp [concatWord, ht]
        · simp only [concatWord, dif_neg ht]
          congr 1; apply Fin.ext; dsimp; omega }
  have hRHS : (σ * kronMat (fun k : Fin N => if hk : k.val < b then M ⟨k.val, hk⟩ else 1)).trace =
      ∑ p : (Fin b → ι) × (Fin (N - b) → ι), ∑ q : (Fin b → ι) × (Fin (N - b) → ι),
        σ (e p) (e q) * kronMat (fun k : Fin N => if hk : k.val < b then M ⟨k.val, hk⟩ else 1) (e q) (e p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (Fintype.sum_equiv e.symm _ _ fun z => ?_).trans rfl
    exact Fintype.sum_equiv e.symm _ _ fun z' => by simp
  rw [hRHS]
  simp only [Fintype.sum_prod_type]
  have hsplit_kron : ∀ w v w' v',
      kronMat (fun k : Fin N => if hk : k.val < b then M ⟨k.val, hk⟩ else 1)
        (concatWord hb w' v') (concatWord hb w v) =
      if v' = v then kronMat M w' w else 0 := by
    intro w v w' v'
    unfold kronMat
    let eFin : Fin b ⊕ Fin (N - b) ≃ Fin N :=
      { toFun := Sum.elim (fun r => ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) (fun k => ⟨b + k.val, by omega⟩)
        invFun := fun t => if ht : t.val < b then Sum.inl ⟨t.val, ht⟩ else Sum.inr ⟨t.val - b, by omega⟩
        left_inv := fun x => by cases x with | inl r => simp [r.isLt] | inr k => simp [show ¬ b + k.val < b by omega]
        right_inv := fun t => by by_cases ht : t.val < b <;> simp [ht]; apply Fin.ext; dsimp; omega }
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
    have h1 : ∏ r : Fin b, (if hk : (eFin (Sum.inl r)).val < b then M ⟨(eFin (Sum.inl r)).val, hk⟩ else 1)
        (concatWord hb w' v' (eFin (Sum.inl r))) (concatWord hb w v (eFin (Sum.inl r))) =
        ∏ r : Fin b, M r (w' r) (w r) :=
      Finset.prod_congr rfl fun r _ => by simp [eFin, concatWord, r.isLt]
    have h2 : ∏ k : Fin (N - b), (if hk : (eFin (Sum.inr k)).val < b then M ⟨(eFin (Sum.inr k)).val, hk⟩ else 1)
        (concatWord hb w' v' (eFin (Sum.inr k))) (concatWord hb w v (eFin (Sum.inr k))) =
        if v' = v then 1 else 0 := by
      have hpt : ∀ k : Fin (N - b),
          (if hk : (eFin (Sum.inr k)).val < b then M ⟨(eFin (Sum.inr k)).val, hk⟩ else 1)
            (concatWord hb w' v' (eFin (Sum.inr k))) (concatWord hb w v (eFin (Sum.inr k))) =
          if v' k = v k then (1 : ℂ) else 0 := fun k => by
        simp [eFin, concatWord, show ¬ b + k.val < b by omega, Matrix.one_apply]
      simp_rw [hpt]
      by_cases hv : v' = v
      · subst hv; simp
      · rw [if_neg hv]
        have hex : ∃ k, v' k ≠ v k := by by_contra h; push Not at h; exact hv (funext h)
        obtain ⟨k, hk⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
    rw [h1, h2]
    split_ifs <;> simp
  simp_rw [e, Equiv.coe_fn_mk, hsplit_kron, mul_ite, mul_zero]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single v (fun v' _ hne => if_neg hne) (fun hn => (hn (Finset.mem_univ v)).elim),
    if_pos rfl]

/-- **Finite-dimensional Quantum de Finetti** on `Fin D` (`D > 0`):
given a sequence of permutation-invariant `N_j`-site density matrices `σ j` (`N_j → ∞`) whose
`b`-site partial traces converge to `ρ b`, there is a Borel probability measure `μ` on
`Simplex (Option (Fin D × Fin D))` such that:
1. For `μ`-a.e. `z`, `(reconMat D z.1).PosSemidef ∧ (reconMat D z.1).trace = 1`,
2. For every `b : ℕ` and every `w w' : Fin b → Fin D`,
   `ρ b w w' = ∫ z, (∏ r : Fin b, reconMat D z.1 (w r) (w' r)) ∂μ`. -/
theorem finite_quantum_de_finetti {D : ℕ} (hD : 0 < D)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ j, Matrix (Fin (N j) → Fin D) (Fin (N j) → Fin D) ℂ)
    (hσ_psd : ∀ j, (σ j).PosSemidef)
    (hσ_tr : ∀ j, (σ j).trace = 1)
    (hσ_inv : ∀ j (π : Perm (Fin (N j))) (w w' : Fin (N j) → Fin D),
      σ j (w ∘ π) (w' ∘ π) = σ j w w')
    (ρ : ∀ b : ℕ, Matrix (Fin b → Fin D) (Fin b → Fin D) ℂ)
    (hlim : ∀ (b : ℕ) (w w' : Fin b → Fin D),
      Tendsto (fun j => if hb : b ≤ N j then partialTrace hb (σ j) w w' else 0) atTop (𝓝 (ρ b w w'))) :
    ∃ (μ : Measure (Simplex (Option (Fin D × Fin D)))),
      IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, (reconMat D z.1).PosSemidef ∧ (reconMat D z.1).trace = 1) ∧
      ∀ (b : ℕ) (w w' : Fin b → Fin D),
        ρ b w w' = ∫ z, (∏ r : Fin b, reconMat D z.1 (w r) (w' r)) ∂μ := by
  let M := Option (Fin D × Fin D)
  -- For each `j` with `N j > 0`, measure the POVM `povmE D` at all `N j` sites!
  let prob (j : ℕ) (w : Fin (N j) → M) : ℝ :=
    ((σ j * kronMat (fun t => povmE D (w t))).trace).re
  have hprob_nn : ∀ j (w : Fin (N j) → M), 0 ≤ prob j w := fun j w => by
    have hnn := trace_mul_posSemidef_nonneg (hσ_psd j) (kronMat_posSemidef fun t => povmE_posSemidef D (w t))
    exact (Complex.nonneg_iff.mp hnn).1
  have hprob_im : ∀ j (w : Fin (N j) → M), ((σ j * kronMat (fun t => povmE D (w t))).trace).im = 0 := fun j w => by
    have hnn := trace_mul_posSemidef_nonneg (hσ_psd j) (kronMat_posSemidef fun t => povmE_posSemidef D (w t))
    exact (Complex.nonneg_iff.mp hnn).2.symm
  have hprob_sum : ∀ j, ∑ w : Fin (N j) → M, prob j w = 1 := fun j => by
    have hsumC : ∑ w : Fin (N j) → M, (σ j * kronMat (fun t => povmE D (w t))).trace = 1 := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum]
      have h1 : ∑ w : Fin (N j) → M, kronMat (fun t => povmE D (w t)) = 1 := by
        ext u v
        simp only [Matrix.sum_apply, kronMat]
        rw [← Fintype.prod_sum (fun t m => povmE D m (u t) (v t))]
        have hpt : ∀ t : Fin (N j), ∑ m : M, povmE D m (u t) (v t) = (1 : Matrix (Fin D) (Fin D) ℂ) (u t) (v t) := by
          intro t; rw [← Matrix.sum_apply, sum_povmE]
        have h1pt : ∏ t : Fin (N j), ∑ m : M, povmE D m (u t) (v t) =
            ∏ t : Fin (N j), if u t = v t then (1 : ℂ) else 0 :=
          Finset.prod_congr rfl fun t _ => by rw [hpt t, Matrix.one_apply]
        rw [h1pt, Matrix.one_apply]
        by_cases huv : u = v
        · subst huv; simp
        · rw [ite_eq_right huv]
          have hex : ∃ t, u t ≠ v t := by by_contra h; push Not at h; exact huv (funext h)
          obtain ⟨t, ht⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
      rw [h1, Matrix.mul_one, hσ_tr j]
    have hre := congrArg Complex.re hsumC
    simpa [prob, Complex.re_sum] using hre
  have hprob_inv : ∀ j (π : Perm (Fin (N j))) (w : Fin (N j) → M), prob j (w ∘ π) = prob j w := by
    intro j π w
    unfold prob
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    let compE : (Fin (N j) → Fin D) ≃ (Fin (N j) → Fin D) :=
      { toFun := fun u => u ∘ π
        invFun := fun u => u ∘ π.symm
        left_inv := fun u => by funext k; simp
        right_inv := fun u => by funext k; simp }
    refine Fintype.sum_equiv compE.symm _ _ fun u => ?_
    refine Fintype.sum_equiv compE.symm _ _ fun v => ?_
    simp only [compE, Equiv.coe_fn_symm_mk]
    have h1 : σ j (u ∘ π.symm) (v ∘ π.symm) = σ j u v := hσ_inv j π⁻¹ u v
    have h2 : kronMat (fun t => povmE D (w t)) (v ∘ π.symm) (u ∘ π.symm) =
        kronMat (fun t => povmE D ((w ∘ π) t)) v u := by
      unfold kronMat
      simpa [Function.comp_apply] using
        (Equiv.prod_comp π (fun t => povmE D (w t) (v (π.symm t)) (u (π.symm t)))).symm
    rw [h1, h2]
  -- Pick a point `z0 : Simplex M` for dummy `N j = 0` entries.
  let z0 : Simplex M := ⟨fun m => if m = none then 1 else 0,
    fun m => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let Λ : ℕ → StrongDual ℝ C(Simplex M, ℝ) := fun j =>
    if hpos : 0 < N j then
      discreteFunctional (prob j) (hprob_nn j) (hprob_sum j) (empFreq hpos)
    else
      discreteFunctional (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (by simp) (fun _ => z0)
  have hΛ_norm : ∀ j, ‖Λ j‖ ≤ 1 := fun j => by
    dsimp only [Λ]; split_ifs with hpos
    · exact discreteFunctional_norm_le ..
    · exact discreteFunctional_norm_le ..
  have hΛ_pos : ∀ j (f : C(Simplex M, ℝ)), (∀ z, 0 ≤ f z) → 0 ≤ Λ j f := fun j f hf => by
    dsimp only [Λ]; split_ifs with hpos
    · exact Finset.sum_nonneg fun w _ => mul_nonneg (hprob_nn j w) (hf _)
    · simpa [discreteFunctional] using hf z0
  have hΛ_one : ∀ j, Λ j (ContinuousMap.const _ 1) = 1 := fun j => by
    dsimp only [Λ]; split_ifs with hpos
    · simpa [discreteFunctional] using hprob_sum j
    · simp [discreteFunctional]
  obtain ⟨φ, μ, hφ, hprobμ, hweak⟩ := exists_weakStar_measure_limit Λ hΛ_norm hΛ_pos hΛ_one
  -- Step 1: Every `b`-site POVM outcome monomial `∫ ∏ z (m r) dμ` equals `Tr(ρ b * kronMat (povmE ∘ m))`!
  have hmoment : ∀ (b : ℕ) (m : Fin b → M),
      ((∫ z : Simplex M, (∏ r : Fin b, z.1 (m r)) ∂μ : ℝ) : ℂ) =
        (ρ b * kronMat (fun r => povmE D (m r))).trace := by
    intro b m
    let fC : C(Simplex M, ℝ) :=
      ⟨fun z => ∏ r : Fin b, z.1 (m r),
        continuous_finsetProd _ fun r _ => (continuous_apply (m r)).comp continuous_subtypeVal⟩
    have hL1 : Tendsto (fun j => Λ (φ j) fC) atTop (𝓝 (∫ z, fC z ∂μ)) := hweak fC
    -- Compare `Λ (φ j) fC` with the exact `b`-site POVM trace using `collision_bound`!
    have htr_lim : Tendsto (fun j =>
        ((if hb : b ≤ N (φ j) then partialTrace hb (σ (φ j)) else 0) *
          kronMat (fun r => povmE D (m r))).trace) atTop
        (𝓝 ((ρ b * kronMat (fun r => povmE D (m r))).trace)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun w' _ => ?_
      have hw := (hlim b w w').comp hφ.tendsto_atTop
      exact (hw.congr fun j => by simp only [Function.comp_apply]; split_ifs <;> rfl).mul tendsto_const_nhds
    have hmarg_eq : ∀ j (hb : b ≤ N (φ j)),
        (∑ w : Fin (N (φ j)) → M,
          if (∀ r : Fin b, w ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r) then prob (φ j) w else 0) =
        ((partialTrace hb (σ (φ j)) * kronMat (fun r => povmE D (m r))).trace).re := by
      intro j hb
      have hC : (∑ w : Fin (N (φ j)) → M,
          if (∀ r : Fin b, w ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r) then
            (σ (φ j) * kronMat (fun t => povmE D (w t))).trace else 0) =
          (partialTrace hb (σ (φ j)) * kronMat (fun r => povmE D (m r))).trace := by
        rw [trace_partialTrace_mul_kron hb]
        rw [← Finset.sum_filter, ← Matrix.trace_sum, ← Matrix.mul_sum]
        congr 2
        ext u v
        simp only [Matrix.sum_apply, kronMat]
        -- Sum `∏_{t ≥ b} povmE D (w t) (u t) (v t)` over `w` extending `m`: gives `∏_{t ≥ b} δ_{u t, v t}`!
        let e : (Fin (N (φ j) - b) → M) ≃
            ↥(Finset.univ.filter fun w : Fin (N (φ j)) → M =>
              ∀ r : Fin b, w ⟨r.val, lt_of_lt_of_le r.isLt hb⟩ = m r) :=
          { toFun := fun g => ⟨concatWord hb m g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun r => by simp [concatWord, r.isLt]⟩⟩
            invFun := fun w k => w.1 ⟨b + k.val, by omega⟩
            left_inv := fun g => funext fun k => by simp [concatWord, show ¬ b + k.val < b by omega]
            right_inv := fun w => Subtype.ext (funext fun t => by
              by_cases ht : t.val < b
              · simp [concatWord, ht, (Finset.mem_filter.mp w.2).2 ⟨t.val, ht⟩]
              · simp only [concatWord, dite_eq_right ht]
                exact congrArg w.1 (Fin.ext (by dsimp; omega))) }
        rw [← Finset.sum_attach]
        refine (Fintype.sum_equiv e.symm
          (fun w => ∏ t : Fin (N (φ j)), povmE D (w.1 t) (u t) (v t))
          (fun g => ∏ t : Fin (N (φ j)), povmE D ((e g).1 t) (u t) (v t))
          fun w => by simp [Equiv.apply_symm_apply]).trans ?_
        · -- Factor out the fixed prefix `t < b` and sum the suffix `t ≥ b`!
          let eFin : Fin b ⊕ Fin (N (φ j) - b) ≃ Fin (N (φ j)) :=
            { toFun := Sum.elim (fun r => ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) (fun k => ⟨b + k.val, by omega⟩)
              invFun := fun t => if ht : t.val < b then Sum.inl ⟨t.val, ht⟩ else Sum.inr ⟨t.val - b, by omega⟩
              left_inv := fun x => by cases x with | inl r => simp [r.isLt] | inr k => simp [show ¬ b + k.val < b by omega]
              right_inv := fun t => by by_cases ht : t.val < b <;> simp [ht]; apply Fin.ext; dsimp; omega }
          have hterm : ∀ g : Fin (N (φ j) - b) → M,
              ∏ t : Fin (N (φ j)), povmE D ((e g).1 t) (u t) (v t) =
              (∏ r : Fin b, povmE D (m r) (u ⟨r.val, lt_of_lt_of_le r.isLt hb⟩) (v ⟨r.val, lt_of_lt_of_le r.isLt hb⟩)) *
              (∏ k : Fin (N (φ j) - b), povmE D (g k) (u ⟨b + k.val, by omega⟩) (v ⟨b + k.val, by omega⟩)) := by
            intro g
            rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
            congr 1
            · refine Finset.prod_congr rfl fun r _ => ?_
              dsimp only [e, eFin, Equiv.coe_fn_mk, Sum.elim_inl, concatWord]
              rw [dite_eq_left r.isLt]
            · refine Finset.prod_congr rfl fun k _ => ?_
              dsimp only [e, eFin, Equiv.coe_fn_mk, Sum.elim_inr, concatWord]
              rw [dite_eq_right (show ¬ b + k.val < b by omega)]
              exact congrArg (fun idx => povmE D (g idx) (u ⟨b + k.val, by omega⟩) (v ⟨b + k.val, by omega⟩))
                (Fin.ext (by dsimp; omega))
          simp_rw [hterm]
          rw [← Finset.mul_sum,
            ← Fintype.prod_sum (fun (k : Fin (N (φ j) - b)) (a : M) =>
              povmE D a (u ⟨b + k.val, by omega⟩) (v ⟨b + k.val, by omega⟩))]
          have hsum_suf : ∀ k : Fin (N (φ j) - b),
              ∑ a : M, povmE D a (u ⟨b + k.val, by omega⟩) (v ⟨b + k.val, by omega⟩) =
              (1 : Matrix (Fin D) (Fin D) ℂ) (u ⟨b + k.val, by omega⟩) (v ⟨b + k.val, by omega⟩) := by
            intro k; rw [← Matrix.sum_apply, sum_povmE]
          simp_rw [hsum_suf]
          rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [eFin, Equiv.coe_fn_mk, Sum.elim_inl]
            simp only [r.isLt, ↓reduceDIte]
          · refine Finset.prod_congr rfl fun k _ => ?_
            dsimp only [eFin, Equiv.coe_fn_mk, Sum.elim_inr]
            simp only [show ¬ b + k.val < b by omega, ↓reduceDIte]
            by_cases huv : u ⟨b + k.val, by omega⟩ = v ⟨b + k.val, by omega⟩ <;>
              simp [Matrix.one_apply, huv]
      have hre := congrArg Complex.re hC
      rw [Complex.re_sum] at hre
      simpa [prob, apply_ite Complex.re] using hre
    have hre_eq : ∫ z : Simplex M, fC z ∂μ = ((ρ b * kronMat (fun r => povmE D (m r))).trace).re := by
      have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp htr_lim
      have hdiff0 : Tendsto (fun j => Λ (φ j) fC -
          (((if hb : b ≤ N (φ j) then partialTrace hb (σ (φ j)) else 0) *
            kronMat (fun r => povmE D (m r))).trace).re) atTop (𝓝 0) := by
        have hzero : Tendsto (fun j => ((b ^ 2 : ℕ) : ℝ) / (N (φ j) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop))
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [(hN.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (max b 1))] with j hj
        have hb : b ≤ N (φ j) := (le_max_left _ _).trans hj
        have hpos : 0 < N (φ j) := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hj)
        rw [Real.norm_eq_abs]
        simp only [Λ, dif_pos hpos, dif_pos hb, discreteFunctional, fC, ContinuousMap.coe_mk]
        rw [← hmarg_eq j hb]
        exact collision_bound hb hpos (prob (φ j)) (hprob_nn (φ j)) (hprob_sum (φ j)) (hprob_inv (φ j)) m
      have hsub := hL1.sub hre_lim
      have h0 := tendsto_nhds_unique hsub hdiff0
      linarith
    have him_eq : ((ρ b * kronMat (fun r => povmE D (m r))).trace).im = 0 := by
      have him_lim := Complex.continuous_im.continuousAt.tendsto.comp htr_lim
      refine tendsto_nhds_unique him_lim ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hN.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop b)] with j hb
      change b ≤ N (φ j) at hb
      simp only [Function.comp_apply]
      rw [dite_eq_left hb]
      have hnn := trace_mul_posSemidef_nonneg (partialTrace_posSemidef hb (hσ_psd (φ j)))
        (kronMat_posSemidef fun r => povmE_posSemidef D (m r))
      exact (Complex.nonneg_iff.mp hnn).2
    apply Complex.ext
    · simpa [fC] using hre_eq
    · simpa using him_eq.symm
  -- Step 2: Prove `Tr(reconMat D z) = 1` `μ`-a.e. via zero second moment!
  have htr_ae : ∀ᵐ z ∂μ, (reconMat D z.1).trace = 1 := by
    let trFn (z : Simplex M) : ℝ := ∑ a : Fin D, (D ^ 2 : ℝ) * z.1 (some (a, a))
    have htr_eq : ∀ z : Simplex M, (reconMat D z.1).trace = (trFn z : ℂ) := fun z => by
      simp [Matrix.trace, Matrix.diag, reconMat, trFn]
    -- Show `∫ (trFn z - 1)² ∂μ = 0`!
    have hsum_diag_E : ∑ a : Fin D, povmE D (some (a, a)) = (((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, povmE, Matrix.smul_apply, smul_eq_mul, rankOneMat, povmVec,
        if_pos rfl, Matrix.one_apply, ← Finset.mul_sum]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, mul_zero]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
        by_cases h1 : i = a
        · subst h1; simp [Ne.symm hij]
        · simp [h1]
    have hρ1_tr : (ρ 1).trace = 1 := by
      have h1 : Tendsto (fun j => (if hb : 1 ≤ N j then partialTrace hb (σ j) else 0).trace) atTop (𝓝 (ρ 1).trace) := by
        simp only [Matrix.trace, Matrix.diag]
        refine tendsto_finsetSum _ fun w _ => ?_
        have hw := hlim 1 w w
        simpa [apply_dite (fun M : Matrix (Fin 1 → Fin D) (Fin 1 → Fin D) ℂ => M w w)] using hw
      have h2 : ∀ᶠ j in atTop, (if hb : 1 ≤ N j then partialTrace hb (σ j) else 0).trace = 1 := by
        filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
        rw [dite_eq_left hj]
        have htr := trace_partialTrace_mul_kron hj (σ j) (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ))
        have hk1 : kronMat (fun _ : Fin 1 => (1 : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
          ext u v; simp only [kronMat, Matrix.one_apply, Fin.prod_univ_one]
          by_cases h : u = v <;> [subst h; skip]
          · simp
          · rw [ite_eq_right h, ite_eq_right fun h0 => h (funext fun r => by fin_cases r; exact h0)]
        rw [hk1, Matrix.mul_one] at htr
        have htr' : (partialTrace hj (σ j)).trace = (σ j * 1).trace := by
          rw [htr]; congr 2
          ext u v; simp only [kronMat]
          refine (Finset.prod_congr rfl (g := fun t : Fin (N j) => if u t = v t then (1 : ℂ) else 0) fun t _ => ?_).trans ?_
          · by_cases hk : t.val < 1
            · rw [dite_eq_left hk]; by_cases huv : u t = v t <;> simp [Matrix.one_apply, huv]
            · rw [dite_eq_right hk]; by_cases huv : u t = v t <;> simp [Matrix.one_apply, huv]
          · rw [Matrix.one_apply]
            by_cases h : u = v
            · subst h; simp
            · rw [ite_eq_right h]
              obtain ⟨t, ht⟩ : ∃ t, u t ≠ v t := by by_contra h'; push Not at h'; exact h (funext h')
              exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        rw [htr', Matrix.mul_one, hσ_tr j]
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
    have hρ2_tr : (ρ 2).trace = 1 := by
      have h1 : Tendsto (fun j => (if hb : 2 ≤ N j then partialTrace hb (σ j) else 0).trace) atTop (𝓝 (ρ 2).trace) := by
        simp only [Matrix.trace, Matrix.diag]
        refine tendsto_finsetSum _ fun w _ => ?_
        have hw := hlim 2 w w
        simpa [apply_dite (fun M : Matrix (Fin 2 → Fin D) (Fin 2 → Fin D) ℂ => M w w)] using hw
      have h2 : ∀ᶠ j in atTop, (if hb : 2 ≤ N j then partialTrace hb (σ j) else 0).trace = 1 := by
        filter_upwards [hN.eventually (eventually_ge_atTop 2)] with j hj
        rw [dite_eq_left hj]
        have htr := trace_partialTrace_mul_kron hj (σ j) (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ))
        have hk1 : kronMat (fun _ : Fin 2 => (1 : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
          ext u v; simp only [kronMat, Matrix.one_apply]
          by_cases h : u = v
          · subst h; simp
          · rw [ite_eq_right h]
            obtain ⟨t, ht⟩ : ∃ t, u t ≠ v t := by by_contra h'; push Not at h'; exact h (funext h')
            exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        rw [hk1, Matrix.mul_one] at htr
        have htr' : (partialTrace hj (σ j)).trace = (σ j * 1).trace := by
          rw [htr]; congr 2
          ext u v; simp only [kronMat]
          refine (Finset.prod_congr rfl (g := fun t : Fin (N j) => if u t = v t then (1 : ℂ) else 0) fun t _ => ?_).trans ?_
          · by_cases hk : t.val < 2
            · rw [dite_eq_left hk]; by_cases huv : u t = v t <;> simp [Matrix.one_apply, huv]
            · rw [dite_eq_right hk]; by_cases huv : u t = v t <;> simp [Matrix.one_apply, huv]
          · rw [Matrix.one_apply]
            by_cases h : u = v
            · subst h; simp
            · rw [ite_eq_right h]
              obtain ⟨t, ht⟩ : ∃ t, u t ≠ v t := by by_contra h'; push Not at h'; exact h (funext h')
              exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        rw [htr', Matrix.mul_one, hσ_tr j]
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
    have hD2 : ((D ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h1_int : ∫ z : Simplex M, trFn z ∂μ = 1 := by
      have hC : ((∫ z : Simplex M, trFn z ∂μ : ℝ) : ℂ) = 1 := by
        have hcont : ∀ a : Fin D, Integrable (fun z : Simplex M => (D ^ 2 : ℝ) * z.1 (some (a, a))) μ := fun a =>
          (continuous_const.mul ((continuous_apply (some (a, a))).comp continuous_subtypeVal)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ fun a _ => hcont a, Complex.ofReal_sum]
        have hterm : ∀ a : Fin D, ((∫ z : Simplex M, (D ^ 2 : ℝ) * z.1 (some (a, a)) ∂μ : ℝ) : ℂ) =
            ((D ^ 2 : ℝ) : ℂ) * (ρ 1 * kronMat (fun _ : Fin 1 => povmE D (some (a, a)))).trace := by
          intro a
          rw [integral_const_mul, Complex.ofReal_mul]
          have hm := hmoment 1 (fun _ => some (a, a))
          simp only [Fin.prod_univ_one] at hm
          rw [hm]
        simp_rw [hterm, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
        have hksum : ∑ a : Fin D, kronMat (fun _ : Fin 1 => povmE D (some (a, a))) =
            (((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Fin D) (Fin 1 → Fin D) ℂ) := by
          ext u v
          simp only [Matrix.sum_apply, kronMat, Fin.prod_univ_one, Matrix.smul_apply, smul_eq_mul]
          rw [← Matrix.sum_apply, hsum_diag_E, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
          by_cases h : u = v
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right fun h0 => h (funext fun r => by fin_cases r; exact h0)]
        rw [hksum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one, hρ1_tr, mul_one]
        push_cast; field_simp [hD2]
      exact_mod_cast hC
    have h2_int : ∫ z : Simplex M, (trFn z) ^ 2 ∂μ = 1 := by
      have hC : ((∫ z : Simplex M, (trFn z) ^ 2 ∂μ : ℝ) : ℂ) = 1 := by
        have hexp : ∀ z : Simplex M, (trFn z) ^ 2 =
            ∑ p : Fin D × Fin D, ((D ^ 2 : ℝ) * (D ^ 2 : ℝ)) * (z.1 (some (p.1, p.1)) * z.1 (some (p.2, p.2))) := by
          intro z; unfold trFn; rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hexp]
        have hcont : ∀ p : Fin D × Fin D, Integrable (fun z : Simplex M =>
            ((D ^ 2 : ℝ) * (D ^ 2 : ℝ)) * (z.1 (some (p.1, p.1)) * z.1 (some (p.2, p.2)))) μ := fun p =>
          (continuous_const.mul (((continuous_apply (some (p.1, p.1))).comp continuous_subtypeVal).mul
            ((continuous_apply (some (p.2, p.2))).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ fun p _ => hcont p, Complex.ofReal_sum]
        have hterm : ∀ p : Fin D × Fin D,
            ((∫ z : Simplex M, ((D ^ 2 : ℝ) * (D ^ 2 : ℝ)) *
              (z.1 (some (p.1, p.1)) * z.1 (some (p.2, p.2))) ∂μ : ℝ) : ℂ) =
            (((D ^ 2 : ℝ) : ℂ) * ((D ^ 2 : ℝ) : ℂ)) *
              (ρ 2 * kronMat (fun r : Fin 2 =>
                if r.val = 0 then povmE D (some (p.1, p.1)) else povmE D (some (p.2, p.2)))).trace := by
          intro p
          rw [integral_const_mul, Complex.ofReal_mul, Complex.ofReal_mul]
          have hm := hmoment 2 (fun r : Fin 2 => if r.val = 0 then some (p.1, p.1) else some (p.2, p.2))
          simp only [Fin.prod_univ_two, Fin.val_zero, ite_true, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ite_false] at hm
          have hkeq : kronMat (fun r : Fin 2 => povmE D (if r.val = 0 then some (p.1, p.1) else some (p.2, p.2))) =
              kronMat (fun r : Fin 2 => if r.val = 0 then povmE D (some (p.1, p.1)) else povmE D (some (p.2, p.2))) := by
            congr 1; funext r; split_ifs <;> rfl
          rw [hkeq] at hm
          rw [hm]
        simp_rw [hterm, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
        have hksum : ∑ p : Fin D × Fin D, kronMat (fun r : Fin 2 =>
              if r.val = 0 then povmE D (some (p.1, p.1)) else povmE D (some (p.2, p.2))) =
            ((((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ) * (((1 : ℝ) / (D ^ 2 : ℝ) : ℝ) : ℂ)) •
              (1 : Matrix (Fin 2 → Fin D) (Fin 2 → Fin D) ℂ) := by
          ext u v
          simp only [Matrix.sum_apply, kronMat, Fin.prod_univ_two, Fin.val_zero, ite_true,
            Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ite_false, Fintype.sum_prod_type,
            ← Finset.sum_mul, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
          rw [← Matrix.sum_apply, ← Matrix.sum_apply, hsum_diag_E]
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          by_cases huv : u = v
          · subst huv; simp
          · rw [ite_eq_right huv, mul_zero]
            have hex : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
              by_contra h; push Not at h
              exact huv (funext fun r => by fin_cases r <;> [exact h.1; exact h.2])
            rcases hex with h0 | h0 <;> simp [h0]
        rw [hksum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one, hρ2_tr, mul_one]
        push_cast; field_simp [hD2]
      exact_mod_cast hC
    have hct_tr : Continuous trFn := continuous_finsetSum (X := Simplex M) (M := ℝ) Finset.univ fun a _ =>
      continuous_const.mul ((continuous_apply (some (a, a))).comp continuous_subtypeVal)
    have hsq0 : ∫ z : Simplex M, (trFn z - 1) ^ 2 ∂μ = 0 := by
      have hint1 : Integrable (fun z : Simplex M => (trFn z) ^ 2) μ :=
        (hct_tr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun z : Simplex M => 2 * trFn z) μ :=
        (continuous_const.mul hct_tr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint12 : Integrable (fun z : Simplex M => (trFn z) ^ 2 - 2 * trFn z) μ :=
        hint1.sub hint2
      have hint3 : Integrable (fun _ : Simplex M => (1 : ℝ)) μ :=
        continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hexp : (fun z : Simplex M => (trFn z - 1) ^ 2) =
          fun z => ((trFn z) ^ 2 - 2 * trFn z) + 1 := funext fun z => by ring
      rw [hexp, integral_add hint12 hint3, integral_sub hint1 hint2,
        integral_const_mul, h2_int, h1_int, integral_const, probReal_univ, smul_eq_mul]
      ring
    have hct : Continuous (fun z : Simplex M => (trFn z - 1) ^ 2) :=
      (hct_tr.sub continuous_const).pow 2
    have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsq0
    filter_upwards [hzero] with z hz
    have htz : trFn z = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [htr_eq z, htz]; simp
  -- Step 3: Prove `(reconMat D z.1).PosSemidef` `μ`-a.e. via Bernstein polynomials + countable dense `ℚ + i ℚ`!
  have hpsd_ae : ∀ᵐ z ∂μ, (reconMat D z.1).PosSemidef := by
    -- First show for EVERY `v : Fin D → ℂ`, `0 ≤ (star v ⬝ᵥ (reconMat D z.1 *ᵥ v)).re` `μ`-a.e.!
    have hvec_ae : ∀ v : Fin D → ℂ, ∀ᵐ z ∂μ, 0 ≤ (star v ⬝ᵥ (reconMat D z.1 *ᵥ v)).re := by
      intro v
      let Fv : Matrix (Fin D) (Fin D) ℂ := rankOneMat v
      let qFn : C(Simplex M, ℝ) :=
        ⟨fun z => (star v ⬝ᵥ (reconMat D z.1 *ᵥ v)).re, by
          have hcoord : ∀ p : M, Continuous (fun z : Simplex M => z.1 p) := fun p =>
            (continuous_apply p).comp continuous_subtypeVal
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
          refine continuous_finsetSum (X := Simplex M) (M := ℝ) Finset.univ fun i _ =>
            continuous_finsetSum (X := Simplex M) (M := ℝ) Finset.univ fun j _ => ?_
          refine Complex.continuous_re.comp (continuous_const.mul (Continuous.mul ?_ continuous_const))
          unfold reconMat
          by_cases h1 : i = j
          · simp only [ite_eq_left h1]
            exact Complex.continuous_ofReal.comp (continuous_const.mul (hcoord _))
          · by_cases h2 : i < j
            · simp only [ite_eq_right h1, ite_eq_left h2]
              exact (Complex.continuous_ofReal.comp
                ((continuous_const.mul (hcoord _)).sub
                  (((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2))).add
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  ((((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2).sub
                    (continuous_const.mul (hcoord _)))))
            · simp only [ite_eq_right h1, ite_eq_right h2]
              exact (Complex.continuous_ofReal.comp
                ((continuous_const.mul (hcoord _)).sub
                  (((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2))).sub
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  ((((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2).sub
                    (continuous_const.mul (hcoord _)))))⟩
      -- For EVERY `n` and EVERY word `w : Fin n → M`, `∫ qFn z * (∏ t, z (w t)) ∂μ ≥ 0`!
      have hmon_nn : ∀ (n : ℕ) (w : Fin n → M),
          0 ≤ ∫ z : Simplex M, qFn z * (∏ t : Fin n, z.1 (w t)) ∂μ := by
        intro n w
        have hq_exp : ∀ z : Simplex M, (qFn z : ℂ) =
            ∑ p : Fin D × Fin D, expandCoeff D Fv p * (z.1 (some p) : ℂ) := by
          intro z
          have htr := trace_reconMat_mul hD z.1 Fv
          rw [rankOneMat_trace_mul] at htr
          have him : (star v ⬝ᵥ (reconMat D z.1 *ᵥ v)).im = 0 :=
            isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp (reconMat_conjTranspose D z.1) v
          rw [← htr]
          exact Complex.ext (by simp [qFn]) (by simpa using him.symm)
        have hC : ((∫ z : Simplex M, qFn z * (∏ t : Fin n, z.1 (w t)) ∂μ : ℝ) : ℂ) =
            (ρ (n + 1) * kronMat (Fin.cons Fv (fun t => povmE D (w t)))).trace := by
          have hint_p : ∀ p : Fin D × Fin D,
              Integrable (fun z : Simplex M => expandCoeff D Fv p * ((z.1 (some p) * ∏ t : Fin n, z.1 (w t) : ℝ) : ℂ)) μ := by
            intro p
            refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
            exact ((continuous_apply (some p)).comp continuous_subtypeVal).mul
              (continuous_finsetProd (X := Simplex M) (M := ℝ) Finset.univ fun t _ =>
                (continuous_apply (w t)).comp continuous_subtypeVal)
          have hlhs : ((∫ z : Simplex M, qFn z * (∏ t : Fin n, z.1 (w t)) ∂μ : ℝ) : ℂ) =
              ∫ z : Simplex M, ∑ p : Fin D × Fin D,
                expandCoeff D Fv p * ((z.1 (some p) * ∏ t : Fin n, z.1 (w t) : ℝ) : ℂ) ∂μ := by
            have hof : ((∫ z : Simplex M, qFn z * (∏ t : Fin n, z.1 (w t)) ∂μ : ℝ) : ℂ) =
                ∫ z : Simplex M, ((qFn z * (∏ t : Fin n, z.1 (w t)) : ℝ) : ℂ) ∂μ := by
              simpa only [RCLike.ofReal_eq_complex_ofReal] using
                (integral_ofReal (𝕜 := ℂ) (f := fun z : Simplex M => qFn z * ∏ t : Fin n, z.1 (w t)) (μ := μ)).symm
            rw [hof]
            congr 1; funext z
            rw [Complex.ofReal_mul, hq_exp z, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by push_cast; ring
          rw [hlhs, integral_finsetSum _ fun p _ => hint_p p]
          have hterm : ∀ p : Fin D × Fin D,
              (∫ z : Simplex M, expandCoeff D Fv p * ((z.1 (some p) * ∏ t : Fin n, z.1 (w t) : ℝ) : ℂ) ∂μ) =
              expandCoeff D Fv p * (ρ (n + 1) * kronMat (Fin.cons (povmE D (some p)) (fun t => povmE D (w t)))).trace := by
            intro p
            rw [integral_const_mul]
            have hof : (∫ z : Simplex M, ((z.1 (some p) * ∏ t : Fin n, z.1 (w t) : ℝ) : ℂ) ∂μ) =
                ((∫ z : Simplex M, z.1 (some p) * ∏ t : Fin n, z.1 (w t) ∂μ : ℝ) : ℂ) := by
              simpa only [RCLike.ofReal_eq_complex_ofReal] using
                (integral_ofReal (𝕜 := ℂ) (f := fun z : Simplex M => z.1 (some p) * ∏ t : Fin n, z.1 (w t)) (μ := μ))
            rw [hof]
            congr 1
            have hm := hmoment (n + 1) (Fin.cons (α := fun _ => M) (some p) w)
            have hprod : ∀ z : Simplex M, ∏ r : Fin (n + 1), z.1 (Fin.cons (α := fun _ => M) (some p) w r) =
                z.1 (some p) * ∏ t : Fin n, z.1 (w t) := fun z => by
              rw [Fin.prod_univ_succ]; rfl
            have hk_eq : kronMat (fun r : Fin (n + 1) => povmE D (Fin.cons (α := fun _ => M) (some p) w r)) =
                kronMat (Fin.cons (α := fun _ => Matrix (Fin D) (Fin D) ℂ) (povmE D (some p)) (fun t => povmE D (w t))) := by
              congr 1; funext r; refine Fin.cases rfl (fun _ => rfl) r
            simp_rw [hprod] at hm
            rw [hk_eq] at hm
            exact hm
          have hsmul : ∀ p : Fin D × Fin D,
              expandCoeff D Fv p * (ρ (n + 1) * kronMat (Fin.cons (α := fun _ => Matrix (Fin D) (Fin D) ℂ) (povmE D (some p)) (fun t => povmE D (w t)))).trace =
              (ρ (n + 1) * (expandCoeff D Fv p • kronMat (Fin.cons (α := fun _ => Matrix (Fin D) (Fin D) ℂ) (povmE D (some p)) (fun t => povmE D (w t))))).trace :=
            fun p => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          simp_rw [hterm, hsmul]
          rw [← Matrix.trace_sum, ← Matrix.mul_sum]
          congr 2
          ext u v'
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          conv_rhs => rw [eq_sum_expandCoeff hD Fv, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun p _ => by simp [Matrix.smul_apply, smul_eq_mul]
        -- `ρ (n + 1)` is PSD (limit of PSD partial traces), and `kronMat` of PSD matrices is PSD!
        have hρ_psd : (ρ (n + 1)).PosSemidef := by
          rw [posSemidef_iff_dotProduct_mulVec_of_complex]
          intro x
          have hl : Tendsto (fun j => star x ⬝ᵥ ((if hb : n + 1 ≤ N j then partialTrace hb (σ j) else 0) *ᵥ x))
              atTop (𝓝 (star x ⬝ᵥ (ρ (n + 1) *ᵥ x))) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun u' _ => ?_
            have hu := hlim (n + 1) u u'
            exact tendsto_const_nhds.mul ((hu.congr fun j => by split_ifs <;> rfl).mul tendsto_const_nhds)
          have hev_re : ∀ᶠ j in atTop, 0 ≤ (star x ⬝ᵥ ((if hb : n + 1 ≤ N j then partialTrace hb (σ j) else 0) *ᵥ x)).re := by
            filter_upwards [hN.eventually (eventually_ge_atTop (n + 1))] with j hj
            rw [dite_eq_left hj]
            exact (Complex.nonneg_iff.mp ((partialTrace_posSemidef hj (hσ_psd j)).dotProduct_mulVec_nonneg x)).1
          have hev_im : ∀ᶠ j in atTop, (star x ⬝ᵥ ((if hb : n + 1 ≤ N j then partialTrace hb (σ j) else 0) *ᵥ x)).im = 0 := by
            filter_upwards [hN.eventually (eventually_ge_atTop (n + 1))] with j hj
            rw [dite_eq_left hj]
            exact (Complex.nonneg_iff.mp ((partialTrace_posSemidef hj (hσ_psd j)).dotProduct_mulVec_nonneg x)).2.symm
          rw [Complex.nonneg_iff]
          exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hl) hev_re,
            (tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hl)
              (tendsto_const_nhds.congr' (hev_im.mono fun _ h => h.symm))).symm⟩
        have htr_nn := trace_mul_posSemidef_nonneg hρ_psd
          (kronMat_posSemidef (M := Fin.cons Fv (fun t => povmE D (w t))) fun r => by
            refine Fin.cases ?_ ?_ r
            · simpa using rankOneMat_posSemidef v
            · intro t; simpa using povmE_posSemidef D (w t))
        rw [← hC] at htr_nn
        simpa using (Complex.nonneg_iff.mp htr_nn).1
      -- Apply Bernstein to `g(z) = max 0 (-qFn z)`!
      let g : C(Simplex M, ℝ) := ⟨fun z => max 0 (-qFn z), continuous_const.max qFn.continuous.neg⟩
      have hbern_nn : ∀ (n : ℕ) (hn : 0 < n), 0 ≤ ∫ z : Simplex M, qFn z * bernstein hn g z ∂μ := by
        intro n hn
        have hexp : ∀ z : Simplex M, qFn z * bernstein hn g z =
            ∑ w : Fin n → M, g (empFreq hn w) * (qFn z * ∏ t : Fin n, z.1 (w t)) := fun z => by
          unfold bernstein; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        simp_rw [hexp]
        have hint_w : ∀ w : Fin n → M,
            Integrable (fun z : Simplex M => g (empFreq hn w) * (qFn z * ∏ t : Fin n, z.1 (w t))) μ := fun w =>
          (continuous_const.mul (qFn.continuous.mul
            (continuous_finsetProd (X := Simplex M) (M := ℝ) Finset.univ fun t _ =>
              (continuous_apply (w t)).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum Finset.univ fun w _ => hint_w w]
        refine Finset.sum_nonneg fun w _ => ?_
        rw [integral_const_mul]
        exact mul_nonneg (le_max_left 0 _) (hmon_nn n w)
      have hprod_nn : 0 ≤ ∫ z : Simplex M, qFn z * g z ∂μ := by
        by_contra hlt; push Not at hlt
        let ε := (-(∫ z : Simplex M, qFn z * g z ∂μ)) / (‖qFn‖ + 1)
        have hε : 0 < ε := div_pos (by linarith) (by positivity)
        obtain ⟨N₀, hN₀⟩ := bernstein_tendsto_uniform g ε hε
        let n := max N₀ 1
        have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
        have hdiff_le : |∫ z : Simplex M, qFn z * bernstein hn g z ∂μ - ∫ z : Simplex M, qFn z * g z ∂μ| ≤
            ‖qFn‖ * ε := by
          have hint1 : Integrable (fun z : Simplex M => qFn z * bernstein hn g z) μ :=
            (qFn.continuous.mul (continuous_finsetSum _ fun w _ => continuous_const.mul
              (continuous_finsetProd _ fun t _ => (continuous_apply (w t)).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint2 : Integrable (fun z : Simplex M => qFn z * g z) μ :=
            (qFn.continuous.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hint1 hint2]
          calc
            |∫ z, (qFn z * bernstein hn g z - qFn z * g z) ∂μ|
                ≤ ∫ z, |qFn z * bernstein hn g z - qFn z * g z| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ _z, (‖qFn‖ * ε) ∂μ := by
              refine integral_mono ((hint1.sub hint2).abs)
                (continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun z => ?_
              rw [← mul_sub, abs_mul]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm qFn z)
                (le_of_lt (hN₀ n hn (le_max_left _ _) z)) (abs_nonneg _) (norm_nonneg _)
            _ = ‖qFn‖ * ε := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        have h1 := hbern_nn n hn
        have h2 : ‖qFn‖ * ε < -(∫ z : Simplex M, qFn z * g z ∂μ) := by
          dsimp only [ε]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < ‖qFn‖ + 1)]
          nlinarith [norm_nonneg qFn]
        linarith [(abs_le.mp hdiff_le).2]
      -- Since `qFn z * g z = -(g z)² ≤ 0`, `∫ (g z)² ∂μ = 0`, so `g z = 0` `μ`-a.e.!
      have hsq_eq : ∀ z : Simplex M, qFn z * g z = -(g z) ^ 2 := fun z => by
        change qFn z * max 0 (-qFn z) = -(max 0 (-qFn z)) ^ 2
        by_cases hq : 0 ≤ qFn z
        · rw [max_eq_left (by linarith)]; ring
        · rw [max_eq_right (by linarith)]; ring
      have hgsq0 : ∫ z : Simplex M, (g z) ^ 2 ∂μ = 0 := by
        have hneg : ∫ z : Simplex M, -(g z) ^ 2 ∂μ = -(∫ z : Simplex M, (g z) ^ 2 ∂μ) := integral_neg _
        have hge0 : 0 ≤ ∫ z : Simplex M, (g z) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        simp_rw [hsq_eq] at hprod_nn
        linarith
      have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hgsq0
      filter_upwards [hzero] with z hz
      have hg0 : max 0 (-qFn z) = 0 := sq_eq_zero_iff.mp hz
      have hle0 : -qFn z ≤ 0 := (le_max_right 0 (-qFn z)).trans_eq hg0
      have hq_def : qFn z = (star v ⬝ᵥ (reconMat D z.1 *ᵥ v)).re := rfl
      linarith
    -- Intersect over the countable dense family `Fin D → ℚ × ℚ`!
    let ratVec : (Fin D → ℚ × ℚ) → (Fin D → ℂ) := fun q i => ((q i).1 : ℂ) + Complex.I * ((q i).2 : ℂ)
    have hall_rat : ∀ᵐ z ∂μ, ∀ q : Fin D → ℚ × ℚ,
        0 ≤ (star (ratVec q) ⬝ᵥ (reconMat D z.1 *ᵥ ratVec q)).re :=
      ae_all_iff.mpr fun q => hvec_ae (ratVec q)
    filter_upwards [hall_rat] with z hz
    rw [posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    have him : (star x ⬝ᵥ (reconMat D z.1 *ᵥ x)).im = 0 :=
      isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp (reconMat_conjTranspose D z.1) x
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    -- Approximate `x` by `ratVec (q n)`!
    have hex_q : ∀ n : ℕ, ∃ q : Fin D → ℚ × ℚ, ∀ i : Fin D, ‖ratVec q i - x i‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hi : ∀ i : Fin D, ∃ qr : ℚ × ℚ, ‖((qr.1 : ℂ) + Complex.I * (qr.2 : ℂ)) - x i‖ < 1 / ((n : ℝ) + 1) := by
        intro i
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (x i).re hpos)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (sub_lt_self (x i).im hpos)
        refine ⟨(a, b), ?_⟩
        have hre : |((a : ℝ) - (x i).re)| < 1 / (2 * ((n : ℝ) + 1)) := by rw [abs_lt]; constructor <;> linarith
        have him' : |((b : ℝ) - (x i).im)| < 1 / (2 * ((n : ℝ) + 1)) := by rw [abs_lt]; constructor <;> linarith
        have hde : ((a : ℂ) + Complex.I * (b : ℂ)) - x i =
            (((a : ℝ) - (x i).re : ℝ) : ℂ) + Complex.I * (((b : ℝ) - (x i).im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hde]
        calc
          ‖(((a : ℝ) - (x i).re : ℝ) : ℂ) + Complex.I * (((b : ℝ) - (x i).im : ℝ) : ℂ)‖
              ≤ ‖(((a : ℝ) - (x i).re : ℝ) : ℂ)‖ + ‖Complex.I * (((b : ℝ) - (x i).im : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |(a : ℝ) - (x i).re| + |(b : ℝ) - (x i).im| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add hre him'
          _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
      choose q hq using hi
      exact ⟨q, hq⟩
    choose q hq using hex_q
    have hlim_q : Tendsto (fun n => ratVec (q n)) atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [dist_eq_norm]
      refine (hq n i).trans ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [div_lt_iff₀ hε] at h1
      linarith
    have hcont_quad : Continuous (fun y : Fin D → ℂ => (star y ⬝ᵥ (reconMat D z.1 *ᵥ y)).re) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_apply i)).mul
        (continuous_const.mul (continuous_apply j)))
    exact ge_of_tendsto ((hcont_quad.tendsto x).comp hlim_q) (Eventually.of_forall fun n => hz (q n))
  -- Step 4: Every `b`-site entry `ρ b w w'` equals `∫ ∏ r, reconMat D z (w r) (w' r) ∂μ`!
  refine ⟨μ, hprobμ, hpsd_ae.and htr_ae, fun b w w' => ?_⟩
  rw [multi_entry_eq_sum_trace_povmE hD (ρ b) w w']
  have hterm : ∀ p : Fin b → Fin D × Fin D,
      (ρ b * kronMat (fun r => povmE D (some (p r)))).trace =
      ∫ z : Simplex M, ((∏ r : Fin b, (reconMat D z.1 * povmE D (some (p r))).trace)) ∂μ := by
    intro p
    rw [← hmoment b (fun r => some (p r))]
    have hof : ((∫ z : Simplex M, (∏ r : Fin b, z.1 (some (p r))) ∂μ : ℝ) : ℂ) =
        ∫ z : Simplex M, ((∏ r : Fin b, z.1 (some (p r)) : ℝ) : ℂ) ∂μ := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (f := fun z : Simplex M => ∏ r : Fin b, z.1 (some (p r))) (μ := μ)).symm
    rw [hof]
    congr 1; funext z
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun r _ => (trace_reconMat_povmE hD z.1 (p r)).symm
  simp_rw [hterm]
  have hint_p : ∀ p : Fin b → Fin D × Fin D,
      Integrable (fun z : Simplex M => (∏ r : Fin b, unitCoeff D (w' r) (w r) (p r)) *
        (∏ r : Fin b, (reconMat D z.1 * povmE D (some (p r))).trace)) μ := by
    intro p
    have hpt : ∀ z : Simplex M,
        (∏ r : Fin b, (reconMat D z.1 * povmE D (some (p r))).trace) =
        ((∏ r : Fin b, z.1 (some (p r)) : ℝ) : ℂ) := fun z => by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun r _ => trace_reconMat_povmE hD z.1 (p r)
    simp_rw [hpt]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetProd (X := Simplex M) (M := ℝ) Finset.univ fun r _ =>
        (continuous_apply (some (p r))).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => hint_p p]
  congr 1; funext z
  have he := multi_entry_eq_sum_trace_povmE hD (kronMat (fun _ : Fin b => reconMat D z.1)) w w'
  have hk_tr : ∀ p : Fin b → Fin D × Fin D,
      (kronMat (fun _ : Fin b => reconMat D z.1) * kronMat (fun r => povmE D (some (p r)))).trace =
      ∏ r : Fin b, (reconMat D z.1 * povmE D (some (p r))).trace := by
    intro p
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronMat]
    have hpt : ∀ u v : Fin b → Fin D,
        (∏ r : Fin b, reconMat D z.1 (u r) (v r)) * (∏ r : Fin b, povmE D (some (p r)) (v r) (u r)) =
        ∏ r : Fin b, (reconMat D z.1 (u r) (v r) * povmE D (some (p r)) (v r) (u r)) := fun u v =>
      (Finset.prod_mul_distrib).symm
    simp_rw [hpt]
    have hinner : ∀ u : Fin b → Fin D,
        ∑ v : Fin b → Fin D, ∏ r : Fin b, (reconMat D z.1 (u r) (v r) * povmE D (some (p r)) (v r) (u r)) =
        ∏ r : Fin b, ∑ k : Fin D, (reconMat D z.1 (u r) k * povmE D (some (p r)) k (u r)) := fun u =>
      (Fintype.prod_sum (fun r k => reconMat D z.1 (u r) k * povmE D (some (p r)) k (u r))).symm
    simp_rw [hinner]
    exact (Fintype.prod_sum (fun r i => ∑ k : Fin D, reconMat D z.1 i k * povmE D (some (p r)) k i)).symm
  simp_rw [hk_tr] at he
  exact he.symm

end FiniteDeFinetti

/-! ## Single-Space Nested Quantum de Finetti on `SubStateSpace α` -/

section NestedDeFinetti

/-- The compact space of sub-normalized positive kernels on a countable index type `α`:
every finite principal submatrix `A|_S` is positive semidefinite and has trace `≤ 1`. -/
def SubState (α : Type) : Set (α × α → ℂ) :=
  { A | (∀ (S : Finset α), (Matrix.of fun i j : ↥S => A (i.1, j.1)).PosSemidef) ∧
        (∀ (S : Finset α), ∑ i ∈ S, (A (i, i)).re ≤ 1) }

/-- Subtype of sub-normalized positive kernels on `α`. -/
abbrev SubStateSpace (α : Type) := ↥(SubState α)

instance instMeasurableSpaceSubState (α : Type) : MeasurableSpace (SubStateSpace α) :=
  borel (SubStateSpace α)

instance instBorelSpaceSubState (α : Type) : BorelSpace (SubStateSpace α) := ⟨rfl⟩

theorem subState_norm_le_one {α : Type} {A : α × α → ℂ} (hA : A ∈ SubState α) (i j : α) :
    ‖A (i, j)‖ ≤ 1 := by
  let S : Finset α := {i, j}
  have hiS : i ∈ S := Finset.mem_insert_self i {j}
  have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hpsd := hA.1 S
  have htr := hA.2 S
  have hii : 0 ≤ (A (i, i)).re ∧ (A (i, i)).re ≤ 1 := by
    have h1 := (Complex.nonneg_iff.mp ((hA.1 {i}).dotProduct_mulVec_nonneg (fun _ => 1))).1
    have h2 := hA.2 {i}
    simpa [dotProduct, Matrix.mulVec] using And.intro h1 h2
  have hjj : 0 ≤ (A (j, j)).re ∧ (A (j, j)).re ≤ 1 := by
    have h1 := (Complex.nonneg_iff.mp ((hA.1 {j}).dotProduct_mulVec_nonneg (fun _ => 1))).1
    have h2 := hA.2 {j}
    simpa [dotProduct, Matrix.mulVec] using And.intro h1 h2
  by_cases hij : i = j
  · subst hij
    have him : (A (i, i)).im = 0 := by
      have := (Complex.nonneg_iff.mp ((hA.1 {i}).dotProduct_mulVec_nonneg (fun _ => 1))).2
      simpa [dotProduct, Matrix.mulVec] using this.symm
    have heq : A (i, i) = ((A (i, i)).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hii.1]
    exact hii.2
  · -- Test `x = e_i - conj(A(i,j)) / ‖A(i,j)‖ • e_j` (or directly `x_i = ‖A(i,j)‖`, `x_j = -conj(A(i,j))`!)
    have hHerm : A (j, i) = conj (A (i, j)) := by
      have hH := hpsd.isHermitian
      have := congrArg (fun M => M ⟨j, hjS⟩ ⟨i, hiS⟩) hH
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this.symm
    let x : ↥S → ℂ := fun k =>
      if k.1 = i then (‖A (i, j)‖ : ℂ) else -conj (A (i, j))
    have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg x)).1
    have hsum : star x ⬝ᵥ ((Matrix.of fun a b : ↥S => A (a.1, b.1)) *ᵥ x) =
        ((‖A (i, j)‖ ^ 2 : ℝ) : ℂ) * A (i, i) +
        ((‖A (i, j)‖ ^ 2 : ℝ) : ℂ) * A (j, j) -
        (2 : ℂ) * ((‖A (i, j)‖ ^ 3 : ℝ) : ℂ) := by
      have hS2 : (Finset.univ : Finset ↥S) = {⟨i, hiS⟩, ⟨j, hjS⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        simpa [S] using hk
      have hne_sub : (⟨i, hiS⟩ : ↥S) ≠ ⟨j, hjS⟩ := fun h => hij (congrArg Subtype.val h)
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, hS2, Finset.sum_pair hne_sub, Pi.star_apply, RCLike.star_def]
      simp only [x, if_pos rfl, if_neg (Ne.symm hij), map_neg, starRingEnd_self_apply,
        Complex.conj_ofReal, hHerm]
      have hnorm_sq : A (i, j) * conj (A (i, j)) = ((‖A (i, j)‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hnorm_sq' : conj (A (i, j)) * A (i, j) = ((‖A (i, j)‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, hnorm_sq]
      push_cast
      linear_combination (A (j, j) - ((‖A (i, j)‖ : ℝ) : ℂ)) * hnorm_sq' - ((‖A (i, j)‖ : ℝ) : ℂ) * hnorm_sq
    rw [hsum] at hq
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hq
    have htr2 : (A (i, i)).re + (A (j, j)).re ≤ 1 := by
      simpa [S, Finset.sum_pair hij] using htr
    have hnorm_nn : 0 ≤ ‖A (i, j)‖ := norm_nonneg _
    by_cases h0 : ‖A (i, j)‖ = 0
    · linarith
    · have hpos : 0 < ‖A (i, j)‖ ^ 2 := by positivity
      have h1 : 2 * ‖A (i, j)‖ ^ 3 ≤ ‖A (i, j)‖ ^ 2 * ((A (i, i)).re + (A (j, j)).re) := by linarith
      have h2 : 2 * ‖A (i, j)‖ ^ 3 ≤ ‖A (i, j)‖ ^ 2 := by nlinarith
      nlinarith

instance instCompactSpaceSubState (α : Type) : CompactSpace (SubStateSpace α) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed (SubState α) := by
    have h1 : IsClosed { A : α × α → ℂ | ∀ S : Finset α, (Matrix.of fun i j : ↥S => A (i.1, j.1)).PosSemidef } := by
      have heq : { A : α × α → ℂ | ∀ S : Finset α, (Matrix.of fun i j : ↥S => A (i.1, j.1)).PosSemidef } =
          ⋂ (S : Finset α) (x : ↥S → ℂ),
            { A : α × α → ℂ | 0 ≤ (star x ⬝ᵥ ((Matrix.of fun i j : ↥S => A (i.1, j.1)) *ᵥ x)).re ∧
              (star x ⬝ᵥ ((Matrix.of fun i j : ↥S => A (i.1, j.1)) *ᵥ x)).im = 0 } := by
        ext A
        simp only [Set.mem_setOf_eq, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec_of_complex,
          Complex.nonneg_iff, eq_comm (a := (0 : ℝ))]
      rw [heq]
      refine isClosed_iInter fun S => isClosed_iInter fun x => ?_
      have hcont : Continuous (fun A : α × α → ℂ =>
          star x ⬝ᵥ ((Matrix.of fun i j : ↥S => A (i.1, j.1)) *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact continuous_const.mul ((continuous_apply (i.1, j.1)).mul continuous_const)
      exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have h2 : IsClosed { A : α × α → ℂ | ∀ S : Finset α, ∑ i ∈ S, (A (i, i)).re ≤ 1 } := by
      have heq2 : { A : α × α → ℂ | ∀ S : Finset α, ∑ i ∈ S, (A (i, i)).re ≤ 1 } =
          ⋂ S : Finset α, { A : α × α → ℂ | ∑ i ∈ S, (A (i, i)).re ≤ 1 } := by
        ext A; simp
      rw [heq2]
      exact isClosed_iInter fun S => isClosed_le
        (continuous_finsetSum (X := α × α → ℂ) (M := ℝ) S fun i _ =>
          Complex.continuous_re.comp (continuous_apply (i, i)))
        continuous_const
    exact h1.inter h2
  have hsub : SubState α ⊆ Set.pi Set.univ fun _ : α × α => Metric.closedBall (0 : ℂ) 1 := by
    intro A hA p _
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact subState_norm_le_one hA p.1 p.2
  exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed hsub

/-- Zero-pad a PSD sub-normalized matrix on `S` into `SubStateSpace α`. -/
def zeroPadSubState {α : Type} [DecidableEq α] (S : Finset α)
    (B : Matrix ↥S ↥S ℂ) (hpsd : B.PosSemidef) (htr : (B.trace).re ≤ 1) :
    SubStateSpace α :=
  ⟨fun p => if h : p.1 ∈ S ∧ p.2 ∈ S then B ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0, by
    constructor
    · intro T
      rw [posSemidef_iff_dotProduct_mulVec_of_complex]
      intro x
      let y : ↥S → ℂ := fun i => if h : i.1 ∈ T then x ⟨i.1, h⟩ else 0
      have heq : star x ⬝ᵥ ((Matrix.of fun i j : ↥T => if h : i.1 ∈ S ∧ j.1 ∈ S then B ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0) *ᵥ x) =
          star y ⬝ᵥ (B *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
        let U := T ∪ S
        let fx (a : α) : ℂ := if h : a ∈ T then x ⟨a, h⟩ else 0
        let fB (a b : α) : ℂ := if h : a ∈ S ∧ b ∈ S then B ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
        have hL : ∑ i : ↥T, ∑ j : ↥T, conj (x i) *
            ((if h : i.1 ∈ S ∧ j.1 ∈ S then B ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0) * x j) =
            ∑ a ∈ U, ∑ b ∈ U, conj (fx a) * (fB a b * fx b) := by
          rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha => by simp [fx, ha])]
          rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_subset Finset.subset_union_left (fun b _ hb => by simp [fx, hb])]
          rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun j _ => by simp [fx, fB, i.2, j.2]
        have hR : ∑ i : ↥S, ∑ j : ↥S, conj (y i) * (B i j * y j) =
            ∑ a ∈ U, ∑ b ∈ U, conj (fx a) * (fB a b * fx b) := by
          rw [← Finset.sum_subset Finset.subset_union_right (fun a _ ha => by
            refine Finset.sum_eq_zero fun b _ => by simp [fB, ha])]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_subset Finset.subset_union_right (fun b _ hb => by simp [fB, hb])]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun j _ => by simp [y, fx, fB, i.2, j.2]
        exact hL.trans hR.symm
      rw [heq]
      exact hpsd.dotProduct_mulVec_nonneg y
    · intro T
      have h1 : ∑ i ∈ T, (if h : i ∈ S ∧ i ∈ S then B ⟨i, h.1⟩ ⟨i, h.2⟩ else 0).re =
          ∑ i ∈ T ∩ S, (if h : i ∈ S then (B ⟨i, h⟩ ⟨i, h⟩).re else 0) := by
        rw [← Finset.sum_sdiff (s₁ := T ∩ S) (s₂ := T) Finset.inter_subset_left]
        have hz : ∑ i ∈ T \ (T ∩ S), (if h : i ∈ S ∧ i ∈ S then B ⟨i, h.1⟩ ⟨i, h.2⟩ else 0).re = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnot : i ∉ S := fun hs => (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hs⟩)
            simp [hnot]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
      rw [h1]
      have h2 : ∑ i ∈ T ∩ S, (if h : i ∈ S then (B ⟨i, h⟩ ⟨i, h⟩).re else 0) ≤
          ∑ i ∈ S, (if h : i ∈ S then (B ⟨i, h⟩ ⟨i, h⟩).re else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i hi _ => ?_
        rw [dif_pos hi]
        have hdiag := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (Pi.single ⟨i, hi⟩ 1))).1
        have hval : star (Pi.single (⟨i, hi⟩ : ↥S) (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single ⟨i, hi⟩ 1) = B ⟨i, hi⟩ ⟨i, hi⟩ := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rwa [hval] at hdiag
      have h3 : ∑ i ∈ S, (if h : i ∈ S then (B ⟨i, h⟩ ⟨i, h⟩).re else 0) = (B.trace).re := by
        rw [Matrix.trace, Complex.re_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      linarith⟩

/-- **Single-space nested Quantum de Finetti theorem**:
given a countable index type `α`, a monotone exhaustion `F : ℕ → Finset α`, and for each `L` a
sequence of permutation-invariant `N_j`-site density matrices `σ L j` on `Option ↥(F L)` whose
`b`-site partial traces converge to `ρ L b` with consistent retained corners across `L ≤ L'`,
there exists a SINGLE regular Borel probability measure `μ` on the compact second-countable
space `SubStateSpace α` such that for EVERY `L`, EVERY `b`, and EVERY `w w' : Fin b → ↥(F L)`:
`ρ L b (some ∘ w) (some ∘ w') = ∫ A : SubStateSpace α, (∏ r : Fin b, A.1 ((w r).1, (w' r).1)) ∂μ`. -/
theorem nested_quantum_de_finetti {α : Type} [Countable α] [DecidableEq α]
    (F : ℕ → Finset α) (hFmono : Monotone F)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ L j, Matrix (Fin (N j) → Option ↥(F L)) (Fin (N j) → Option ↥(F L)) ℂ)
    (hσ_psd : ∀ L j, (σ L j).PosSemidef)
    (hσ_tr : ∀ L j, (σ L j).trace = 1)
    (hσ_inv : ∀ L j (π : Perm (Fin (N j))) (w w' : Fin (N j) → Option ↥(F L)),
      σ L j (w ∘ π) (w' ∘ π) = σ L j w w')
    (ρ : ∀ L b : ℕ, Matrix (Fin b → Option ↥(F L)) (Fin b → Option ↥(F L)) ℂ)
    (hlim : ∀ L b (w w' : Fin b → Option ↥(F L)),
      Tendsto (fun j => if hb : b ≤ N j then partialTrace hb (σ L j) w w' else 0) atTop (𝓝 (ρ L b w w')))
    (hcons : ∀ {L L' : ℕ} (hLL : L ≤ L') (b : ℕ) (w w' : Fin b → ↥(F L)),
      ρ L' b (fun r => some ⟨(w r).1, hFmono hLL (w r).2⟩)
             (fun r => some ⟨(w' r).1, hFmono hLL (w' r).2⟩) =
      ρ L b (fun r => some (w r)) (fun r => some (w' r))) :
    ∃ μ : Measure (SubStateSpace α),
      IsProbabilityMeasure μ ∧
      ∀ (L b : ℕ) (w w' : Fin b → ↥(F L)),
        ρ L b (fun r => some (w r)) (fun r => some (w' r)) =
          ∫ A : SubStateSpace α, (∏ r : Fin b, A.1 ((w r).1, (w' r).1)) ∂μ := by
  -- For each `L`, run `finite_quantum_de_finetti` on `Option ↥(F L) ≃ Fin D_L` and push forward into `SubStateSpace α`!
  have hex_L : ∀ L : ℕ, ∃ (ΛL : StrongDual ℝ C(SubStateSpace α, ℝ)),
      ‖ΛL‖ ≤ 1 ∧
      (∀ f : C(SubStateSpace α, ℝ), (∀ A, 0 ≤ f A) → 0 ≤ ΛL f) ∧
      ΛL (ContinuousMap.const _ 1) = 1 ∧
      ∀ (b : ℕ) (w w' : Fin b → ↥(F L)),
        ρ L b (fun r => some (w r)) (fun r => some (w' r)) =
          (ΛL ⟨fun A => (∏ r : Fin b, A.1 ((w r).1, (w' r).1)).re,
              Complex.continuous_re.comp (continuous_finsetProd _ fun r _ =>
                (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal)⟩ : ℂ) +
          Complex.I *
          (ΛL ⟨fun A => (∏ r : Fin b, A.1 ((w r).1, (w' r).1)).im,
              Complex.continuous_im.comp (continuous_finsetProd _ fun r _ =>
                (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal)⟩ : ℂ) := by
    intro L
    let D := Fintype.card (Option ↥(F L))
    have hD : 0 < D := Fintype.card_pos_iff.mpr ⟨none⟩
    let e : Option ↥(F L) ≃ Fin D := Fintype.equivFin _
    let σ' : ∀ j, Matrix (Fin (N j) → Fin D) (Fin (N j) → Fin D) ℂ :=
      fun j w w' => σ L j (e.symm ∘ w) (e.symm ∘ w')
    let ρ' : ∀ b, Matrix (Fin b → Fin D) (Fin b → Fin D) ℂ :=
      fun b w w' => ρ L b (e.symm ∘ w) (e.symm ∘ w')
    have hσ'_psd : ∀ j, (σ' j).PosSemidef := fun j => by
      let compE : (Fin (N j) → Fin D) ≃ (Fin (N j) → Option ↥(F L)) := Equiv.arrowCongr (Equiv.refl _) e.symm
      rw [posSemidef_iff_dotProduct_mulVec_of_complex]
      intro x
      have h1 : star x ⬝ᵥ (σ' j *ᵥ x) = star (x ∘ compE.symm) ⬝ᵥ (σ L j *ᵥ (x ∘ compE.symm)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        simp_rw [Finset.mul_sum]
        refine Fintype.sum_equiv compE _ _ fun u => ?_
        refine Fintype.sum_equiv compE _ _ fun v => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      rw [h1]; exact (hσ_psd L j).dotProduct_mulVec_nonneg _
    have hσ'_tr : ∀ j, (σ' j).trace = 1 := fun j => by
      let compE : (Fin (N j) → Fin D) ≃ (Fin (N j) → Option ↥(F L)) := Equiv.arrowCongr (Equiv.refl _) e.symm
      rw [← hσ_tr L j]; simp only [Matrix.trace, Matrix.diag]
      exact Fintype.sum_equiv compE _ _ fun u => rfl
    have hσ'_inv : ∀ j (π : Perm (Fin (N j))) (w w' : Fin (N j) → Fin D),
        σ' j (w ∘ π) (w' ∘ π) = σ' j w w' := fun j π w w' =>
      hσ_inv L j π (e.symm ∘ w) (e.symm ∘ w')
    have hlim' : ∀ b w w',
        Tendsto (fun j => if hb : b ≤ N j then partialTrace hb (σ' j) w w' else 0) atTop (𝓝 (ρ' b w w')) := by
      intro b w w'
      have h1 := hlim L b (e.symm ∘ w) (e.symm ∘ w')
      refine h1.congr fun j => ?_
      by_cases hb : b ≤ N j
      · rw [dif_pos hb, dif_pos hb]
        unfold partialTrace σ'
        let compU : (Fin (N j - b) → Option ↥(F L)) ≃ (Fin (N j - b) → Fin D) :=
          Equiv.arrowCongr (Equiv.refl _) e
        refine Fintype.sum_equiv compU _ _ fun u => ?_
        have hc : ∀ (x : Fin b → Fin D),
            e.symm ∘ concatWord hb x (compU u) = concatWord hb (e.symm ∘ x) u := by
          intro x; funext t; by_cases ht : t.val < b <;> simp [concatWord, ht, compU]
        rw [hc w, hc w']
      · rw [dif_neg hb, dif_neg hb]
    obtain ⟨μL, hprobL, haeL, hrepL⟩ :=
      finite_quantum_de_finetti hD N hN σ' hσ'_psd hσ'_tr hσ'_inv ρ' hlim'
    -- Map `z` to `SubStateSpace α` (zero-padding the `some` corner when valid, else `0` kernel)!
    let zeroSub : SubStateSpace α := ⟨fun _ => 0,
      ⟨fun _ => Matrix.PosSemidef.zero, fun _ => by simp⟩⟩
    let toSub (z : Simplex (Option (Fin D × Fin D))) : SubStateSpace α :=
      if h : (reconMat D z.1).PosSemidef ∧ (reconMat D z.1).trace = 1 then
        let B : Matrix ↥(F L) ↥(F L) ℂ := fun a b => reconMat D z.1 (e (some a)) (e (some b))
        have hBpsd : B.PosSemidef := by
          rw [posSemidef_iff_dotProduct_mulVec_of_complex]
          intro x
          let y : Fin D → ℂ := fun k => match e.symm k with | some a => x a | none => 0
          have heq : star x ⬝ᵥ (B *ᵥ x) = star y ⬝ᵥ (reconMat D z.1 *ᵥ y) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
            symm
            refine (Fintype.sum_equiv e.symm _
              (fun o => ∑ j : Fin D, conj (y (e o)) * (reconMat D z.1 (e o) j * y j))
              fun k => by simp).trans ?_
            rw [Fintype.sum_option]
            have h0 : ∑ j : Fin D, conj (y (e none)) * (reconMat D z.1 (e none) j * y j) = 0 := by
              simp [y]
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun a _ => ?_
            refine (Fintype.sum_equiv e.symm _
              (fun o => conj (y (e (some a))) * (reconMat D z.1 (e (some a)) (e o) * y (e o)))
              fun j => by simp).trans ?_
            rw [Fintype.sum_option]; simp [y, B]
          rw [heq]; exact h.1.dotProduct_mulVec_nonneg y
        have hBtr : (B.trace).re ≤ 1 := by
          have hsum : ∑ k : Fin D, (reconMat D z.1 k k).re = 1 := by
            have := congrArg Complex.re h.2
            simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
          have h1 : (B.trace).re = ∑ a : ↥(F L), (reconMat D z.1 (e (some a)) (e (some a))).re := by
            simp [Matrix.trace, Matrix.diag, Complex.re_sum, B]
          have h2 : ∑ k : Fin D, (reconMat D z.1 k k).re =
              (reconMat D z.1 (e none) (e none)).re + ∑ a : ↥(F L), (reconMat D z.1 (e (some a)) (e (some a))).re := by
            refine (Fintype.sum_equiv e.symm _ (fun o => (reconMat D z.1 (e o) (e o)).re) fun k => by simp).trans ?_
            rw [Fintype.sum_option]
          have hnn : 0 ≤ (reconMat D z.1 (e none) (e none)).re := by
            have hq := (Complex.nonneg_iff.mp (h.1.dotProduct_mulVec_nonneg (Pi.single (e none) 1))).1
            have hval : star (Pi.single (e none) (1 : ℂ)) ⬝ᵥ (reconMat D z.1 *ᵥ Pi.single (e none) 1) =
                reconMat D z.1 (e none) (e none) := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            rwa [hval] at hq
          linarith
        zeroPadSubState (F L) B hBpsd hBtr
      else zeroSub
    -- Notice `toSub` is Borel measurable on the full-measure closed set `G = {z | PSD ∧ Tr = 1}`!
    have htoSub_meas : Measurable toSub := by
      -- The good set `G` is closed (hence measurable), and on `G` `toSub` is continuous!
      have hrecon_cont : ∀ i j : Fin D, Continuous (fun z : Simplex (Option (Fin D × Fin D)) => reconMat D z.1 i j) := by
        intro i j
        have hcoord : ∀ p : Option (Fin D × Fin D), Continuous (fun z : Simplex (Option (Fin D × Fin D)) => z.1 p) :=
          fun p => (continuous_apply p).comp continuous_subtypeVal
        unfold reconMat
        by_cases h1 : i = j
        · simp only [if_pos h1]
          exact Complex.continuous_ofReal.comp (continuous_const.mul (hcoord _))
        · by_cases h2 : i < j
          · simp only [if_neg h1, if_pos h2]
            exact (Complex.continuous_ofReal.comp
              ((continuous_const.mul (hcoord _)).sub
                (((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2).sub
                  (continuous_const.mul (hcoord _)))))
          · simp only [if_neg h1, if_neg h2]
            exact (Complex.continuous_ofReal.comp
              ((continuous_const.mul (hcoord _)).sub
                (((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2))).sub
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((((continuous_const.mul (hcoord _)).add (continuous_const.mul (hcoord _))).div_const 2).sub
                  (continuous_const.mul (hcoord _)))))
      have hGclosed : IsClosed { z : Simplex (Option (Fin D × Fin D)) |
          (reconMat D z.1).PosSemidef ∧ (reconMat D z.1).trace = 1 } := by
        have h1 : IsClosed { z : Simplex (Option (Fin D × Fin D)) | (reconMat D z.1).PosSemidef } := by
          have heq : { z : Simplex (Option (Fin D × Fin D)) | (reconMat D z.1).PosSemidef } =
              ⋂ x : Fin D → ℂ, { z | 0 ≤ (star x ⬝ᵥ (reconMat D z.1 *ᵥ x)).re ∧
                (star x ⬝ᵥ (reconMat D z.1 *ᵥ x)).im = 0 } := by
            ext z; simp [posSemidef_iff_dotProduct_mulVec_of_complex, Complex.nonneg_iff, eq_comm (a := (0 : ℝ))]
          rw [heq]
          refine isClosed_iInter fun x => ?_
          have hq : Continuous (fun z : Simplex (Option (Fin D × Fin D)) => star x ⬝ᵥ (reconMat D z.1 *ᵥ x)) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              continuous_const.mul ((hrecon_cont i j).mul continuous_const)
          exact (isClosed_le continuous_const (Complex.continuous_re.comp hq)).inter
            (isClosed_eq (Complex.continuous_im.comp hq) continuous_const)
        have h2 : IsClosed { z : Simplex (Option (Fin D × Fin D)) | (reconMat D z.1).trace = 1 } :=
          isClosed_eq (continuous_finsetSum _ fun i _ => hrecon_cont i i) continuous_const
        exact h1.inter h2
      -- Check measurability coordinatewise via `comap` + `Pi.borelSpace`!
      have hmeas_eq : (instMeasurableSpaceSubState α) =
          MeasurableSpace.comap (Subtype.val : SubStateSpace α → (α × α → ℂ)) MeasurableSpace.pi := by
        rw [@BorelSpace.measurable_eq (α × α → ℂ) _ _ Pi.borelSpace]
        change MeasurableSpace.generateFrom _ =
          MeasurableSpace.comap Subtype.val (MeasurableSpace.generateFrom _)
        rw [MeasurableSpace.comap_generateFrom]
        congr 1
      rw [measurable_iff_comap_le, hmeas_eq, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
      change Measurable (fun z => (toSub z).1)
      refine measurable_pi_iff.mpr fun p => ?_
      have heq : (fun z => (toSub z).1 p) = fun z =>
          if (reconMat D z.1).PosSemidef ∧ (reconMat D z.1).trace = 1 then
            (if h : p.1 ∈ F L ∧ p.2 ∈ F L then reconMat D z.1 (e (some ⟨p.1, h.1⟩)) (e (some ⟨p.2, h.2⟩)) else 0)
          else 0 := by
        funext z; dsimp only [toSub]; split_ifs <;> simp [zeroPadSubState, zeroSub]
      rw [heq]
      refine Measurable.ite hGclosed.measurableSet ?_ measurable_const
      by_cases hp : p.1 ∈ F L ∧ p.2 ∈ F L
      · simp only [dif_pos hp]; exact (hrecon_cont _ _).measurable
      · simp only [dif_neg hp]; exact measurable_const
    have hint_f : ∀ f : C(SubStateSpace α, ℝ), Integrable (fun z => f (toSub z)) μL := fun f => by
      refine Integrable.of_bound (f.continuous.measurable.comp htoSub_meas).aestronglyMeasurable ‖f‖ ?_
      exact Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm f (toSub z)
    let ΛL : StrongDual ℝ C(SubStateSpace α, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun f => ∫ z, f (toSub z) ∂μL
          map_add' := fun f g => integral_add (hint_f f) (hint_f g)
          map_smul' := fun c f => by simpa using integral_const_mul c (fun z => f (toSub z)) }
        1
        (fun f => by
          rw [one_mul]
          calc
            |∫ z, f (toSub z) ∂μL| ≤ ∫ z, |f (toSub z)| ∂μL := abs_integral_le_integral_abs
            _ ≤ ∫ _z, ‖f‖ ∂μL := integral_mono (hint_f f).abs (integrable_const _) fun z => by
              simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (toSub z)
            _ = ‖f‖ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    refine ⟨ΛL, LinearMap.mkContinuous_norm_le _ zero_le_one _,
      fun f hf => integral_nonneg fun z => hf (toSub z),
      by simp [ΛL, integral_const, probReal_univ], fun b w w' => ?_⟩
    have h1 := hrepL b (fun r => e (some (w r))) (fun r => e (some (w' r)))
    have hρeq : ρ' b (fun r => e (some (w r))) (fun r => e (some (w' r))) =
        ρ L b (fun r => some (w r)) (fun r => some (w' r)) := by
      simp [ρ', Function.comp_def]
    rw [← hρeq, h1]
    have hae_eq : ∀ᵐ z ∂μL,
        (∏ r : Fin b, reconMat D z.1 (e (some (w r))) (e (some (w' r)))) =
        (∏ r : Fin b, (toSub z).1 ((w r).1, (w' r).1)) := by
      filter_upwards [haeL] with z hz
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [toSub, dif_pos hz, zeroPadSubState, (w r).2, (w' r).2]
    rw [integral_congr_ae hae_eq]
    have hintC : Integrable (fun z => ∏ r : Fin b, (toSub z).1 ((w r).1, (w' r).1)) μL := by
      have hct : Continuous (fun A : SubStateSpace α => ∏ r : Fin b, A.1 ((w r).1, (w' r).1)) :=
        continuous_finsetProd _ fun r _ => (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal
      refine Integrable.of_bound (hct.measurable.comp htoSub_meas).aestronglyMeasurable 1 ?_
      refine Eventually.of_forall fun z => ?_
      rw [norm_prod]
      have hprod_le : ∀ s : Finset (Fin b), ∏ r ∈ s, ‖(toSub z).1 ((w r).1, (w' r).1)‖ ≤ 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (subState_norm_le_one (toSub z).2 _ _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) ih
      exact hprod_le Finset.univ
    apply Complex.ext
    · simpa [ΛL] using (Complex.reCLM.integral_comp_comm hintC).symm
    · simpa [ΛL] using (Complex.imCLM.integral_comp_comm hintC).symm
  choose Λ hΛ_norm hΛ_pos hΛ_one hΛ_rep using hex_L
  -- Weak-* limit on the SINGLE compact second-countable space `SubStateSpace α`!
  obtain ⟨φ, μ, hφ, hprobμ, hweak⟩ := exists_weakStar_measure_limit Λ hΛ_norm hΛ_pos hΛ_one
  refine ⟨μ, hprobμ, fun L b w w' => ?_⟩
  let fRe : C(SubStateSpace α, ℝ) :=
    ⟨fun A => (∏ r : Fin b, A.1 ((w r).1, (w' r).1)).re,
      Complex.continuous_re.comp (continuous_finsetProd _ fun r _ =>
        (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal)⟩
  let fIm : C(SubStateSpace α, ℝ) :=
    ⟨fun A => (∏ r : Fin b, A.1 ((w r).1, (w' r).1)).im,
      Complex.continuous_im.comp (continuous_finsetProd _ fun r _ =>
        (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal)⟩
  have hconst_re : ∀ᶠ k in atTop, Λ (φ k) fRe = (ρ L b (fun r => some (w r)) (fun r => some (w' r))).re := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop L)] with k hk
    have hrep := hΛ_rep (φ k) b (fun r => ⟨(w r).1, hFmono hk (w r).2⟩) (fun r => ⟨(w' r).1, hFmono hk (w' r).2⟩)
    rw [hcons hk b w w'] at hrep
    have hre := congrArg Complex.re hrep
    simpa [fRe] using hre.symm
  have hconst_im : ∀ᶠ k in atTop, Λ (φ k) fIm = (ρ L b (fun r => some (w r)) (fun r => some (w' r))).im := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop L)] with k hk
    have hrep := hΛ_rep (φ k) b (fun r => ⟨(w r).1, hFmono hk (w r).2⟩) (fun r => ⟨(w' r).1, hFmono hk (w' r).2⟩)
    rw [hcons hk b w w'] at hrep
    have him := congrArg Complex.im hrep
    simpa [fIm] using him.symm
  have hre_eq : (ρ L b (fun r => some (w r)) (fun r => some (w' r))).re = ∫ A : SubStateSpace α, fRe A ∂μ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_re.mono fun _ h => h.symm)) (hweak fRe)
  have him_eq : (ρ L b (fun r => some (w r)) (fun r => some (w' r))).im = ∫ A : SubStateSpace α, fIm A ∂μ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_im.mono fun _ h => h.symm)) (hweak fIm)
  have hintC : Integrable (fun A : SubStateSpace α => ∏ r : Fin b, A.1 ((w r).1, (w' r).1)) μ :=
    (continuous_finsetProd _ fun r _ =>
      (continuous_apply ((w r).1, (w' r).1)).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [hre_eq]
    exact Complex.reCLM.integral_comp_comm hintC
  · rw [him_eq]
    exact Complex.imCLM.integral_comp_comm hintC

end NestedDeFinetti

end QuantumDeFinetti
end SecantCubic
