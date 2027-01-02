import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology

namespace Brezis

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def unitBall (n : ℕ) : Set (E n) := Metric.ball 0 1

/-- The actual Keller–Osserman condition for a primitive, with eventual positivity. -/
def KellerOsserman (f F : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt F (f t) t) ∧
  ∃ T : ℝ, (∀ t ≥ T, 0 ≤ f t ∧ 0 < F t) ∧
    IntegrableOn (fun t => (Real.sqrt (F t))⁻¹) (Set.Ioi T) volume

/-- The literal original pointwise boundary condition, approached from inside. -/
def BoundaryBlowup {n : ℕ} (u : E n → ℝ) : Prop :=
  ∀ y, ‖y‖ = 1 → Tendsto u (𝓝[unitBall n] y) atTop

/-- The uniform collar formulation follows from compactness, not an extra assumption. -/
def UniformBoundaryBlowup {n : ℕ} (u : E n → ℝ) : Prop :=
  ∀ M : ℝ, ∃ r : ℝ, r < 1 ∧ ∀ x ∈ unitBall n, r < ‖x‖ → M < u x

theorem boundary_uniform {n : ℕ} (u : E n → ℝ) (h : BoundaryBlowup u) :
    UniformBoundaryBlowup u := by
  intro M
  by_contra! hc
  have hbad : ∀ j : ℕ, ∃ x ∈ unitBall n, 1-1/((j:ℝ)+1) < ‖x‖ ∧ u x ≤ M := by
    intro j
    have hp : 0 < (1:ℝ)/((j:ℝ)+1) := by positivity
    exact hc (1-1/((j:ℝ)+1)) (by linarith)
  choose x hx hxrad hxval using hbad
  have hxb : ∀ j, x j ∈ closedBall (0:E n) 1 := fun j => ball_subset_closedBall (hx j)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_closedBall (0:E n) 1).tendsto_subseq hxb
  have hnorm : Tendsto (fun j => ‖x (φ j)‖) atTop (𝓝 ‖y‖) :=
    (continuous_norm.tendsto y).comp hlim
  have hf : Tendsto (fun j : ℕ => 1-1/((j:ℝ)+1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf' : Tendsto (fun j => 1-1/((φ j:ℝ)+1)) atTop (𝓝 1) := hf.comp hφ.tendsto_atTop
  have hle : 1 ≤ ‖y‖ := le_of_tendsto_of_tendsto hf' hnorm
    (Filter.Eventually.of_forall (fun j => (hxrad (φ j)).le))
  have hy' : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hyr : ‖y‖ = 1 := le_antisymm hy' hle
  have hw : Tendsto (x ∘ φ) atTop (𝓝[unitBall n] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall (fun j => hx (φ j)))
  have hlimu := (h y hyr).comp hw
  obtain ⟨j, hj⟩ := (tendsto_atTop.1 hlimu (M+1)).exists
  change M+1 ≤ u (x (φ j)) at hj
  linarith [hxval (φ j)]

theorem boundary_pointwise {n : ℕ} (u : E n → ℝ) (h : UniformBoundaryBlowup u) :
    BoundaryBlowup u := by
  intro y hy
  refine tendsto_atTop.2 (fun M => ?_)
  obtain ⟨r, hr, hg⟩ := h M
  have hnorm : ∀ᶠ x in 𝓝 y, r < ‖x‖ :=
    (continuous_norm.tendsto y).eventually (Ioi_mem_nhds (by rw [hy]; exact hr))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnorm, self_mem_nhdsWithin] with x hxr hx
  exact (hg x hx hxr).le

/-- A classical large solution with the exact hypotheses of the unrestricted theorem. -/
def LargeSolution {n : ℕ} (f : ℝ → ℝ) (u : E n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (unitBall n) ∧
  (∀ x ∈ unitBall n, (Δ[unitBall n] u) x = f (u x)) ∧ BoundaryBlowup u

/-- Radial symmetry and strict outward directional derivative at every noncentral point. -/
def RadialStrict {n : ℕ} (u : E n → ℝ) : Prop :=
  (∀ x ∈ unitBall n, ∀ y ∈ unitBall n, ‖x‖ = ‖y‖ → u x = u y) ∧
  (∀ x ∈ unitBall n, x ≠ 0 → 0 < fderivWithin ℝ u (unitBall n) x x)

/-- Exact full conjecture to be proved. This is a proposition definition, not an assertion of proof. -/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (f F : ℝ → ℝ) (u : E n → ℝ),
    ContDiff ℝ 1 f → KellerOsserman f F → LargeSolution f u → RadialStrict u

end Brezis
