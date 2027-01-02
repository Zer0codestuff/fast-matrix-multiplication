import ViscosityHarmonicRegularity

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem laplacian_square_scalar (w : V→ℝ) (x : V)
    (hw : ContDiffAt ℝ 2 w x) :
    (Δ (fun y=>w y^2)) x=2*w x*(Δ w) x+2*gradientSquare w x := by
  have hh := laplacian_product_scalar w w x hw hw
  change (Δ (fun y=>w y*w y)) x=_ at hh
  have he : (fun y=>w y^2)=(fun y=>w y*w y) := by funext y; ring
  rw [he,hh]
  unfold gradientSquare
  simp only [pow_two]
  ring

/-- Elementary energy estimate for a nonnegative subharmonic error on
    a compact test support: test its literal squared Laplacian rather
    than differentiating the nonlinear reaction. -/
theorem subharmonic_square_energy (w η : V→ℝ)
    (hw : ContDiff ℝ 2 w) (hη : ContDiff ℝ 2 η)
    (hws : HasCompactSupport w) (hηs : HasCompactSupport η)
    (hn : ∀ x,0≤η x) (hprod : ∀ x,0≤η x*w x*(Δ w) x) :
    (∫ x,η x*gradientSquare w x)≤(∫ x,w x^2*(Δ η) x)/2 := by
  have hsq : ContDiff ℝ 2 (fun y=>w y^2) := hw.pow 2
  have hsqs : HasCompactSupport (fun y=>w y^2) := by
    apply hws.mono
    intro x hx
    by_contra hn
    have hh : w x=0 := Function.notMem_support.mp hn
    exact hx (by simp [hh])
  have hsΔ : Continuous (Δ (fun y=>w y^2)) := classical_laplacian_continuous (stdOrthonormalBasis ℝ V) _ hsq
  have hgc : Continuous (gradientSquare w) := gradientSquare_continuous w (hw.of_le (by norm_num))
  have hi : Integrable (fun x=>η x*gradientSquare w x) volume :=
    (hη.continuous.mul hgc).integrable_of_hasCompactSupport hηs.mul_right
  have hJ : Integrable (fun x=>(Δ (fun y=>w y^2)) x*η x) volume :=
    (hsΔ.mul hη.continuous).integrable_of_hasCompactSupport hηs.mul_left
  have hle : ∀ x,2*(η x*gradientSquare w x)≤(Δ (fun y=>w y^2)) x*η x := by
    intro x
    rw [laplacian_square_scalar w x hw.contDiffAt]
    nlinarith [hprod x]
  have hh := integral_mono (hi.const_mul 2) hJ hle
  rw [integral_const_mul,←classical_laplacian_integral_symmetry (μ:=volume) (stdOrthonormalBasis ℝ V)
    (fun y=>w y^2) η hsq hη hsqs hηs] at hh
  linarith

end Brezis
