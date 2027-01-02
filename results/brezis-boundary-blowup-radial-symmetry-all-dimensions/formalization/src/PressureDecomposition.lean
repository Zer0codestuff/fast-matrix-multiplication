import LocalPressureViscosity
import PseudoCompensated

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_pressure_decomposition (v : OrthonormalBasis ι ℝ V)
    (u : V→ℝ) (F : ℝ→ℝ) (x : V) (f : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hF : HasDerivAt F f (u x))
    (hq : 0<speed (gradientCoordinate u v) x) :
    let U := gradientCoordinate u v
    let q := speed U x
    let n := fun i=>unitDirection U i x
    let w := fun i=>fderiv ℝ (solPressure u F v) x (v i)
    let L := jacobianComponents v (unitDirection U) x
    2*(Algebra.frob (actualHessian u v x)-f^2)=
      Algebra.sq w/(2*q^2)+(2*f/q)*Algebra.dot n w+2*q^2*Algebra.frob L := by
  dsimp only
  let U := gradientCoordinate u v
  let q := speed U x
  let n := fun i=>unitDirection U i x
  let b := fun i=>fderiv ℝ (speed U) x (v i)
  let w := fun i=>fderiv ℝ (solPressure u F v) x (v i)
  let L := jacobianComponents v (unitDirection U) x
  let H := actualHessian u v x
  have hU : ∀ i,ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have hn : Algebra.sq n=1 := direction_unit U x hq
  have hL : ∀ j,Algebra.dot n (fun i=>L i j)=0 :=
    fun j=>direction_deriv_tangent U x (v j) hU hq
  have hH : ∀ i j,H i j=n i*b j+q*L i j :=
    fun i j=>speed_direction_decomposition U i x (v j) hU hq
  have he : w=fun i=>2*q*(b i-f*n i) := by
    funext i
    unfold w
    rw [solPressure_fderiv u F v x (v i) f hu hF hq]
    change 2*q*b i-2*f*U i x=2*q*(b i-f*(U i x/q))
    have hqn : q≠0 := hq.ne'
    field_simp [hqn]
  have hh := Algebra.pressure_algebra n b q f L H hq.ne' hn hL hH
  change 2*(Algebra.frob H-f^2)=Algebra.sq w/(2*q^2)+(2*f/q)*Algebra.dot n w+2*q^2*Algebra.frob L
  rw [he]
  convert hh using 1 <;> ring

/-- At nonzero speed, the actual pressure differential inequality
    with the nonnegative tangential-Hessian term discarded. -/
theorem actual_pressure_differential_lower (v : OrthonormalBasis ι ℝ V)
    (u : V→ℝ) (F : ℝ→ℝ) (x : V) (f : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hF : HasDerivAt F f (u x))
    (hq : 0<speed (gradientCoordinate u v) x) :
    let U := gradientCoordinate u v
    let q := speed U x
    let n := fun i=>unitDirection U i x
    let w := fun i=>fderiv ℝ (solPressure u F v) x (v i)
    Algebra.sq w/(2*q^2)+(2*f/q)*Algebra.dot n w≤
      2*(Algebra.frob (actualHessian u v x)-f^2) := by
  dsimp only
  rw [actual_pressure_decomposition v u F x f hu hF hq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Algebra.frob_nonneg _))

end Brezis
