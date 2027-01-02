import Algebra

open Finset BigOperators
namespace Brezis.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairFrob (A B : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, A i j*B i j

def nullFlux (A : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => A j i - if i=j then tr A else 0

def mixedMinor (B A : ι → ι → ℝ) (i j : ι) : ℝ :=
  B i i*A j j - B i j*A j i - B j i*A i j + B j j*A i i

/-- The diagonal subtraction in the divergence-free flux is exactly the trace product. -/
theorem nullFlux_pair (B A : ι → ι → ℝ) :
    pairFrob B (nullFlux A) = (∑ i, ∑ j, B i j*A j i) - tr B*tr A := by
  unfold pairFrob nullFlux
  calc
    _ = ∑ i, ∑ j, (B i j*A j i - if i=j then B i j*tr A else 0) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      split_ifs <;> ring
    _ = _ := by
      simp only [sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true, tr, sum_mul]

/-- Mixed one-form minor sign, counting both orientations and dividing by two.
    This is exactly E_Ψ = −sum_{i<j} dα_ij evaluated in the spatial coordinates. -/
theorem mixed_form_sign (B A : ι → ι → ℝ) :
    pairFrob B (nullFlux A) = -(∑ i, ∑ j, mixedMinor B A i j)/2 := by
  rw [nullFlux_pair]
  unfold mixedMinor
  simp only [sum_add_distrib, sum_sub_distrib]
  have hcross : (∑ i, ∑ j, B j i*A i j) = ∑ i, ∑ j, B i j*A j i := sum_comm
  have hdiag : (∑ i, ∑ j, B i i*A j j) = tr B*tr A := by
    simp only [← mul_sum, ← sum_mul, tr]
  have hdiag' : (∑ i, ∑ j, B j j*A i i) = tr B*tr A := by
    rw [sum_comm (f := fun i j => B j j*A i i)]
    exact hdiag
  rw [hcross, hdiag, hdiag']
  ring

/-- The antisymmetric derivative square is the Frobenius defect of transposition. -/
theorem curl_energy_cross (A : ι → ι → ℝ) :
    curlEnergy A = frob A - ∑ i, ∑ j, A i j*A j i := by
  unfold curlEnergy frob
  calc
    _ = (∑ i, ∑ j, ((A j i)^2+(A i j)^2-2*(A i j*A j i)))/2 := by
      congr 1
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [sum_comm (f := fun i j => (A j i)^2)]
      ring

/-- In isotropic target regions the mixed energy equals exactly the
    nonnegative div-curl compensated energy. -/
theorem isotropic_mixed_energy (A : ι → ι → ℝ) :
    pairFrob A (nullFlux A) = compensatedEnergy A := by
  rw [nullFlux_pair, compensatedEnergy, curl_energy_cross]
  ring

/-- The radial target derivative action W=ψ I+β z⊗z, written directly as
    a finite-dimensional bilinear contraction, not a numerical operation. -/
def radialAction (ψ β : ℝ) (z : ι → ℝ) (A : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => ψ*A i j + β*z i*(∑ k,z k*A k j)

/-- The exact squared-column positivity of the radial target derivative. -/
theorem radial_action_pair (ψ β : ℝ) (z : ι → ℝ) (A : ι → ι → ℝ) :
    pairFrob (radialAction ψ β z A) A =
      ψ*frob A + β*(∑ j, (∑ i, z i*A i j)^2) := by
  unfold pairFrob radialAction frob
  calc
    _ = ∑ i, ∑ j, (ψ*(A i j)^2 + β*(z i*A i j)*(∑ k,z k*A k j)) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      congr 1
      congr 1
      calc
        _ = ∑ i, ∑ j, β * (z i*A i j*(∑ k,z k*A k j)) := by
          apply sum_congr rfl
          intro i hi
          apply sum_congr rfl
          intro j hj
          ring
        _ = β * (∑ i, ∑ j, z i*A i j*(∑ k,z k*A k j)) := by simp only [← mul_sum]
        _ = _ := by
          congr 1
          rw [sum_comm (f := fun i j => z i*A i j*(∑ k,z k*A k j))]
          apply sum_congr rfl
          intro j hj
          rw [← sum_mul, pow_two]

theorem radial_action_lower (ψ β : ℝ) (z : ι → ℝ) (A : ι → ι → ℝ) (hβ : 0 ≤ β) :
    ψ*frob A ≤ pairFrob (radialAction ψ β z A) A := by
  rw [radial_action_pair]
  exact le_add_of_nonneg_right (mul_nonneg hβ (sum_nonneg (fun _ _ => _root_.sq_nonneg _)))

end Brezis.Algebra
