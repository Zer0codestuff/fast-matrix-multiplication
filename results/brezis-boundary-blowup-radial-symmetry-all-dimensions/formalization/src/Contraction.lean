import BrezisPrelude

open Filter
open scoped Topology
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E]

/-- The nondegenerate centered-mean induction of Section 4, valid at every scale.
    The hypothesis is only the one-step contraction when a mean is nondegenerate;
    it does not assume the means stay nondegenerate. -/
theorem centered_mean_induction (m : ℕ → E) (e : ℕ → ℝ) (p : E) (M C : ℝ)
    (hC : 0 ≤ C) (he : ∀ j, 0 ≤ e j)
    (hinit : dist (m 0) p + 2*C*e 0 ≤ ‖p‖ - M)
    (hstep : ∀ j, M ≤ ‖m j‖ → e (j+1) ≤ e j/2)
    (hdrift : ∀ j, dist (m (j+1)) (m j) ≤ C*e j) :
    ∀ j, M ≤ ‖m j‖ ∧ e j ≤ (1/2:ℝ)^j * e 0 ∧
      dist (m j) (m 0) + 2*C*e j ≤ 2*C*e 0 := by
  have hn : ∀ j, dist (m j) (m 0) + 2*C*e j ≤ 2*C*e 0 → M ≤ ‖m j‖ := by
    intro j hj
    have hdp := dist_triangle (m j) (m 0) p
    have hcp : 0 ≤ 2*C*e j := mul_nonneg (by positivity) (he j)
    have hp : ‖p‖ ≤ dist (m j) p + ‖m j‖ := by
      calc
        ‖p‖ = dist p 0 := (dist_zero_right p).symm
        _ ≤ dist p (m j) + dist (m j) 0 := dist_triangle _ _ _
        _ = _ := by rw [dist_comm p (m j), dist_zero_right]
    linarith
  intro j
  induction j with
  | zero =>
    have hz : dist (m 0) (m 0) + 2*C*e 0 ≤ 2*C*e 0 := by simp
    exact ⟨hn 0 hz, by simp, hz⟩
  | succ j ih =>
    obtain ⟨hj, hpow, hbal⟩ := ih
    have hs := hstep j hj
    have hd := hdrift j
    have ht := dist_triangle (m (j+1)) (m j) (m 0)
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C by positivity)
    have hnew : dist (m (j+1)) (m 0) + 2*C*e (j+1) ≤ 2*C*e 0 := by
      linarith
    refine ⟨hn (j+1) hnew, ?_, hnew⟩
    rw [pow_succ]
    linarith

/-- A convergent sequence of these means stays in the same uniformly small ball,
    which is the summable-drift step used with continuity and shrinking cubes. -/
theorem centered_mean_limit (m : ℕ → E) (e : ℕ → ℝ) (p x : E) (M C : ℝ)
    (hC : 0 ≤ C) (he : ∀ j, 0 ≤ e j)
    (hinit : dist (m 0) p + 2*C*e 0 ≤ ‖p‖ - M)
    (hstep : ∀ j, M ≤ ‖m j‖ → e (j+1) ≤ e j/2)
    (hdrift : ∀ j, dist (m (j+1)) (m j) ≤ C*e j)
    (hlim : Tendsto m atTop (𝓝 x)) :
    dist x (m 0) ≤ 2*C*e 0 := by
  have h := centered_mean_induction m e p M C hC he hinit hstep hdrift
  have hdist : ∀ j, dist (m j) (m 0) ≤ 2*C*e 0 := by
    intro j
    have hj := (h j).2.2
    have hjp : 0 ≤ 2*C*e j := mul_nonneg (by positivity) (he j)
    linarith
  have hcont : ContinuousAt (fun z : E => dist z (m 0)) x :=
    (continuous_id.dist continuous_const).continuousAt
  have hlim' : Tendsto (fun j => dist (m j) (m 0)) atTop (𝓝 (dist x (m 0))) :=
    hcont.tendsto.comp hlim
  exact le_of_tendsto hlim' (Filter.Eventually.of_forall hdist)

end Brezis
