import LocalLipschitzCompactness
import SmallPrimitiveHarmonic
import StrongGradientLimit

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- Every sequence of actual small-primitive semilinear fields on expanding
    balls, normalized at the origin and uniformly locally Lipschitz, has an
    affine subsequential limit and genuine local L² convergence of the
    gradients. The proof uses the classical harmonic-limit theorem and
    exact local gradient energy, not an asserted compactness principle. -/
theorem smallPrimitive_affine_blowup (u : ℕ→V→ℝ) (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (L : ℝ) (hL : 0≤L) (hzero : ∀ j,u j 0=0)
    (hLip : ∀ R>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,∀ y∈closedBall (0:V) R,
      |u j x-u j y|≤L*‖x-y‖)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ R>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,
      ContDiffAt ℝ 2 (u j) x ∧ (Δ (u j)) x=f j (u j x) ∧ 0≤f j (u j x))
    (hsmall : ∀ (B : ℝ),0<B→∀ᶠ j in atTop,∀ t∈Set.Icc (-B) B,0≤F j t ∧ F j t≤ε j)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ→ℕ) (p : V→L[ℝ] ℝ),StrictMono φ ∧
      (∀ R>0,∀ δ>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,|u (φ j) x-p x|≤δ) ∧
      ∀ R>0,∀ δ>0,∀ᶠ j in atTop,
        (∫ x in closedBall (0:V) R,gradientSquare (u (φ j)-(p:V→ℝ)) x)≤δ := by
  obtain ⟨φ,v,hφ,hvLip,hv0,hvclose⟩ := local_lipschitz_subseq u L hL hzero hLip
  have hv : Continuous v := continuous_iff_continuousAt.mpr (fun x=>by
    apply Metric.continuousAt_iff.mpr
    intro δ hδ
    let r := δ/(L+1)
    have hr : 0<r := by dsimp [r]; positivity
    refine ⟨r,hr,?_⟩
    intro y hy
    rw [Real.dist_eq]
    have h := hvLip y x
    have hn : ‖y-x‖<r := by simpa [dist_eq_norm] using hy
    have hh := mul_le_mul_of_nonneg_left hn.le hL
    have hsmall : L*r<δ := by dsimp [r]; rw [←mul_div_assoc]; apply (div_lt_iff₀ (by linarith)).mpr; nlinarith
    linarith)
  have hvharmonic : ∀ x : V,ContDiffAt ℝ 2 v x ∧ (Δ v) x=0 := by
    intro x
    let R := ‖x‖+1
    let B := L*R+1
    have hR : 0<R := by dsimp [R]; positivity
    have hB : 0<B := by dsimp [B]; positivity
    have hc := hφ.tendsto_atTop.eventually (hPDE R hR)
    have hS := hφ.tendsto_atTop.eventually (hsmall B hB)
    have hLi := hφ.tendsto_atTop.eventually (hLip R hR)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and (hS.and hLi))
    let σ := fun j : ℕ=>φ (j+N)
    have hσ : Tendsto σ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
    have hprop : ∀ j, (∀ z∈closedBall (0:V) R,ContDiffAt ℝ 2 (u (σ j)) z ∧
        (Δ (u (σ j))) z=f (σ j) (u (σ j) z) ∧ 0≤f (σ j) (u (σ j) z)) ∧
        (∀ t∈Set.Icc (-B) B,0≤F (σ j) t ∧ F (σ j) t≤ε (σ j)) ∧
        (∀ z∈closedBall (0:V) R,∀ y∈closedBall (0:V) R,|u (σ j) z-u (σ j) y|≤L*‖z-y‖) :=
      fun j=>hN (j+N) (by omega)
    have hrange : ∀ j z,z∈closedBall (0:V) R→u (σ j) z∈Set.Icc (-B) B := by
      intro j z hz
      have hh := (hprop j).2.2 z hz 0 (by simp [mem_closedBall,hR.le])
      rw [hzero,sub_zero,sub_zero] at hh
      have hn : ‖z‖≤R := by simpa [mem_closedBall,dist_zero_right] using hz
      apply abs_le.mp
      exact hh.trans (by dsimp [B]; linarith [mul_le_mul_of_nonneg_left hn hL])
    have happrox : ∀ δ ζ : ℝ,0<δ→0<ζ→∃ j,
      (∀ z∈closedBall (0:V) R,|u (σ j) z-v z|≤δ) ∧ ε (σ j)≤ζ := by
      intro δ ζ hd hz
      have hp := (tendsto_add_atTop_nat N).eventually (hvclose R hR δ hd)
      have he := (hε.comp hσ).eventually (Iio_mem_nhds hz)
      obtain ⟨j,hj,hj'⟩ := (hp.and he).exists
      exact ⟨j,hj,hj'.le⟩
    exact smallPrimitive_harmonic_limit v (fun j=>u (σ j)) (fun j=>F (σ j)) (fun j=>f (σ j))
      (fun j=>ε (σ j)) (-B) B R 0 hR (by linarith) hv.continuousOn
      (fun j z hz=>(hprop j).1 z hz |>.1) (fun j=>hf (σ j)) (fun j=>hF (σ j))
      (fun j z hz=>(hprop j).1 z hz |>.2.1) (fun j z hz=>(hprop j).1 z hz |>.2.2)
      hrange (fun j=>(hprop j).2.1) happrox x (by simp [mem_ball,dist_zero_right,R])
  have hvC2 : ContDiff ℝ 2 v := contDiff_iff_contDiffAt.mpr (fun x=>(hvharmonic x).1)
  have hN : 0<Module.finrank ℝ V := Module.finrank_pos
  let p := fderiv ℝ v (0:V)
  have hpeq : v=(p:V→ℝ) := by
    funext x
    have hh := lipschitz_harmonic_affine v hvC2 (fun x=>(hvharmonic x).2) hN L hL hvLip x
    simpa [hv0,p] using hh
  refine ⟨φ,p,hφ,?_,?_⟩
  · rw [←hpeq]; exact hvclose
  · intro R hR δ hδ
    let T := 8*R
    have hT : 0<T := by dsimp [T]; positivity
    let C : ℝ := ∫ x,|(Δ (ballTrim (T/4) (0:V))) x|
    have hC : 0≤C := integral_nonneg (fun _=>abs_nonneg _)
    let e := min 1 (δ/(4*(C+1)))
    have he : 0<e := lt_min zero_lt_one (by positivity)
    have hCsmall : 2*e^2*C≤δ := by
      have he1 : e≤1 := min_le_left _ _
      have he2 : e≤δ/(4*(C+1)) := min_le_right _ _
      have h := (le_div_iff₀ (by positivity : 0<4*(C+1))).mp he2
      nlinarith [mul_nonneg he.le hC,mul_nonneg (sub_nonneg.mpr he1) (mul_nonneg he.le hC)]
    filter_upwards [hφ.tendsto_atTop.eventually (hPDE T hT),hvclose T hT e he] with j hj hjclose
    have hh := local_subharmonic_gradient_error (u (φ j)) v 0 T e hT he.le
      (fun x hx=>⟨(hj x hx).1,by rw [(hj x hx).2.1]; exact (hj x hx).2.2⟩)
      (fun x hx=>hvharmonic x) hjclose
    change (∫ x in closedBall (0:V) (T/8),gradientSquare (u (φ j)-v) x)≤2*e^2*C at hh
    rw [show T/8=R by dsimp [T]; ring,hpeq] at hh
    exact hh.trans hCsmall

end Brezis
