import VectorRepair

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem scalar_fderiv_parseval (F : CoordSpace ι→ℝ) (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (x : CoordSpace ι) : ‖fderiv ℝ F x‖^2=∑ i,(fderiv ℝ F x (v i))^2 := by
  simp_rw [←inner_gradient_left]
  rw [OrthonormalBasis.sum_sq_inner_left]
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]

theorem physical_mollifier_derivative_const (v : OrthonormalBasis ι ℝ (CoordSpace ι)) :
    ∃ C : ℝ,0<C ∧ ∀ j,
      (∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2)≤C := by
  refine ⟨1+∑ j,∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2,?_ ,?_⟩
  · have h : 0≤∑ j,∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2 :=
      Finset.sum_nonneg (fun _ _=>integral_nonneg (fun x=>sq_nonneg _))
    linarith
  · intro j
    have h := Finset.single_le_sum (f:=fun i=>∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v i))^2)
      (fun _ _=>integral_nonneg (fun x=>sq_nonneg _)) (mem_univ j)
    linarith

theorem scalar_mollifier_oscillation (I : Box ι) (s r C : ℝ)
    (hr : 0<r) (hrs : r<s) (hw : ∀ i,I.upper i-I.lower i=2*s)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (hC : 0≤C)
    (hCbase : ∀ j,(∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2)≤C)
    (Z : CoordSpace ι→ℝ) (hZ : Continuous Z) (hZs : HasCompactSupport Z)
    (b : ℝ) (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (hpt : ∀ x∈closedBall (cubeCenter I) (r/4),(Z x-b)^2≤9*‖G x‖^2) :
    let N := Module.finrank ℝ (CoordSpace ι)
    let M := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
    let H := scalarConvolution (μ:=volume) Z (mollifier N M (r/8))
    ∀ x∈closedBall (cubeCenter I) (r/8),
      (H x-H (cubeCenter I))^2≤
        (9*(Fintype.card ι:ℝ)*C*(M^2*(r/8)^(N+2))⁻¹*(∫ y in coordBoxSet I,‖G y‖^2))*
          ‖x-cubeCenter I‖^2 := by
  dsimp only
  let N := Module.finrank ℝ (CoordSpace ι)
  let M := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
  let R := r/8
  let x₀ := cubeCenter I
  let S := closedBall x₀ R
  let Q := coordBoxSet I
  let K := mollifier (V:=CoordSpace ι) N M R
  let H := scalarConvolution (μ:=volume) Z K
  let V₀ := ∫ y in Q,‖G y‖^2
  let B := 9*(Fintype.card ι:ℝ)*C*(M^2*R^(N+2))⁻¹*V₀
  have hR : 0<R := by dsimp [R]; positivity
  have hM : 0<M := RadialKernel.spatialBumpMass_pos
  have hV₀ : 0≤V₀ := integral_nonneg (fun x=>sq_nonneg _)
  have hBn : 0≤B := by dsimp [B]; positivity
  have hK : ContDiff ℝ 1 K := (mollifier_C2 N M R hR).of_le (by norm_num)
  have hKs : HasCompactSupport K := mollifier_compact N M R hR
  have hH : ContDiff ℝ 1 H := by
    exact hKs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (hZ.integrable_of_hasCompactSupport hZs).locallyIntegrable hK
  have hGI : IntegrableOn (fun y=>‖G y‖^2) Q volume := coordBoxSet_integrableOn I _ (hG.norm.pow 2)
  have hbound : ∀ x∈S,‖fderiv ℝ H x‖≤Real.sqrt B := by
    intro x hx
    have hD : closedBall x R⊆closedBall x₀ (r/4) := by
      intro y hy
      have hh := dist_triangle y x x₀
      change dist y x≤R at hy
      change dist x x₀≤R at hx
      change dist y x₀≤r/4
      dsimp [R] at *
      linarith
    have hQ : closedBall x R⊆Q := hD.trans (cube_inner_ball I s (r/4) (by linarith) hw)
    have hZI : IntegrableOn (fun y=>(Z y-b)^2) (closedBall x R) volume :=
      ((hZ.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hE : (∫ y in closedBall x R,(Z y-b)^2)≤9*V₀ := by
      calc
        _ ≤ ∫ y in closedBall x R,9*‖G y‖^2 := setIntegral_mono_on hZI ((hGI.mono_set hQ).const_mul 9)
          measurableSet_closedBall (fun y hy=>hpt y (hD hy))
        _ = 9*(∫ y in closedBall x R,‖G y‖^2) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hGI (ae_of_all _ (fun y=>sq_nonneg _)) (Filter.Eventually.of_forall hQ)) (by norm_num)
    have hdir : ∀ j,(fderiv ℝ H x (v j))^2≤9*V₀*(M^2*R^(N+2))⁻¹*C := by
      intro j
      have hh := mollifier_directional_bound (μ:=volume) Z hZ hZs R hR x (v j) b
      change (fderiv ℝ H x (v j))^2≤(∫ y in closedBall x R,(Z y-b)^2)*
        (M^2*R^(N+2))⁻¹*(∫ y,(fderiv ℝ RadialKernel.spatialBaseBump y (v j))^2) at hh
      refine hh.trans (mul_le_mul ?_ (hCbase j) (integral_nonneg (fun y=>sq_nonneg _)) (by positivity))
      exact mul_le_mul_of_nonneg_right hE (by positivity)
    have hsq : ‖fderiv ℝ H x‖^2≤B := by
      rw [scalar_fderiv_parseval H v x]
      calc
        _ ≤ ∑ _ : ι,9*V₀*(M^2*R^(N+2))⁻¹*C := Finset.sum_le_sum (fun j _=>hdir j)
        _ = _ := by simp [B]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hBn])
  intro x hx
  have hx₀ : x₀∈S := mem_closedBall_self hR.le
  have h := (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx=>hH.differentiable (by norm_num) x) hbound hx₀ hx
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hBn] at hs
  exact hs

end Brezis

