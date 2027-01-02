import MollifierOscillation

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral
attribute [local irreducible] Module.finrank
set_option maxHeartbeats 1000000

theorem vector_mollifier_oscillation (I : Box ι) (s r C : ℝ)
    (hr : 0<r) (hrs : r<s) (hw : ∀ i,I.upper i-I.lower i=2*s)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (hC : 0≤C)
    (hCbase : ∀ j,(∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2)≤C)
    (Z : ι→CoordSpace ι→ℝ) (hZ : ∀ j,Continuous (Z j)) (hZs : ∀ j,HasCompactSupport (Z j))
    (b : ι→ℝ) (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (hpt : ∀ x∈closedBall (cubeCenter I) (r/4),∀ i,(Z i x-b i)^2≤9*‖G x‖^2) :
    let N := Module.finrank ℝ (CoordSpace ι)
    let M := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
    let H := synthesizeCoordinates v (fun i=>scalarConvolution (μ:=volume) (Z i) (mollifier N M (r/8)))
    ∀ x∈closedBall (cubeCenter I) (r/8),
      ‖H x-H (cubeCenter I)‖^2≤
        (9*(Fintype.card ι:ℝ)^2*C*(M^2*(r/8)^(N+2))⁻¹*(∫ y in coordBoxSet I,‖G y‖^2))*
          ‖x-cubeCenter I‖^2 := by
  dsimp only
  let N := Module.finrank ℝ (CoordSpace ι)
  let M := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
  let H := fun i=>scalarConvolution (μ:=volume) (Z i) (mollifier (V:=CoordSpace ι) N M (r/8))
  intro x hx
  rw [←show synthesizeCoordinates v (fun i _=>H i (cubeCenter I)) x =
      synthesizeCoordinates v H (cubeCenter I) from rfl,synthesizeCoordinates_sq_sub]
  have h : ∀ i,(H i x-H i (cubeCenter I))^2≤
      (9*(Fintype.card ι:ℝ)*C*(M^2*(r/8)^(N+2))⁻¹*(∫ y in coordBoxSet I,‖G y‖^2))*
        ‖x-cubeCenter I‖^2 := fun i=>
    scalar_mollifier_oscillation I s r C hr hrs hw v hC hCbase (Z i) (hZ i) (hZs i) (b i) G hG
      (fun x hx=>hpt x hx i) x hx
  calc
    _ ≤ ∑ _ : ι,(9*(Fintype.card ι:ℝ)*C*(M^2*(r/8)^(N+2))⁻¹*(∫ y in coordBoxSet I,‖G y‖^2))*
      ‖x-cubeCenter I‖^2 := Finset.sum_le_sum (fun i _=>h i)
    _ = _ := by simp [N,M]; ring

theorem actual_truncated_coordinate_error (u : CoordSpace ι→ℝ) (F : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι)) (c : ℝ) (hc : 0<c)
    (m : CoordSpace ι) (hm : 4*c≤‖m‖) (x : CoordSpace ι) (hf : 0≤F (u x))
    (i : ι) :
    (truncatedPseudoGradient c u F v i x-⟪m,v i⟫_ℝ)^2≤9*‖pseudoVector u F x-m‖^2 := by
  rw [truncatedPseudoGradient_actual_coordinate u F v x c i hf,←inner_sub_left]
  let z := truncatedVector c (pseudoVector u F x)-m
  have hh : |⟪z,v i⟫_ℝ|≤‖z‖ := by
    have hh := abs_real_inner_le_norm z (v i)
    rw [v.norm_eq_one i,mul_one] at hh
    exact hh
  have h := truncatedVector_relative c hc m (pseudoVector u F x) hm
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤3*‖pseudoVector u F x-m‖)).mpr
    (hh.trans h)
  rw [sq_abs] at hs
  change ⟪z,v i⟫_ℝ^2≤_
  nlinarith

theorem vector_error_combined {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (G Z H : X→CoordSpace ι)
    (hGZ : Integrable (fun x=>‖G x-Z x‖^2) ν)
    (hZH : Integrable (fun x=>‖Z x-H x‖^2) ν)
    (hGH : Integrable (fun x=>‖G x-H x‖^2) ν)
    (a b : ℝ) (ha : (∫ x,‖G x-Z x‖^2 ∂ν)≤a)
    (hb : (∫ x,‖Z x-H x‖^2 ∂ν)≤b) :
    (∫ x,‖G x-H x‖^2 ∂ν)≤2*(a+b) := by
  have hpt : ∀ x,‖G x-H x‖^2≤2*‖G x-Z x‖^2+2*‖Z x-H x‖^2 := by
    intro x
    have h := norm_add_le (G x-Z x) (Z x-H x)
    rw [show (G x-Z x)+(Z x-H x)=G x-H x by abel] at h
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    nlinarith [sq_nonneg (‖G x-Z x‖-‖Z x-H x‖)]
  have h := integral_mono hGH ((hGZ.const_mul 2).add (hZH.const_mul 2)) hpt
  change (∫ x,‖G x-H x‖^2 ∂ν)≤∫ x,2*‖G x-Z x‖^2+2*‖Z x-H x‖^2 ∂ν at h
  rw [integral_add (hGZ.const_mul _) (hZH.const_mul _),integral_const_mul,integral_const_mul] at h
  linarith

end Brezis

