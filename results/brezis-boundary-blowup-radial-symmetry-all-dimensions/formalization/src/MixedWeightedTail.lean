import MixedBallEnergy

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalarMeanWeight_tail (η c s b : ℝ) (hη : 0<η) (hη1 : η≤1) (hc : 0<c)
    (hs : 0≤s) (hb : 0≤b) (hrel : s≤9*b^2) :
    meanWeight η (8*c) s*s≤9*η*b^2+9*(if 4*c/3<b then b^2 else 0) := by
  by_cases hh : 4*c/3<b
  · rw [if_pos hh]
    have h := mul_le_mul_of_nonneg_right (meanWeight_range η (8*c) s hη hη1).2 hs
    linarith [mul_nonneg hη.le (sq_nonneg b)]
  · rw [if_neg hh,mul_zero,add_zero]
    have hbs : b≤4*c/3 := le_of_not_gt hh
    have hS : s≤(8*c)^2/4 := by nlinarith
    rw [meanWeight_low η (8*c) s (by positivity) hS]
    nlinarith [mul_le_mul_of_nonneg_left hrel hη.le]

theorem mixedDisplacement_actual_tail (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (Z : ι→V→ℝ) (m₀ : V) (x : V) (η c : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hc : 0<c) (hm : 4*c≤‖m₀‖) (hF : 0≤F (u x))
    (hZ : ∀ i,Z i x=truncatedPseudoGradient c u F v i x) :
    let m := fun i=>⟪m₀,v i⟫_ℝ
    let B := pseudoVector u F x-m₀
    localMixedDisplacement η c Z m x≤
      9*η*‖B‖^2+9*(if 4*c/3<‖B‖ then ‖B‖^2 else 0) := by
  dsimp only
  let m := fun i=>⟪m₀,v i⟫_ℝ
  let B := pseudoVector u F x-m₀
  let z := truncatedVector c (pseudoVector u F x)
  let d := meanDisplacementSq Z m x
  have hd : d=‖z-m₀‖^2 := by
    unfold d meanDisplacementSq
    simp_rw [hZ,truncatedPseudoGradient_actual_coordinate u F v x c _ hF]
    change (∑ i,(⟪z,v i⟫_ℝ-⟪m₀,v i⟫_ℝ)^2)=_
    simp_rw [←inner_sub_left]
    exact OrthonormalBasis.sum_sq_inner_left v (z-m₀)
  have hrel' := truncatedVector_relative c hc m₀ (pseudoVector u F x) hm
  have hrel : d≤9*‖B‖^2 := by
    rw [hd]
    have h := (sq_le_sq₀ (norm_nonneg (z-m₀)) (show 0≤3*‖B‖ by positivity)).mpr hrel'
    nlinarith
  exact scalarMeanWeight_tail η c d ‖B‖ hη hη1 hc (by rw [hd]; positivity) (norm_nonneg _) hrel

/-- On a genuine measurable region the target weighted displacement is
    bounded by the floor times the full fluctuation and the true relative
    quadratic tail. This is the exact weight estimate required by the
    vanishing-primitive Caccioppoli argument. -/
theorem weighted_tail_integral {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (B : X→V) (DW : X→ℝ) (S : Set X) (η c : ℝ)
    (hη : 0<η) (hc : 0<c) (hBm : Measurable B) (hS : MeasurableSet S)
    (hBI : IntegrableOn (fun x=>‖B x‖^2) S ν) (hDWI : IntegrableOn DW S ν)
    (hpoint : ∀ x∈S,DW x≤9*η*‖B x‖^2+9*(if 4*c/3<‖B x‖ then ‖B x‖^2 else 0)) :
    (∫ x in S,DW x ∂ν)≤
      9*η*(∫ x in S,‖B x‖^2 ∂ν)+9*(∫ x in S∩{x|4*c/3<‖B x‖},‖B x‖^2 ∂ν) := by
  let T := {x|4*c/3<‖B x‖}
  have hT : MeasurableSet T := measurableSet_lt measurable_const hBm.norm
  let g := T.indicator (fun x=>‖B x‖^2)
  have hg : IntegrableOn g S ν := hBI.indicator hT
  have hgint : (∫ x in S,g x ∂ν)=∫ x in S∩T,‖B x‖^2 ∂ν := by
    unfold g
    rw [integral_indicator hT,Measure.restrict_restrict hT,Set.inter_comm]
  have hI := setIntegral_mono_on hDWI ((hBI.const_mul (9*η)).add (hg.const_mul 9)) hS
    (fun x hx=>by
      have hh := hpoint x hx
      change DW x≤9*η*‖B x‖^2+9*g x
      by_cases ht : 4*c/3<‖B x‖
      · have ht' : x∈T := ht
        rw [show g x=‖B x‖^2 from indicator_of_mem ht' _]
        rwa [if_pos ht] at hh
      · have ht' : x∉T := ht
        rw [show g x=0 from indicator_of_notMem ht' _]
        rwa [if_neg ht] at hh)
  change (∫ x in S,DW x ∂ν)≤∫ x in S,9*η*‖B x‖^2+9*g x ∂ν at hI
  rw [integral_add (hBI.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,hgint] at hI
  exact hI

end Brezis
