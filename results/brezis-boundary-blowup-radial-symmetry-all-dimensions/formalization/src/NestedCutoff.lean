import MixedWeightedTail

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem targetTrunc_deriv_identity (c a : ℝ) (hc : 0<c) (ha : 2*c≤a) :
    deriv (targetTrunc c) a=1 := by
  rw [targetTrunc_deriv,targetSwitch_one c (2*c) a (by linarith) ha,
    targetSwitch_deriv_zero_high c (2*c) a (by linarith) ha,mul_zero,add_zero]

theorem targetTrunc_deriv_upper (c a M : ℝ) (hc : 0<c) (ha : c<a)
    (hM : 0<M) (hb : ∀ t,deriv Real.smoothTransition t≤M) :
    0≤deriv (targetTrunc c) a ∧ deriv (targetTrunc c) a≤1+2*M := by
  by_cases hh : 2*c≤a
  · rw [targetTrunc_deriv_identity c a hc hh]
    constructor <;> linarith
  · rw [targetTrunc_deriv]
    have hD := targetSwitch_deriv_nonneg c (2*c) a (by linarith)
    have hU := targetSwitch_deriv_upper c (2*c) a M (by linarith) hb
    have hz : a*deriv (targetSwitch c (2*c)) a≤2*M := by
      calc
        _ ≤ (2*c)*deriv (targetSwitch c (2*c)) a :=
          mul_le_mul_of_nonneg_right (le_of_not_ge hh) hD
        _ ≤ (2*c)*(M/(2*c-c)) := mul_le_mul_of_nonneg_left hU (by positivity)
        _ = _ := by field_simp; ring
    constructor
    · exact add_nonneg (targetSwitch_range _ _ _).1 (mul_nonneg (hc.trans ha).le hD)
    · linarith [(targetSwitch_range c (2*c) a).2]

theorem nested_cutoff_frob (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c M : ℝ) (hc : 0<c) (hM : 0<M)
    (hb : ∀ t,deriv Real.smoothTransition t≤M)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hFn : 0≤F (u x)) (ha : c<pseudoModulus u F v x) :
    Algebra.frob (jacobianComponents v (truncatedPseudoGradient c u F v) x) ≤
      (1+2*M)^2 * Algebra.frob (jacobianComponents v (truncatedPseudoGradient (c/2) u F v) x) := by
  let U := gradientCoordinate u v
  let a := pseudoModulus u F v x
  let b := fun i=>fderiv ℝ (pseudoModulus u F v) x (v i)
  let n := fun i=>unitDirection U i x
  let L := jacobianComponents v (unitDirection U) x
  let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
  let A₀ := jacobianComponents v (truncatedPseudoGradient (c/2) u F v) x
  let h := deriv (targetTrunc c) a
  let g := targetTrunc c a
  have hap : 0<a := hc.trans ha
  have hq := (pseudoModulus_pos_speed u F v x hFn hap).1
  have hn : Algebra.sq n=1 := direction_unit U x hq
  have hU : ∀ i,ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have hL : ∀ j,Algebra.dot n (fun i=>L i j)=0 := fun j=>direction_deriv_tangent U x (v j) hU hq
  have he : A=fun i j=>n i*(h*b j)+g*L i j := by
    funext i j
    exact truncatedPseudoGradient_fderiv c u F v x (v j) i hu hF hFn hap
  have he₀ : A₀=fun i j=>n i*b j+a*L i j := by
    funext i j
    have hh := truncatedPseudoGradient_fderiv (c/2) u F v x (v j) i hu hF hFn hap
    change A₀ i j = n i*(deriv (targetTrunc (c/2)) a*b j)+targetTrunc (c/2) a*L i j at hh
    rw [targetTrunc_deriv_identity (c/2) a (by positivity) (by linarith),
      targetTrunc_identity (c/2) a (by positivity) (by linarith),one_mul] at hh
    exact hh
  have hf : Algebra.frob A= h^2*Algebra.sq b + g^2*Algebra.frob L := by
    rw [he,Algebra.orthogonal_frob _ _ _ _ hn hL]
    have hs : Algebra.sq (fun i=>h*b i)=h^2*Algebra.sq b := by
      unfold Algebra.sq Algebra.dot
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    rw [hs]
  have hf₀ : Algebra.frob A₀=Algebra.sq b+a^2*Algebra.frob L := by
    rw [he₀]
    exact Algebra.orthogonal_frob n b a L hn hL
  have hh := targetTrunc_deriv_upper c a M hc ha hM hb
  have hg : 0≤g ∧ g≤a := by
    unfold g targetTrunc
    exact ⟨mul_nonneg hap.le (targetSwitch_range _ _ _).1,
      (mul_le_mul_of_nonneg_left (targetSwitch_range c (2*c) a).2 hap.le).trans_eq (mul_one _)⟩
  have hsq := (sq_le_sq₀ hh.1 (show 0≤1+2*M by positivity)).mpr hh.2
  have hgs := (sq_le_sq₀ hg.1 hap.le).mpr hg.2
  have hm : 1≤(1+2*M)^2 := by nlinarith
  change Algebra.frob A≤(1+2*M)^2*Algebra.frob A₀
  rw [hf,hf₀]
  have h₁ := mul_le_mul_of_nonneg_right hsq (Algebra.sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right hgs (Algebra.frob_nonneg L)
  have h₃ := mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg a) (Algebra.frob_nonneg L))
  nlinarith

end Brezis

