import MixedCorrectionBounds

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqrt_sq_norm (z : ι→ℝ) : Real.sqrt (sq z)=‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ := by
  have he : sq z=‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold sq dot
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_sq_sub_triangle (z m : ι→ℝ) :
    Real.sqrt (sq m)≤Real.sqrt (sq (z-m))+Real.sqrt (sq z) := by
  simp_rw [sqrt_sq_norm]
  have h := norm_add_le (WithLp.toLp 2 (m-z) : EuclideanSpace ℝ ι) (WithLp.toLp 2 z : EuclideanSpace ℝ ι)
  have he : (WithLp.toLp 2 (m-z) : EuclideanSpace ℝ ι)+WithLp.toLp 2 z=WithLp.toLp 2 m := by
    ext i
    change m i-z i+z i=m i
    ring
  rw [he] at h
  have hs : (WithLp.toLp 2 (m-z) : EuclideanSpace ℝ ι)=-(WithLp.toLp 2 (z-m) : EuclideanSpace ℝ ι) := by
    ext i
    change m i-z i=-(z i-m i)
    ring
  rwa [hs,norm_neg] at h

theorem low_target_far (z m : ι→ℝ) (c : ℝ) (hc : 0<c)
    (hm : 32*c≤Real.sqrt (sq m)) (hz : Real.sqrt (sq z)≤3*c) :
    (8*c)^2≤sq (z-m) ∧ Real.sqrt (sq m)≤2*Real.sqrt (sq (z-m)) ∧
      Real.sqrt (sq z)≤Real.sqrt (sq (z-m)) := by
  let d := Real.sqrt (sq (z-m))
  have hd : 0≤d := Real.sqrt_nonneg _
  have h := sqrt_sq_sub_triangle z m
  have hD : 29*c≤d := by dsimp [d]; linarith
  have hsq : d^2=sq (z-m) := Real.sq_sqrt (sq_nonneg _)
  have h' : (8*c)^2≤d^2 := by nlinarith
  rw [hsq] at h'
  exact ⟨h',by dsimp [d] at *; linarith,by dsimp [d] at *; linarith⟩

theorem near_mean_high (z m : ι→ℝ) (c : ℝ) (hc : 0<c)
    (hm : 32*c≤Real.sqrt (sq m)) (hd : sq (z-m)<(8*c)^2) :
    3*c<Real.sqrt (sq z) := by
  by_contra hn
  exact (not_le_of_gt hd) (low_target_far z m c hc hm (le_of_not_gt hn)).1

end Brezis.Algebra

namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem targetCorrection_deriv_bound (c s M : ℝ) (hc : 0<c) (hM : 0<M)
    (hbound : ∀ t,deriv Real.smoothTransition t≤M) :
    0≤targetCorrectionSwitch c s ∧ targetCorrectionSwitch c s≤1 ∧
      |deriv (targetCorrectionSwitch c) s| *c^2≤M := by
  have hsw := targetSwitch_range (4*c^2) (9*c^2) s
  have hd : deriv (targetCorrectionSwitch c) s=-(deriv (targetSwitch (4*c^2) (9*c^2)) s) := by
    unfold targetCorrectionSwitch
    have hh := (hasDerivAt_const s (1:ℝ)).sub
      (((targetSwitch_contDiff (4*c^2) (9*c^2)).differentiable (by norm_num) s).hasDerivAt)
    simpa using hh.deriv
  have hp := targetSwitch_deriv_nonneg (4*c^2) (9*c^2) s (by nlinarith)
  have hU := targetSwitch_deriv_upper (4*c^2) (9*c^2) s M (by nlinarith) hbound
  refine ⟨by unfold targetCorrectionSwitch; linarith [hsw.2],by unfold targetCorrectionSwitch; linarith [hsw.1],?_⟩
  rw [hd,abs_neg,abs_of_nonneg hp]
  have hh := (le_div_iff₀ (by nlinarith : 0<9*c^2-4*c^2)).mp hU
  nlinarith [mul_nonneg hp (sq_nonneg c)]

theorem targetRadiusSq_eq (Z : ι→V→ℝ) (x : V) :
    targetRadiusSq Z x=Algebra.sq (fun i=>Z i x) := by
  unfold targetRadiusSq meanDisplacementSq Algebra.sq Algebra.dot
  simp [pow_two]

theorem meanDisplacementSq_eq (Z : ι→V→ℝ) (m : ι→ℝ) (x : V) :
    meanDisplacementSq Z m x=Algebra.sq ((fun i=>Z i x)-m) := by
  unfold meanDisplacementSq Algebra.sq Algebra.dot
  simp [pow_two]

theorem pseudoCutoffK_high (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c ε : ℝ) (hc : 0<c) (hFn : 0≤F (u x)) (hFε : F (u x)≤ε)
    (ha : 2*c≤pseudoModulus u F v x) :
    pseudoCutoffK c u F v x≤ε/(2*c^2) := by
  let a := pseudoModulus u F v x
  let q := speed (gradientCoordinate u v) x
  have hap : 0<a := (by linarith : 0<2*c).trans_le ha
  have hqa := pseudoModulus_pos_speed u F v x hFn hap
  have hq : 0<q := hqa.1
  have hsq : a^2=q^2-2*F (u x) := by
    unfold a pseudoModulus
    rw [Real.sq_sqrt (Real.sqrt_pos.mp hap).le,solPressure,pressure,←speed_sq]
    rfl
  have hg := targetTrunc_identity c a hc ha
  have hd : deriv (targetTrunc c) a=1 := by
    rw [targetTrunc_deriv,targetSwitch_one _ _ _ (by linarith) ha,
      targetSwitch_deriv_zero_high _ _ _ (by linarith) ha,mul_zero,add_zero]
  have hk : pseudoCutoffK c u F v x=2*F (u x)/q^2 := by
    change 1-targetTrunc c a*a/(deriv (targetTrunc c) a*q^2)=_
    rw [hg,hd,one_mul,←pow_two,hsq]
    field_simp [hq.ne']
    ring
  rw [hk]
  have hε : 0≤ε := hFn.trans hFε
  have h1 : (2*c)^2≤q^2 := by nlinarith [hqa.2,ha,hq.le]
  have h2 : (2*ε)/q^2≤ε/(2*c^2) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h1 hε]
  exact (div_le_div_of_nonneg_right (by linarith : 2*F (u x)≤2*ε) (sq_nonneg _)).trans h2

end Brezis
