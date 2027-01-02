import WeakPressure

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fderiv_zero_of_nonneg (g : V→ℝ) (x : V)
    (hg : ∀ y,0≤g y) (hx : g x=0) : fderiv ℝ g x=0 := by
  apply IsLocalMin.fderiv_eq_zero
  show ∀ᶠ y in 𝓝 x,g x≤g y
  filter_upwards with y
  rw [hx]
  exact hg y

/-- Weak maximum principle in a single strict-cap configuration.
    The proof tests directly with a C¹ nonnegative monotone truncation
    supported in the small ball. No smoothing of the solution is used. -/
theorem weak_strict_cap_impossible (v : OrthonormalBasis ι ℝ V)
    (w q : V→ℝ) (hw : ContDiff ℝ 1 w) (hq : Continuous q)
    (x₀ : V) (R d : ℝ) (hR : 0<R) (hd : 0<d)
    (hw0 : w x₀=0)
    (hcollar : ∀ x,R/2≤‖x-x₀‖→‖x-x₀‖≤R→w x≤-d)
    (hqpos : ∀ x∈closedBall x₀ R,0<q x)
    (hweak : ∀ ζ : V→ℝ,ContDiff ℝ 1 ζ→HasCompactSupport ζ→
      tsupport ζ⊆closedBall x₀ R→
      (∫ x,∑ j,fderiv ℝ w x (v j)*fderiv ℝ ζ x (v j) ∂μ)=
        -(∫ x,q x*ζ x ∂μ)) : False := by
  let k := fun x : V=>RadialKernel.spatialBaseBump (R⁻¹ • (x-x₀))
  let p := fun x : V=>targetSwitch (-d/2) 0 (w x)
  let ζ := fun x=>k x*p x
  have hk : ContDiff ℝ 1 k :=
    RadialKernel.spatialBaseBump_contDiff.of_le (by norm_num) |>.comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hp : ContDiff ℝ 1 p := (targetSwitch_contDiff _ _).comp hw
  have hζ : ContDiff ℝ 1 ζ := hk.mul hp
  have hkn : ∀ x,0≤k x := fun x=>RadialKernel.baseBump_nonneg _
  have hpn : ∀ x,0≤p x := fun x=>(targetSwitch_range _ _ _).1
  have hζn : ∀ x,0≤ζ x := fun x=>mul_nonneg (hkn x) (hpn x)
  have hkzero : ∀ x,R≤‖x-x₀‖→k x=0 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_zero _ ((le_div_iff₀ hR).mpr (by simpa using hx))
  have hkone : ∀ x,‖x-x₀‖≤R/2→k x=1 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_one _ ((div_le_iff₀ hR).mpr (by linarith))
  have hkle : ∀ x,k x≤1 := fun x=>by
    unfold k RadialKernel.spatialBaseBump RadialKernel.baseBump
    linarith [(targetSwitch_range (1/2) 1 ‖R⁻¹ • (x-x₀)‖).1]
  have hsup : Function.support ζ⊆closedBall x₀ R := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hx (by simp [ζ,hkzero x (le_of_not_ge hn)])
  have hts : tsupport ζ⊆closedBall x₀ R := closure_minimal hsup isClosed_closedBall
  have hζs : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsup
  have hweak' := hweak ζ hζ hζs hts
  have hpoint : ∀ x,0≤∑ j,fderiv ℝ w x (v j)*fderiv ℝ ζ x (v j) := by
    intro x
    by_cases hxin : ‖x-x₀‖<R/2
    · have hko : k x=1 := hkone x hxin.le
      have hkd : fderiv ℝ k x=0 := by
        have hn := fderiv_zero_of_nonneg (fun y=>1-k y) x (fun y=>sub_nonneg.mpr (hkle y)) (by simp [hko])
        have he := ((hasFDerivAt_const (1:ℝ) x).sub
          ((hk.differentiable (by norm_num) x).hasFDerivAt)).fderiv
        change fderiv ℝ (fun y=>1-k y) x=0-fderiv ℝ k x at he
        rw [he,zero_sub,neg_eq_zero] at hn
        exact hn
      have hpd : fderiv ℝ p x=deriv (targetSwitch (-d/2) 0) (w x) • fderiv ℝ w x := by
        exact (((targetSwitch_contDiff (-d/2) 0).differentiable (by norm_num) (w x)).hasDerivAt.comp_hasFDerivAt x
          ((hw.differentiable (by norm_num) x).hasFDerivAt)).fderiv
      have hD : fderiv ℝ ζ x=deriv (targetSwitch (-d/2) 0) (w x) • fderiv ℝ w x := by
        have hh := (((hk.differentiable (by norm_num) x).hasFDerivAt).mul
          ((hp.differentiable (by norm_num) x).hasFDerivAt)).fderiv
        change fderiv ℝ ζ x=k x • fderiv ℝ p x+p x • fderiv ℝ k x at hh
        rw [hh,hko,hkd,hpd]
        simp
      apply Finset.sum_nonneg
      intro j hj
      rw [hD]
      change 0≤fderiv ℝ w x (v j)*(deriv (targetSwitch (-d/2) 0) (w x)*fderiv ℝ w x (v j))
      rw [show fderiv ℝ w x (v j)*(deriv (targetSwitch (-d/2) 0) (w x)*fderiv ℝ w x (v j))=
        deriv (targetSwitch (-d/2) 0) (w x)*(fderiv ℝ w x (v j))^2 by ring]
      exact mul_nonneg (targetSwitch_deriv_nonneg _ _ _ (by linarith)) (sq_nonneg _)
    · have hz : ζ x=0 := by
        by_cases hxout : R≤‖x-x₀‖
        · simp [ζ,hkzero x hxout]
        · have hh := hcollar x (le_of_not_gt hxin) (le_of_not_ge hxout)
          have hpp : p x=0 := targetSwitch_zero _ _ _ (by linarith) (by linarith)
          simp [ζ,hpp]
      rw [fderiv_zero_of_nonneg ζ x hζn hz]
      simp
  have hpos : 0<(∫ x,q x*ζ x ∂μ) := by
    have hnon : ∀ x,0≤q x*ζ x := by
      intro x
      by_cases hx : x∈closedBall x₀ R
      · exact mul_nonneg (hqpos x hx).le (hζn x)
      · have hh : ζ x=0 := Function.notMem_support.mp (fun h=>hx (hsup h))
        rw [hh,mul_zero]
    have hprod : Continuous (fun x=>q x*ζ x) := hq.mul hζ.continuous
    have hi : Integrable (fun x=>q x*ζ x) μ := hprod.integrable_of_hasCompactSupport hζs.mul_left
    apply (integral_pos_iff_support_of_nonneg hnon hi).mpr
    have hx : 0<q x₀*ζ x₀ := by
      have h1 : k x₀=1 := hkone x₀ (by simp; positivity)
      have h2 : p x₀=1 := by
        unfold p
        rw [hw0]
        exact targetSwitch_one _ _ _ (by linarith) le_rfl
      have hq0 := hqpos x₀ (by simp [mem_closedBall,hR.le])
      simp [ζ,h1,h2,hq0]
    have hmem : x₀∈Function.support (fun x=>q x*ζ x) := hx.ne'
    have ho : IsOpen (Function.support (fun x=>q x*ζ x)) := hprod.isOpen_support
    exact ho.measure_pos μ ⟨x₀,hmem⟩
  have hnon := integral_nonneg (μ:=μ) hpoint
  linarith

end Brezis
