import NestedCutoff

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem meanWeight_one (τ s : ℝ) : meanWeight 1 τ s=1 := by simp [meanWeight]

noncomputable def localDivCurlSq (v : ι→V) (Z : ι→V→ℝ) (x : V) : ℝ :=
  (Algebra.tr (jacobianComponents v Z x))^2+Algebra.curlEnergy (jacobianComponents v Z x)

/-- Two nested genuine pressure cutoffs: the small cutoff's ordinary
    energy controls the far div-curl defect with a vanishing coefficient;
    its weighted energy controls the entire transition of the large cutoff. -/
theorem nested_cutoff_divcurl (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (c ε η M f : ℝ) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1)
    (hM : 0<M) (hb : ∀ t,deriv Real.smoothTransition t≤M)
    (hsmall : ε/(2*(c/2)^2)≤1/2)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFn : 0≤F (u x)) (hFε : F (u x)≤ε)
    (hPDE : (Δ u) x=f)
    (Z₀ Z : ι→V→ℝ) (m : ι→ℝ)
    (hZ₀ : ∀ i,Z₀ i=ᶠ[𝓝 x] truncatedPseudoGradient (c/2) u F v i)
    (hZ : ∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (hm : 32*c≤Real.sqrt (Algebra.sq m)) :
    localDivCurlSq v Z x ≤ 4*(1+2*M)^2 *
      ((ε/(2*c^2))^2*localMixedPositiveEnergy 1 (c/2) v Z₀ m x+
        localMixedPositiveEnergy η (c/2) v Z₀ m x) := by
  let a := pseudoModulus u F v x
  let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
  let A₀ := jacobianComponents v (truncatedPseudoGradient (c/2) u F v) x
  let k := pseudoCutoffK c u F v x
  let κ := ε/(2*c^2)
  let C := 4*(1+2*M)^2
  let E₀ := Algebra.compensatedEnergy A₀
  let d := meanDisplacementSq Z₀ m x
  have hC : 0≤C := by dsimp [C]; positivity
  have hA : jacobianComponents v Z x=A := by
    funext i j
    exact congrArg (fun L : V→L[ℝ]ℝ=>L (v j)) (hZ i).fderiv_eq
  have hA₀ : jacobianComponents v Z₀ x=A₀ := by
    funext i j
    exact congrArg (fun L : V→L[ℝ]ℝ=>L (v j)) (hZ₀ i).fderiv_eq
  have hE₀ : 0≤E₀ :=
    actual_pseudo_compensated_nonneg (c/2) u F v x f (by positivity) hu hF hF' hFn hPDE
  have hW : 0≤meanWeight η (8*(c/2)) d :=
    hη.le.trans (meanWeight_range η _ _ hη hη1).1
  unfold localDivCurlSq localMixedPositiveEnergy
  rw [hA,hA₀,meanWeight_one,max_eq_right hE₀,one_mul]
  change (Algebra.tr A)^2+Algebra.curlEnergy A≤ C*(κ^2*E₀+meanWeight η (8*(c/2)) d*E₀)
  by_cases ha : c<a
  · have hj := actual_pseudo_compensated_jet c u F v x f hc hu hF hF' hFn hPDE ha
    have hk : 0≤k := hj.1
    have hk₁ : k≤1 := hj.2.1
    have hL : (1-k^2)*Algebra.frob A≤Algebra.compensatedEnergy A := hj.2.2.2.2.2.2
    have hD : (Algebra.tr A)^2+Algebra.curlEnergy A≤k^2*Algebra.frob A := by
      unfold Algebra.compensatedEnergy at hL
      linarith
    have hfr₀ := (actual_trunc_high_control u F v x (c/2) f ε (by positivity) hε hsmall
      hu hF hF' hFn hFε hPDE (by linarith : 2*(c/2)≤a)).2.2
    have hfr := nested_cutoff_frob u F v x c M hc hM hb hu hF hFn ha
    have hfrE : Algebra.frob A≤C*E₀ := by
      change Algebra.frob A₀≤4*E₀ at hfr₀
      change Algebra.frob A≤(1+2*M)^2*Algebra.frob A₀ at hfr
      exact hfr.trans (by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hfr₀ (sq_nonneg (1+2*M))])
    by_cases hhi : 2*c≤a
    · have hκ : k≤κ := pseudoCutoffK_high u F v x c ε hc hFn hFε hhi
      have hkκ := (sq_le_sq₀ hk (show 0≤κ by dsimp [κ]; positivity)).mpr hκ
      have h := mul_le_mul hkκ hfrE (Algebra.frob_nonneg A) (by positivity : 0≤κ^2)
      exact hD.trans (h.trans (by nlinarith [mul_nonneg hC (mul_nonneg hW hE₀)]))
    · have hz : Real.sqrt (Algebra.sq (fun i=>Z₀ i x))≤3*(c/2) ∨
          Real.sqrt (Algebra.sq (fun i=>Z₀ i x))≤2*c := by
        right
        have he : (fun i=>Z₀ i x)=fun i=>truncatedPseudoGradient (c/2) u F v i x := by
          funext i
          exact (hZ₀ i).eq_of_nhds
        rw [he]
        exact (actual_trunc_norm_le_modulus u F v x (c/2) hFn).trans (le_of_not_ge hhi)
      have hz' : Real.sqrt (Algebra.sq (fun i=>Z₀ i x))≤2*c := by
        rcases hz with hh | hh
        · linarith
        · exact hh
      have htri := Algebra.sqrt_sq_sub_triangle (fun i=>Z₀ i x) m
      have hd : (8*(c/2))^2≤d := by
        have hh : 30*c≤Real.sqrt (Algebra.sq ((fun i=>Z₀ i x)-m)) := by linarith
        rw [←meanDisplacementSq_eq] at hh
        have hdn : 0≤d := by rw [show d=meanDisplacementSq Z₀ m x from rfl,meanDisplacementSq_eq]; exact Algebra.sq_nonneg _
        change 30*c≤Real.sqrt d at hh
        have hs := Real.sq_sqrt hdn
        nlinarith [Real.sqrt_nonneg d]
      have hW1 := meanWeight_high η (8*(c/2)) d (by positivity) hd
      rw [hW1,one_mul]
      have hk2 : k^2≤1 := by nlinarith
      have h := mul_le_mul_of_nonneg_right hk2 (Algebra.frob_nonneg A)
      rw [one_mul] at h
      exact hD.trans (h.trans (hfrE.trans (by nlinarith [mul_nonneg hC (mul_nonneg (sq_nonneg κ) hE₀)])))
  · have hz : A=fun _ _=>0 := by
      funext i j
      exact truncatedPseudoGradient_fderiv_zero_low c u F v x (v j) i hc hu hF hFn (le_of_not_gt ha)
    rw [hz]
    simp only [Algebra.tr,Algebra.curlEnergy,Finset.sum_const_zero,sub_self,zero_pow (by decide : (2:ℕ)≠0),
      zero_div,add_zero]
    exact mul_nonneg hC (add_nonneg (mul_nonneg (sq_nonneg κ) hE₀) (mul_nonneg hW hE₀))

end Brezis

