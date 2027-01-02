import SmallPrimitiveTransform

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gradientSquare_continuous (φ : V→ℝ) (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradientSquare φ) := by
  unfold gradientSquare
  exact continuous_finsetSum _ (fun i _=>(continuous_directional_deriv φ _ hφ).pow 2)

/-- Stability of noncritical lower tests under uniform approximation by
    fields that forbid positive-Laplacian lower contacts at gradient
    magnitude at least m. The family of approximants may depend on m. -/
theorem noncritical_lower_test_stability (u φ : V→ℝ)
    (x₀ : V) (R₀ : ℝ) (hR₀ : 0<R₀) (hu : ContinuousOn u (closedBall x₀ R₀))
    (hφ : ContDiff ℝ 2 φ)
    (hmin : IsLocalMin (u-φ) x₀) (hgrad : 0<gradientSquare φ x₀)
    (happrox : ∀ (m δ : ℝ),0<m→0<δ→∃ w : V→ℝ,
      ContinuousOn w (closedBall x₀ R₀) ∧
      (∀ x∈closedBall x₀ R₀,|w x-u x|≤δ) ∧
      (∀ (ψ : V→ℝ) (x : V),x∈ball x₀ R₀→ContDiffAt ℝ 2 ψ x→
        IsLocalMin (w-ψ) x→m^2≤gradientSquare ψ x→(Δ ψ) x≤0)) :
    (Δ φ) x₀≤0 := by
  by_contra hn
  have hp : 0<(Δ φ) x₀ := lt_of_not_ge hn
  let N := (Module.finrank ℝ V:ℝ)
  let a := (Δ φ) x₀/(4*(N+1))
  have hN : 0≤N := by dsimp [N]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  let ψ := fun x=>φ x+annularArg x₀ a x
  have hψ : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.mpr
    (fun x=>hφ.contDiffAt.add (annularArg_smooth x₀ a x))
  have hψ0 : ψ x₀=φ x₀ := by simp [ψ,annularArg]
  have hψΔ : ∀ x,(Δ ψ) x=(Δ φ) x-2*a*N := by
    intro x
    have hh := hφ.contDiffAt (x:=x) |>.laplacian_add (annularArg_smooth x₀ a x)
    change (Δ ψ) x=(Δ φ) x+(Δ (annularArg x₀ a)) x at hh
    rw [hh,annularArg_laplacian]
    dsimp [N]
    ring
  have hψΔ0 : 0<(Δ ψ) x₀ := by
    rw [hψΔ]
    have hh : 2*a*N<(Δ φ) x₀ := by
      unfold a
      calc
        _ = (2*(Δ φ) x₀*N)/(4*(N+1)) := by ring
        _ < _ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hp.le hN])
    linarith
  have hψG : gradientSquare ψ x₀=gradientSquare φ x₀ := by
    have hh := ((hφ.differentiable (by norm_num) x₀).hasFDerivAt.add
      ((annularArg_smooth x₀ a x₀).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [annularArg_fderiv] at hh
    have hz : fderiv ℝ ψ x₀=fderiv ℝ φ x₀ := by
      change fderiv ℝ ψ x₀=_ 
      rw [show fderiv ℝ ψ x₀=fderiv ℝ φ x₀+(-2*a) • innerSL ℝ (x₀-x₀) from hh]
      simp
    unfold gradientSquare
    rw [hz]
  let m := Real.sqrt (gradientSquare φ x₀/2)
  have hm : 0<m := Real.sqrt_pos.mpr (by positivity)
  have hm2 : m^2=gradientSquare φ x₀/2 := Real.sq_sqrt (by positivity)
  have hcontΔ := classical_laplacian_continuous (stdOrthonormalBasis ℝ V) ψ hψ
  have hcontG := gradientSquare_continuous ψ (hψ.of_le (by norm_num))
  have hlocal : ∀ᶠ x in 𝓝 x₀,
      (u-φ) x₀≤(u-φ) x ∧ 0<(Δ ψ) x ∧ m^2<gradientSquare ψ x := by
    have hΔ := hcontΔ.continuousAt.eventually (Ioi_mem_nhds hψΔ0)
    have hG := hcontG.continuousAt.eventually
      (Ioi_mem_nhds (show m^2<gradientSquare ψ x₀ by rw [hm2,hψG]; linarith))
    exact hmin.and (hΔ.and hG)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let R := min (r/2) (R₀/2)
  have hR : 0<R := lt_min (by positivity) (by positivity)
  have hRR : R<R₀ := (min_le_right _ _).trans_lt (by linarith)
  have hlocalR : ∀ x∈closedBall x₀ R,
      (u-φ) x₀≤(u-φ) x ∧ 0<(Δ ψ) x ∧ m^2<gradientSquare ψ x := by
    intro x hx
    apply hball
    have hh : dist x x₀≤R := hx
    exact hh.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let δ := a*R^2/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨w,hwc,hclose,hwprop⟩ := happrox m δ hm hδ
  have hsub : closedBall x₀ R⊆closedBall x₀ R₀ := closedBall_subset_closedBall hRR.le
  obtain ⟨x,hx,hxmin⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀,by simp [mem_closedBall,hR.le]⟩ ((hwc.mono hsub).sub hψ.continuous.continuousOn)
  have hxin : x∈ball x₀ R := by
    by_contra hh
    have hxd : dist x x₀≤R := hx
    have hd : dist x x₀=R := le_antisymm hxd (le_of_not_gt (show ¬dist x x₀<R from hh))
    have hdn : ‖x-x₀‖=R := by simpa [dist_eq_norm] using hd
    have hψx : ψ x=φ x-a*R^2 := by simp only [ψ,annularArg,hdn]; ring
    have h1 := (abs_le.mp (hclose x (hsub hx))).1
    have h2 := (abs_le.mp (hclose x₀ (by simp [mem_closedBall,hR₀.le]))).2
    have hlow := (hlocalR x hx).1
    have hminx := hxmin (show x₀∈closedBall x₀ R by simp [mem_closedBall,hR.le])
    change w x-ψ x≤w x₀-ψ x₀ at hminx
    rw [hψx,hψ0] at hminx
    change u x₀-φ x₀≤u x-φ x at hlow
    dsimp [δ] at h1 h2
    nlinarith [mul_pos ha (sq_pos_of_pos hR)]
  have hx0 : x∈ball x₀ R₀ := (ball_subset_ball hRR.le) hxin
  have hlocalmin : IsLocalMin (w-ψ) x := by
    show ∀ᶠ y in 𝓝 x,(w-ψ) x≤(w-ψ) y
    filter_upwards [closedBall_mem_nhds_of_mem hxin] with y hy
    exact hxmin hy
  have hh := hwprop ψ x hx0 hψ.contDiffAt hlocalmin (hlocalR x hx).2.2.le
  exact (not_lt_of_ge hh) (hlocalR x hx).2.1

end Brezis
