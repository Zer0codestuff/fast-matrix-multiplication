import CriticalLimit

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem interior_closedBall_buffer (x₀ x : V) (R : ℝ) (hx : x∈ball x₀ R) :
    ∃ r>0,closedBall x r⊆closedBall x₀ R := by
  let r := (R-dist x x₀)/2
  have hh : dist x x₀<R := hx
  have hr : 0<r := by dsimp [r]; linarith
  refine ⟨r,hr,?_⟩
  intro y hy
  have h : dist y x≤r := hy
  have ht := dist_triangle y x x₀
  change dist y x₀≤R
  dsimp [r] at h
  linarith

/-- All classical lower test inequalities for the genuine uniform limit
    of small-primitive C² solutions, including critical gradients. -/
theorem smallPrimitive_limit_lower (u : V→ℝ)
    (uSeq : ℕ→V→ℝ) (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (s₀ B R : ℝ) (x₀ : V) (hR : 0<R) (hB : s₀≤B)
    (huc : ContinuousOn u (closedBall x₀ R))
    (hu : ∀ j (x:V),x∈closedBall x₀ R→ContDiffAt ℝ 2 (uSeq j) x)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ j (x:V),x∈closedBall x₀ R→(Δ (uSeq j)) x=f j (uSeq j x))
    (hfn : ∀ j (x:V),x∈closedBall x₀ R→0≤f j (uSeq j x))
    (hrange : ∀ j (x:V),x∈closedBall x₀ R→uSeq j x∈Icc s₀ B)
    (hFbound : ∀ j (t:ℝ),t∈Icc s₀ B→0≤F j t ∧ F j t≤ε j)
    (happrox : ∀ δ ζ : ℝ,0<δ→0<ζ→∃ j,
      (∀ x∈closedBall x₀ R,|uSeq j x-u x|≤δ) ∧ ε j≤ζ) :
    ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0 := by
  have hnc : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiff ℝ 2 φ→
      IsLocalMin (u-φ) x→0<gradientSquare φ x→(Δ φ) x≤0 := by
    intro φ x hx hφ hmin hg
    obtain ⟨r,hr,hsub⟩ := interior_closedBall_buffer x₀ x R hx
    exact smallPrimitive_limit_noncritical u φ uSeq F f ε s₀ B r x hr hB
      (huc.mono hsub) hφ (fun j y hy=>hu j y (hsub hy)) hf hF
      (fun j y hy=>hPDE j y (hsub hy)) (fun j y hy=>hfn j y (hsub hy))
      (fun j y hy=>hrange j y (hsub hy)) hFbound
      (fun δ ζ hd hz=>by
        obtain ⟨j,h1,h2⟩ := happrox δ ζ hd hz
        exact ⟨j,fun y hy=>h1 y (hsub hy),h2⟩) hmin hg
  intro φ x hx hφ hm
  obtain ⟨Φ,hΦ,hΦs,he⟩ := local_C2_compact_extension φ x hφ
  have hmin : IsLocalMin (u-Φ) x := by
    show ∀ᶠ y in 𝓝 x,(u-Φ) x≤(u-Φ) y
    filter_upwards [he,hm] with y hy hmy
    change u x-Φ x≤u y-Φ y
    rw [he.self_of_nhds,hy]
    exact hmy
  let r := (R-dist x x₀)/2
  have hr : 0<r := by have hh : dist x x₀<R := hx; dsimp [r]; linarith
  have hsub : closedBall x r⊆closedBall x₀ R := by
    intro y hy
    have hh : dist y x≤r := hy
    have hxx : dist x x₀<R := hx
    change dist y x₀≤R
    dsimp [r] at hh
    linarith [dist_triangle y x x₀]
  have hsub' : ball x r⊆ball x₀ R := by
    intro y hy
    have hh : dist y x<r := hy
    have hxx : dist x x₀<R := hx
    change dist y x₀<R
    dsimp [r] at hh
    linarith [dist_triangle y x x₀]
  have hh := critical_lower_test_removable u Φ x r hr (huc.mono hsub) hΦ hmin
    (fun ψ y hy=>hnc ψ y (hsub' hy))
  rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds] at hh
  exact hh

/-- A uniform limit of actual classical subharmonic fields satisfies the
    corresponding upper touching test inequality, with no derivative
    convergence assumption. -/
theorem subharmonic_limit_upper (u : V→ℝ) (uSeq : ℕ→V→ℝ)
    (x₀ : V) (R : ℝ) (hR : 0<R)
    (huc : ContinuousOn u (closedBall x₀ R))
    (hu : ∀ j (x:V),x∈closedBall x₀ R→ContDiffAt ℝ 2 (uSeq j) x)
    (hΔ : ∀ j (x:V),x∈closedBall x₀ R→0≤(Δ (uSeq j)) x)
    (happrox : ∀ δ>0,∃ j,∀ x∈closedBall x₀ R,|uSeq j x-u x|≤δ) :
    ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x := by
  let w := fun x=>-u x
  have hwc : ContinuousOn w (closedBall x₀ R) := huc.neg
  have hnc : ∀ (ψ : V→ℝ) (x : V),x∈ball x₀ R→ContDiff ℝ 2 ψ→
      IsLocalMin (w-ψ) x→0<gradientSquare ψ x→(Δ ψ) x≤0 := by
    intro ψ x hx hψ hm hg
    obtain ⟨r,hr,hsub⟩ := interior_closedBall_buffer x₀ x R hx
    apply noncritical_lower_test_stability w ψ x r hr (hwc.mono hsub) hψ hm hg
    intro m δ hm' hd
    obtain ⟨j,hj⟩ := happrox δ hd
    let W := fun x=>-uSeq j x
    have hW : ∀ y∈closedBall x r,ContDiffAt ℝ 2 W y :=
      fun y hy=>(hu j y (hsub hy)).neg
    refine ⟨W,(fun y hy=>(hW y hy).continuousAt.continuousWithinAt),?_,?_⟩
    · intro y hy
      change |-uSeq j y-(-u y)|≤δ
      rw [show -uSeq j y-(-u y)=-(uSeq j y-u y) by ring,abs_neg]
      exact hj y (hsub hy)
    · intro Ψ y hy hΨ hmin' hg'
      have hy' := ball_subset_closedBall hy
      have hh := laplacian_nonneg_of_local_min (W-Ψ) y ((hW y hy').sub hΨ) hmin'
      rw [(hW y hy').laplacian_sub hΨ] at hh
      have hWΔ : (Δ W) y=-(Δ (uSeq j)) y := by
        change (Δ (-(uSeq j))) y=_
        have h := InnerProductSpace.laplacian_smul (-1:ℝ) (hu j y (hsub hy'))
        change (Δ ((-1:ℝ) • (uSeq j))) y=_ at h
        simpa using h
      rw [hWΔ] at hh
      linarith [hΔ j y (hsub hy')]
  intro φ x hx hφ hmax
  obtain ⟨Φ,hΦ,hΦs,he⟩ := local_C2_compact_extension φ x hφ
  have hmin : IsLocalMin (w-(-Φ)) x := by
    show ∀ᶠ y in 𝓝 x,(w-(-Φ)) x≤(w-(-Φ)) y
    filter_upwards [he,hmax] with y hy hh
    change -u x-(-Φ x)≤-u y-(-Φ y)
    rw [he.self_of_nhds,hy]
    change u y-φ y≤u x-φ x at hh
    linarith
  let r := (R-dist x x₀)/2
  have hr : 0<r := by have hh : dist x x₀<R := hx; dsimp [r]; linarith
  have hsub : closedBall x r⊆closedBall x₀ R := by
    intro y hy
    have hh : dist y x≤r := hy
    have hxx : dist x x₀<R := hx
    change dist y x₀≤R
    dsimp [r] at hh
    linarith [dist_triangle y x x₀]
  have hsub' : ball x r⊆ball x₀ R := by
    intro y hy
    have hh : dist y x<r := hy
    have hxx : dist x x₀<R := hx
    change dist y x₀<R
    dsimp [r] at hh
    linarith [dist_triangle y x x₀]
  have hh := critical_lower_test_removable w (-Φ) x r hr (hwc.mono hsub) hΦ.neg hmin
    (fun ψ y hy=>hnc ψ y (hsub' hy))
  have he' : (Δ (-Φ)) x=-(Δ Φ) x := by
    have h := InnerProductSpace.laplacian_smul (-1:ℝ) (hΦ.contDiffAt (x:=x))
    simpa using h
  rw [he',(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds] at hh
  linarith

end Brezis
