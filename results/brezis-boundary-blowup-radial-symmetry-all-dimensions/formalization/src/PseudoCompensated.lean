import PseudoGradient

open Filter Set Finset
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At the zero cutoff or its endpoint all actual Fréchet derivative
    coordinates vanish. -/
theorem truncatedPseudoGradient_fderiv_zero_low (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ)
    (v : ι → V) (x b : V) (i : ι) (hc : 0<c) (hu : ContDiffAt ℝ 2 u x)
    (hF : ContDiffAt ℝ 1 F (u x)) (hFnonneg : 0≤F (u x))
    (ha : pseudoModulus u F v x≤c) :
    fderiv ℝ (truncatedPseudoGradient c u F v i) x b=0 := by
  by_cases hh : pseudoModulus u F v x<c
  · have he : truncatedPseudoGradient c u F v i =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(pseudoModulus_continuousAt u F v x hu hF).eventually (Iio_mem_nhds hh)] with y hy
      simp [truncatedPseudoGradient,targetTrunc_zero c _ hc hy.le]
    rw [he.fderiv_eq]
    simp
  · have heq : pseudoModulus u F v x=c := le_antisymm ha (le_of_not_gt hh)
    have hap : 0<pseudoModulus u F v x := by rwa [heq]
    rw [truncatedPseudoGradient_fderiv c u F v x b i hu hF hFnonneg hap]
    have htr : deriv (targetTrunc c) (pseudoModulus u F v x)=0 := by
      rw [targetTrunc_deriv,targetSwitch_zero _ _ _ (by linarith) ha,
        targetSwitch_deriv_zero_low _ _ _ (by linarith) ha,mul_zero,add_zero]
    rw [htr,targetTrunc_zero c _ hc ha]
    ring

/-- Literal div/curl coefficient for the cut-off pseudo-gradient at a>c. -/
noncomputable def pseudoCutoffK (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ)
    (v : ι → V) (x : V) : ℝ :=
  1-targetTrunc c (pseudoModulus u F v x)*pseudoModulus u F v x/
    (deriv (targetTrunc c) (pseudoModulus u F v x)*speed (gradientCoordinate u v) x^2)

/-- The compensated-energy jet theorem directly for the actual PDE
    and actual truncated pseudo-gradient derivative. -/
theorem actual_pseudo_compensated_jet (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ V) (x : V) (f : ℝ)
    (hc : 0<c) (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFnonneg : 0≤F (u x))
    (hPDE : (Δ u) x=f) (ha : c<pseudoModulus u F v x) :
    let U := gradientCoordinate u v
    let a := pseudoModulus u F v x
    let g := targetTrunc c a
    let h := deriv (targetTrunc c) a
    let n := fun i => unitDirection U i x
    let b := fun i => fderiv ℝ (pseudoModulus u F v) x (v i)
    let L := jacobianComponents v (unitDirection U) x
    let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
    let k := pseudoCutoffK c u F v x
    0≤k ∧ k≤1 ∧
    Algebra.tr A=k*Algebra.dot n (fun i=>h*b i) ∧
    (∀ i j,A j i-A i j=k*((h*b i)*n j-(h*b j)*n i)) ∧
    Algebra.compensatedEnergy A =
      (1-k^2)*Algebra.sq (fun i=>h*b i)+g^2*Algebra.frob L ∧
    0≤Algebra.compensatedEnergy A ∧
    (1-k^2)*Algebra.frob A≤Algebra.compensatedEnergy A := by
  dsimp only
  let U := gradientCoordinate u v
  let q := speed U x
  let a := pseudoModulus u F v x
  let g := targetTrunc c a
  let h := deriv (targetTrunc c) a
  let n := fun i=>unitDirection U i x
  let b := fun i=>fderiv ℝ (speed U) x (v i)
  let d := fun i=>fderiv ℝ (pseudoModulus u F v) x (v i)
  let L := jacobianComponents v (unitDirection U) x
  let A := jacobianComponents v (truncatedPseudoGradient c u F v) x
  let H := actualHessian u v x
  let k := pseudoCutoffK c u F v x
  have hap : 0<a := hc.trans ha
  have hqa := pseudoModulus_pos_speed u F v x hFnonneg hap
  have hq : 0<q := hqa.1
  have hk := targetTrunc_coefficient c a q hc ha hq hqa.2
  have hh : 0<h := hk.1
  have hU : ∀ i, ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have hn : Algebra.sq n=1 := direction_unit U x hq
  have hL : ∀ j, Algebra.dot n (fun i=>L i j)=0 :=
    fun j=>direction_deriv_tangent U x (v j) hU hq
  have hH : ∀ i j,H i j=n i*b j+q*L i j :=
    fun i j=>speed_direction_decomposition U i x (v j) hU hq
  have hsym : ∀ i j,H j i=H i j := actualHessian_symmetric u v x hu
  have htr : Algebra.tr H=f := (actualHessian_trace u v x hu).trans hPDE
  have hd : ∀ i,d i=q/a*(b i-f*n i) :=
    fun i=>pseudoModulus_fderiv_basis u F v x f hu hF hF' hFnonneg hap i
  have hAA : ∀ i j,A i j=n i*(h*d j)+g*L i j :=
    fun i j=>truncatedPseudoGradient_fderiv c u F v x (v j) i hu hF hFnonneg hap
  have hAt : A=Algebra.targetDerivative n d g h L := by
    funext i j
    exact hAA i j
  have hr := Algebra.radial_cutoff_div_curl n b d q a g h f L H hq.ne' hap.ne' hh.ne'
    hn hH hsym htr hd
  change Algebra.tr (Algebra.targetDerivative n d g h L)=k*Algebra.dot n (fun i=>h*d i) ∧
    ∀ i j,Algebra.targetDerivative n d g h L j i-Algebra.targetDerivative n d g h L i j=
      k*((h*d i)*n j-(h*d j)*n i) at hr
  rw [←hAt] at hr
  have hk1 : k≤1 := hk.2.2
  have hk0 : 0≤k := hk.2.1
  have hk2 : k^2≤1 := by nlinarith
  have he := Algebra.compensated_energy n (fun i=>h*d i) g k L A hn hL hAA hr.1 hr.2
  have hnon := Algebra.compensated_energy_nonneg n (fun i=>h*d i) g k L A hn hL hAA hr.1 hr.2 hk2
  have hlow := Algebra.compensated_energy_lower n (fun i=>h*d i) g k L A hn hL hAA hr.1 hr.2
  exact ⟨hk0,hk1,hr.1,hr.2,he,hnon,hlow⟩

/-- Nonnegative compensated energy holds at every actual point, including
    the cutoff endpoint where the derivative matrix is exactly zero. -/
theorem actual_pseudo_compensated_nonneg (c : ℝ) (u : V → ℝ) (F : ℝ → ℝ)
    (v : OrthonormalBasis ι ℝ V) (x : V) (f : ℝ)
    (hc : 0<c) (hu : ContDiffAt ℝ 2 u x) (hF : ContDiffAt ℝ 1 F (u x))
    (hF' : HasDerivAt F f (u x)) (hFnonneg : 0≤F (u x))
    (hPDE : (Δ u) x=f) :
    0≤Algebra.compensatedEnergy (jacobianComponents v (truncatedPseudoGradient c u F v) x) := by
  by_cases ha : c<pseudoModulus u F v x
  · have hh := actual_pseudo_compensated_jet c u F v x f hc hu hF hF' hFnonneg hPDE ha
    exact hh.2.2.2.2.2.1
  · have he : jacobianComponents v (truncatedPseudoGradient c u F v) x=(fun _ _ => 0) := by
      funext i j
      exact truncatedPseudoGradient_fderiv_zero_low c u F v x (v j) i hc hu hF hFnonneg (le_of_not_gt ha)
    rw [he]
    simp [Algebra.compensatedEnergy,Algebra.frob,Algebra.tr,Algebra.curlEnergy]

end Brezis
