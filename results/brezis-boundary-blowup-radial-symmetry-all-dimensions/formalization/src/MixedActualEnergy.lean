import MixedLocalEnergy

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def localMixedPositiveEnergy (η c : ℝ) (v : ι→V) (Z : ι→V→ℝ) (m : ι→ℝ)
    (x : V) : ℝ :=
  meanWeight η (8*c) (meanDisplacementSq Z m x)*
    max 0 (Algebra.compensatedEnergy (jacobianComponents v Z x))

noncomputable def localMixedDisplacement (η c : ℝ) (Z : ι→V→ℝ) (m : ι→ℝ)
    (x : V) : ℝ := meanWeight η (8*c) (meanDisplacementSq Z m x)*meanDisplacementSq Z m x

noncomputable def cutoffDerivativeSum (ξ : V→ℝ) (v : ι→V) (x : V) : ℝ :=
  ∑ i,|fderiv ℝ ξ x (v i)|

theorem cutoffDerivativeSum_nonneg (ξ : V→ℝ) (v : ι→V) (x : V) :
    0≤cutoffDerivativeSum ξ v x := Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem cutoffDerivativeSum_continuous (ξ : V→ℝ) (v : ι→V) (hξ : ContDiff ℝ 1 ξ) :
    Continuous (cutoffDerivativeSum ξ v) :=
  continuous_finsetSum _ (fun i _=>(continuous_directional_deriv ξ (v i) hξ).abs)

theorem cutoffDerivativeSum_compact (ξ : V→ℝ) (v : ι→V) (hξ : HasCompactSupport ξ) :
    HasCompactSupport (cutoffDerivativeSum ξ v) := by
  apply HasCompactSupport.of_support_subset_isCompact hξ
  intro x hx
  by_contra hn
  have he : ξ=ᶠ[𝓝 x] fun _=>0 := notMem_tsupport_iff_eventuallyEq.mp hn
  apply hx
  unfold cutoffDerivativeSum
  have hz : ∀ i, fderiv ℝ ξ x (v i)=0 := by intro i; rw [he.fderiv_eq]; simp
  simp [hz]

theorem compensatedEnergy_continuous (v : ι→V) (Z : ι→V→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) :
    Continuous (fun x=>Algebra.compensatedEnergy (jacobianComponents v Z x)) := by
  unfold Algebra.compensatedEnergy Algebra.frob Algebra.tr Algebra.curlEnergy jacobianComponents
  fun_prop

theorem localMixedPositiveEnergy_continuous (η c : ℝ) (v : ι→V) (Z : ι→V→ℝ) (m : ι→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) :
    Continuous (localMixedPositiveEnergy η c v Z m) :=
  ((meanWeight_contDiff η (8*c)).continuous.comp (meanDisplacementSq_contDiff Z m hZ).continuous).mul
    (continuous_const.max (compensatedEnergy_continuous v Z hZ))

theorem localMixedDisplacement_continuous (η c : ℝ) (Z : ι→V→ℝ) (m : ι→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) :
    Continuous (localMixedDisplacement η c Z m) :=
  ((meanWeight_contDiff η (8*c)).continuous.comp (meanDisplacementSq_contDiff Z m hZ).continuous).mul
    (meanDisplacementSq_contDiff Z m hZ).continuous

/-- The actual local mixed energy Caccioppoli inequality from the true
    C² semilinear solution. Global C¹ fields are merely compact extensions
    agreeing on the cutoff support; no global PDE premise is imposed. -/
theorem actual_local_mixed_energy (S : Set V) (u : V→ℝ) (F f : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ V) (c ε η M : ℝ) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1) (hM : 0<M)
    (hbound : ∀ t,deriv Real.smoothTransition t≤M)
    (hsmall : ε/(2*c^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*c^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤η/2)
    (hu : ∀ x∈S,ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t,HasDerivAt F (f t) t)
    (hFn : ∀ x∈S,0≤F (u x) ∧ F (u x)≤ε)
    (Z : ι→V→ℝ) (m : ι→ℝ) (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hZs : ∀ i,HasCompactSupport (Z i))
    (hZe : ∀ x∈S,∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (hm : 32*c≤Real.sqrt (Algebra.sq m))
    (ξ : V→ℝ) (hξ : ContDiff ℝ 1 ξ) (hξs : HasCompactSupport ξ) (hξ0 : ∀ x∉S,ξ x=0) :
    let EW := localMixedPositiveEnergy η c v Z m
    let DW := localMixedDisplacement η c Z m
    let G := cutoffDerivativeSum ξ v
    (∫ x,ξ x^2*EW x ∂μ)≤
      16*((Fintype.card ι:ℝ)^2*(16+144*(Fintype.card ι:ℝ)*M))^2*(∫ x,G x^2*DW x ∂μ) := by
  let EW := localMixedPositiveEnergy η c v Z m
  let DW := localMixedDisplacement η c Z m
  let G := cutoffDerivativeSum ξ v
  let C := 16+144*(Fintype.card ι:ℝ)*M
  have hC : 0≤C := by dsimp [C]; positivity
  have hEW : ∀ x,0≤EW x := fun x=>mul_nonneg (hη.le.trans (meanWeight_range η _ _ hη hη1).1) (le_max_left _ _)
  have hDW : ∀ x,0≤DW x := by
    intro x
    unfold DW localMixedDisplacement
    apply mul_nonneg (hη.le.trans (meanWeight_range η _ _ hη hη1).1)
    rw [meanDisplacementSq_eq]
    exact Algebra.sq_nonneg _
  have hloc : ∀ x∈S,
      EW x≤2*mixedTargetEnergy v (meanTargetMap η (8*c) Z m) Z x ∧
      ∀ i j k,|correctedForm (meanTargetMap η (8*c) Z m) Z (targetCorrectionMap c Z m) i j x (v k)|≤
        C*Real.sqrt (EW x)*Real.sqrt (DW x) := by
    intro x hx
    have hh := local_pseudo_mixed_bounds u F v x (f (u x)) c ε η M hc hε hη hη1 hM hbound hsmall
      (hu x hx).1 hF.contDiffAt (hF' _) (hFn x hx).1 (hFn x hx).2 (hu x hx).2 Z m hZ (hZe x hx) hm
    have he : EW x=meanWeight η (8*c) (meanDisplacementSq Z m x)*Algebra.compensatedEnergy (jacobianComponents v Z x) := by
      unfold EW localMixedPositiveEnergy
      rw [max_eq_right hh.1]
    rw [he]
    exact hh.2
  have hζs : ∀ i j,HasCompactSupport (targetCorrectionMap c Z m i j) := by
    intro i j
    unfold targetCorrectionMap
    have h1 : HasCompactSupport ((fun _ : V=>m i)*Z j) := (hZs j).mul_left
    have h2 : HasCompactSupport ((fun _ : V=>m j)*Z i) := (hZs i).mul_left
    exact (h1.sub h2).mul_left
  have hEI : Integrable (fun x=>ξ x^2*EW x) μ :=
    ((hξ.continuous.pow 2).mul (localMixedPositiveEnergy_continuous η c v Z m hZ)).integrable_of_hasCompactSupport
      (by simpa [pow_two] using (hξs.mul_right (f':=ξ)).mul_right)
  have hDI : Integrable (fun x=>G x^2*DW x) μ :=
    (((cutoffDerivativeSum_continuous ξ v hξ).pow 2).mul (localMixedDisplacement_continuous η c Z m hZ)).integrable_of_hasCompactSupport
      (by simpa [G,pow_two] using ((cutoffDerivativeSum_compact ξ v hξs).mul_right (f':=G)).mul_right)
  exact mixed_energy_caccioppoli_local S ξ v (meanTargetMap η (8*c) Z m) Z
    (targetCorrectionMap c Z m) EW DW G C hξ hξs (fun i=>meanTargetMap_contDiff η (8*c) Z m i hZ)
    hZ hZs (fun i j=>targetCorrectionMap_contDiff c Z m i j hZ) hζs hC hEW hDW
    (cutoffDerivativeSum_nonneg ξ v) hξ0 (fun x hx=>(hloc x hx).1)
    (fun x i=>Finset.single_le_sum (fun j (_:j∈Finset.univ)=>abs_nonneg (fderiv ℝ ξ x (v j))) (Finset.mem_univ i))
    (fun x hx=>(hloc x hx).2) hEI hDI

end Brezis
