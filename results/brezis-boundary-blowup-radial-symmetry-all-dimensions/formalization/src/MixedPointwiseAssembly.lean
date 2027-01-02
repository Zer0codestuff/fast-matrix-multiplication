import ActualMixedJet

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixed_target_far_identity (η τ : ℝ) (Z : ι→V→ℝ) (m : ι→ℝ) (v : ι→V)
    (x : V) (hτ : 0<τ) (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hfar : τ^2≤meanDisplacementSq Z m x) :
    mixedTargetEnergy v (meanTargetMap η τ Z m) Z x=
      Algebra.compensatedEnergy (jacobianComponents v Z x) := by
  unfold mixedTargetEnergy
  rw [meanTargetMap_jacobian η τ v Z m x hZ,meanWeight_high η τ _ hτ hfar,
    meanWeight_deriv_high η τ _ hτ hfar,mul_zero]
  have he : Algebra.radialAction 1 0 (fun i=>Z i x-m i) (jacobianComponents v Z x)=jacobianComponents v Z x := by
    funext i j
    simp [Algebra.radialAction]
  rw [he,Algebra.isotropic_mixed_energy]

/-- All three target-radius corrected-form regions assembled with one
    fixed dimension-dependent constant. The local low region is assumed
    only in the exact radial-cancelling form already proved analytically. -/
theorem mixed_corrected_point_bound (η c M : ℝ) (hη : 0<η) (hη1 : η≤1) (hc : 0<c)
    (hM : 0<M) (hbound : ∀ t,deriv Real.smoothTransition t≤M)
    (Z : ι→V→ℝ) (m : ι→ℝ) (v : ι→V) (x : V) (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hm : 32*c≤Real.sqrt (Algebra.sq m))
    (hE : 0≤Algebra.compensatedEnergy (jacobianComponents v Z x))
    (hhigh : 4*c^2<targetRadiusSq Z x→
      Algebra.frob (jacobianComponents v Z x)≤4*Algebra.compensatedEnergy (jacobianComponents v Z x))
    (hlow : targetRadiusSq Z x≤4*c^2→∀ i j k,
      |Z i x*fderiv ℝ (Z j) x (v k)-Z j x*fderiv ℝ (Z i) x (v k)|≤
        2*Real.sqrt (meanDisplacementSq Z m x)*Real.sqrt (Algebra.compensatedEnergy (jacobianComponents v Z x))) :
    ∀ i j k,|correctedForm (meanTargetMap η (8*c) Z m) Z (targetCorrectionMap c Z m) i j x (v k)|≤
      (16+144*(Fintype.card ι:ℝ)*M)*
      Real.sqrt (meanWeight η (8*c) (meanDisplacementSq Z m x)*Algebra.compensatedEnergy (jacobianComponents v Z x))*
      Real.sqrt (meanWeight η (8*c) (meanDisplacementSq Z m x)*meanDisplacementSq Z m x) := by
  let z := fun i=>Z i x
  let A := jacobianComponents v Z x
  let E := Algebra.compensatedEnergy A
  let d := meanDisplacementSq Z m x
  let ψ := meanWeight η (8*c) d
  let g := targetRadiusSq Z x
  have hd : d=Algebra.sq (z-m) := meanDisplacementSq_eq Z m x
  have hg : g=Algebra.sq z := targetRadiusSq_eq Z x
  have hψ : 0≤ψ := hη.le.trans (meanWeight_range η (8*c) d hη hη1).1
  have hn : 0≤d := by rw [hd]; exact Algebra.sq_nonneg _
  let C := 16+144*(Fintype.card ι:ℝ)*M
  have hC : 4≤C := by dsimp [C]; nlinarith
  intro i j k
  change _≤C*Real.sqrt (ψ*E)*Real.sqrt (ψ*d)
  by_cases hlo : g≤4*c^2
  · have hzs : Real.sqrt (Algebra.sq z)≤3*c := by
      rw [←hg]
      have h := Real.sqrt_le_sqrt hlo
      rw [show (4*c^2:ℝ)=(2*c)^2 by ring,Real.sqrt_sq (by positivity)] at h
      linarith
    have hfar := (Algebra.low_target_far z m c hc hm hzs).1
    have hd' : (8*c)^2≤d := by rwa [hd]
    have hψ1 : ψ=1 := meanWeight_high η (8*c) d (by positivity) hd'
    rw [correctedForm_low_exact η (8*c) c Z m i j x (v k) (by positivity) hc hZ hlo hd',hψ1,one_mul,one_mul]
    have h := hlow hlo i j k
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_right (show 2≤C by linarith) (mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg d))
      calc 2*Real.sqrt d*Real.sqrt E=2*(Real.sqrt E*Real.sqrt d) := by ring
           _ ≤ C*(Real.sqrt E*Real.sqrt d) := hh
           _ = _ := by ring)
  · have hA := hhigh (lt_of_not_ge hlo)
    by_cases hhi : 9*c^2≤g
    · rw [correctedForm_high_exact η (8*c) c Z m i j x (v k) hc hZ hhi]
      have hh := Algebra.corrected_high_entry_bound z m A ψ E hψ hE hA i j k
      rw [←hd] at hh
      exact hh.trans (by
        have h := mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.sqrt_nonneg (ψ*E)) (Real.sqrt_nonneg (ψ*d)))
        convert h using 1 <;> ring)
    · have hzs : Real.sqrt (Algebra.sq z)≤3*c := by
        rw [←hg]
        have h := Real.sqrt_le_sqrt (le_of_not_ge hhi)
        rw [show (9*c^2:ℝ)=(3*c)^2 by ring,Real.sqrt_sq (by positivity)] at h
        exact h
      have hfar := Algebra.low_target_far z m c hc hm hzs
      have hd' : (8*c)^2≤d := by rw [hd]; exact hfar.1
      have hψ1 : ψ=1 := meanWeight_high η (8*c) d (by positivity) hd'
      let χ := targetCorrectionSwitch c g
      let χ' := deriv (targetCorrectionSwitch c) g
      have hχ := targetCorrection_deriv_bound c g M hc hM hbound
      have hh := Algebra.corrected_transition_entry_bound z m A c M χ χ' E hc hM.le hE hA
        ⟨hχ.1,hχ.2.1⟩ hχ.2.2 hzs hfar.2.1 i j k
      have hf : correctedForm (meanTargetMap η (8*c) Z m) Z (targetCorrectionMap c Z m) i j x (v k)=
          (z i-m i)*A j k-(z j-m j)*A i k+
          χ*(m i*A j k-m j*A i k)+χ'*(2*∑ l,z l*A l k)*(m i*z j-m j*z i) := by
        unfold correctedForm meanTargetMap
        rw [targetCorrectionMap_fderiv c Z m i j x (v k) hZ,meanWeight_high η (8*c) _ (by positivity) hd']
        simp only [one_mul]
        dsimp [z,A,χ,χ',g,jacobianComponents]
        ring
      rw [hf,hψ1,one_mul,one_mul]
      rw [←hd] at hh
      exact hh.trans (by
        have h : 12+144*(Fintype.card ι:ℝ)*M≤C := by dsimp [C]; linarith
        have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg d))
        convert h' using 1 <;> ring)

end Brezis
