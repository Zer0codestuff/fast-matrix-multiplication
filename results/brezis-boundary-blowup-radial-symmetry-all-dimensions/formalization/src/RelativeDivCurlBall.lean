import PhysicalCubeTail
import LocalRepairEstimate

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem localDivCurlSq_continuous (v : ι→CoordSpace ι) (Z : ι→CoordSpace ι→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) : Continuous (localDivCurlSq v Z) := by
  unfold localDivCurlSq Algebra.tr Algebra.curlEnergy jacobianComponents
  fun_prop

theorem localDivCurlSq_nonneg (v : ι→CoordSpace ι) (Z : ι→CoordSpace ι→ℝ) (x : CoordSpace ι) :
    0≤localDivCurlSq v Z x := by
  unfold localDivCurlSq Algebra.curlEnergy
  positivity

theorem mixedPositiveEnergy_nonneg (η c : ℝ) (v : ι→CoordSpace ι)
    (Z : ι→CoordSpace ι→ℝ) (m : ι→ℝ) (hη : 0<η) (hη1 : η≤1) (x : CoordSpace ι) :
    0≤localMixedPositiveEnergy η c v Z m x :=
  mul_nonneg (hη.le.trans (meanWeight_range η _ _ hη hη1).1) (le_max_left _ _)

/-- The actual inner-ball divergence and curl tend to zero relative to the
    cube variance, after the two weighted energy estimates and genuine
    relative quadratic tail. All coefficients are explicit. -/
theorem relative_divcurl_ball (I : Box ι) (s r c ε η M K D : ℝ)
    (hr : 0<r) (hrs : r<s) (hw : ∀ i,I.upper i-I.lower i=2*s)
    (hI : Dyadic.IsCube I) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1)
    (hM : 0<M) (hK : 0<K) (hD : 0≤D)
    (hb : ∀ t,deriv Real.smoothTransition t≤M)
    (u : CoordSpace ι→ℝ) (F f : ℝ→ℝ) (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (hKbound : ∀ x,cutoffDerivativeSum (ballTrim r (cubeCenter I)) v x≤K/r)
    (hsmall : ε/(2*(c/2)^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤η/2)
    (hu : ∀ x∈closedBall (cubeCenter I) r,ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t,HasDerivAt F (f t) t)
    (hFn : ∀ x∈closedBall (cubeCenter I) r,0≤F (u x) ∧ F (u x)≤ε)
    (Z₀ Z : ι→CoordSpace ι→ℝ)
    (hZ₀ : ∀ i,ContDiff ℝ 1 (Z₀ i)) (hZ₀s : ∀ i,HasCompactSupport (Z₀ i))
    (hZ₀e : ∀ x∈closedBall (cubeCenter I) r,∀ i,Z₀ i=ᶠ[𝓝 x] truncatedPseudoGradient (c/2) u F v i)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i))
    (hZe : ∀ x∈closedBall (cubeCenter I) r,∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (m₀ : CoordSpace ι) (hm : 32*c≤‖m₀‖)
    (B : CoordSpace ι→CoordSpace ι) (hB : Continuous B)
    (hBe : ∀ x∈closedBall (cubeCenter I) r,B x=pseudoVector u F x-m₀)
    (hpar : (∫ x in coordBoxSet I,‖B x‖)≤
      ((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι)))*Dyadic.mass I)
    (hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖B (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>B (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J) :
    let T := (16/9:ℝ)*D*(((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹
    let A := 16*((Fintype.card ι:ℝ)^2*(16+144*(Fintype.card ι:ℝ)*M))^2*(K/r)^2
    (∫ x in closedBall (cubeCenter I) (r/2),localDivCurlSq v Z x)≤
      36*(1+2*M)^2*A*((ε/(2*c^2))^2*(1+T)+(η+T))*(∫ x in coordBoxSet I,‖B x‖^2) := by
  dsimp only
  let Q := coordBoxSet I
  let S := closedBall (cubeCenter I) r
  let S₀ := closedBall (cubeCenter I) (r/2)
  let m := fun i=>⟪m₀,v i⟫_ℝ
  let T := (16/9:ℝ)*D*(((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι)))^2)⁻¹
  let A := 16*((Fintype.card ι:ℝ)^2*(16+144*(Fintype.card ι:ℝ)*M))^2*(K/r)^2
  let κ := ε/(2*c^2)
  let C := 4*(1+2*M)^2
  let V₀ := ∫ x in Q,‖B x‖^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hme : Real.sqrt (Algebra.sq m)=‖m₀‖ := by
    unfold m Algebra.sq Algebra.dot
    simp_rw [←pow_two]
    rw [OrthonormalBasis.sum_sq_inner_left,Real.sqrt_sq (norm_nonneg _)]
  have hmm : 32*c≤Real.sqrt (Algebra.sq m) := by rwa [hme]
  have hS : S₀⊆S := closedBall_subset_closedBall (by linarith)
  have he (ω : ℝ) (hω : 0<ω) (hω1 : ω≤1) (hωη : η≤ω) :
      (∫ x in S₀,localMixedPositiveEnergy ω (c/2) v Z₀ m x)≤ A*9*(ω+T)*V₀ := by
    let DW := localMixedDisplacement ω (c/2) Z₀ m
    have hDW : Continuous DW := localMixedDisplacement_continuous ω (c/2) Z₀ m hZ₀
    have hpoint : ∀ x∈S,DW x≤9*ω*‖B x‖^2+9*(if 4*(c/2)/3<‖B x‖ then ‖B x‖^2 else 0) := by
      intro x hx
      rw [hBe x hx]
      exact mixedDisplacement_actual_tail u F v Z₀ m₀ x ω (c/2) hω hω1 (by positivity)
        (by linarith) (hFn x hx).1 (fun i=>(hZ₀e x hx i).eq_of_nhds)
    have hDWI := weighted_displacement_from_cube I s r (c/2) ω D hr hrs hw hI
      (by positivity) hω hD B DW hB hDW hpar hvar hpoint
    have hsm : ε/(2*(c/2)^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤ω/2 :=
      ⟨hsmall.1,hsmall.2.trans (by linarith)⟩
    have hh := actual_mixed_ball_energy (μ:=volume) u F f v (cubeCenter I) r (c/2) ε ω M K
      hr (by positivity) hε hω hω1 hM hK hKbound hb hsm hu hF hF' hFn Z₀ m hZ₀ hZ₀s hZ₀e (by linarith)
    change (∫ x in S₀,localMixedPositiveEnergy ω (c/2) v Z₀ m x)≤A*(∫ x in S,DW x) at hh
    change (∫ x in S,DW x)≤9*(ω+T)*V₀ at hDWI
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hDWI hA])
  have h1 := he 1 one_pos le_rfl hη1
  have h2 := he η hη hη1 le_rfl
  let E₁ := localMixedPositiveEnergy 1 (c/2) v Z₀ m
  let Eη := localMixedPositiveEnergy η (c/2) v Z₀ m
  let G := localDivCurlSq v Z
  have hg : IntegrableOn G S₀ volume := (localDivCurlSq_continuous v Z hZ).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)
  have hE₁ : IntegrableOn E₁ S₀ volume :=
    (localMixedPositiveEnergy_continuous 1 (c/2) v Z₀ m hZ₀).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hEη : IntegrableOn Eη S₀ volume :=
    (localMixedPositiveEnergy_continuous η (c/2) v Z₀ m hZ₀).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hpoint : ∀ x∈S₀,G x≤C*(κ^2*E₁ x+Eη x) := by
    intro x hx
    have hx' := hS hx
    exact nested_cutoff_divcurl u F v x c ε η M (f (u x)) hc hε hη hη1 hM hb hsmall.1
      (hu x hx').1 hF.contDiffAt (hF' _) (hFn x hx').1 (hFn x hx').2 (hu x hx').2
      Z₀ Z m (hZ₀e x hx') (hZe x hx') hmm
  have hIneq := setIntegral_mono_on hg (((hE₁.const_mul (κ^2)).add hEη).const_mul C)
    measurableSet_closedBall hpoint
  change (∫ x in S₀,G x)≤∫ x in S₀,C*(κ^2*E₁ x+Eη x) at hIneq
  rw [integral_const_mul,integral_add (hE₁.const_mul _) hEη,integral_const_mul] at hIneq
  change (∫ x in S₀,E₁ x)≤A*9*(1+T)*V₀ at h1
  change (∫ x in S₀,Eη x)≤A*9*(η+T)*V₀ at h2
  calc
    (∫ x in S₀,G x)≤C*(κ^2*(∫ x in S₀,E₁ x)+∫ x in S₀,Eη x) := hIneq
    _ ≤ C*(κ^2*(A*9*(1+T)*V₀)+A*9*(η+T)*V₀) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2) hC
    _ = _ := by dsimp [C,κ]; ring

end Brezis

