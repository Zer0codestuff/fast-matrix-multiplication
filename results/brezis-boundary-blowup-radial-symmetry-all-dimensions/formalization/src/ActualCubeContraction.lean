import PhysicalCubeMean

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral
attribute [local irreducible] Module.finrank Laplacian.laplacian
set_option maxHeartbeats 1000000

noncomputable def cubeTailCoefficient (c D : ℝ) (N : ℕ) : ℝ :=
  (16/9:ℝ)*D*(((4*(c/2)/3)/(4*(2:ℝ)^N))^2)⁻¹

noncomputable def cubeRepairConstant (N : ℕ) (M K L : ℝ) : ℝ :=
  72*N*(N+1)*L^2*(1+2*M)^2*((N:ℝ)^2*(16+144*N*M))^2*K^2

noncomputable def cubeOscillationConstant (N : ℕ) (C b : ℝ) : ℝ :=
  9*(N:ℝ)^4*C*(b^2)⁻¹*(2:ℝ)^N*(16:ℝ)^(N+2)

/-- A full physical one-step contraction with explicit scalar constants.
    The input field G is merely a continuous extension of the actual
    pseudo-gradient on the ball, and both smooth cutoffs are its actual
    scalar-pressure cutoffs there. -/
theorem actual_cube_contraction (I J : Box ι) (s θ c ε η M K L C D e : ℝ)
    (hs : 0<s) (hθ : 0<θ) (hc : 0<c) (hε : 0≤ε) (hη : 0<η) (hη1 : η≤1)
    (hM : 0<M) (hK : 0<K) (hL : 0≤L) (hC : 0≤C) (hD : 0≤D) (he : 0≤e)
    (hw : ∀ i,I.upper i-I.lower i=2*s)
    (hJw : ∀ i,J.upper i-J.lower i=2*(θ*s))
    (hJc : cubeCenter J=cubeCenter I)
    (hθN : (Fintype.card ι:ℝ)*θ≤1/16)
    (hI : Dyadic.IsCube I)
    (hb : ∀ t,deriv Real.smoothTransition t≤M)
    (u : CoordSpace ι→ℝ) (F f : ℝ→ℝ) (v : OrthonormalBasis ι ℝ (CoordSpace ι))
    (hKbound : ∀ x,cutoffDerivativeSum (ballTrim (s/2) (cubeCenter I)) v x≤K/(s/2))
    (m : ℕ) (hm : Module.finrank ℝ (CoordSpace ι)=m+1)
    (hbase : ∀ j,(∫ x : CoordSpace ι,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=CoordSpace ι) m
      (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι)))) x (v j)|)≤L)
    (hCbase : ∀ j,(∫ x : CoordSpace ι,(fderiv ℝ RadialKernel.spatialBaseBump x (v j))^2)≤C)
    (hsmall : ε/(2*(c/2)^2)≤1/2 ∧
      (Fintype.card ι:ℝ)^2*((Fintype.card ι:ℝ)+2)*(ε/(2*(c/2)^2))*(1+(Fintype.card ι:ℝ)*(8/3)*M)≤η/2)
    (hu : ∀ x∈closedBall (cubeCenter I) (s/2),ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x))
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t,HasDerivAt F (f t) t)
    (hFn : ∀ x∈closedBall (cubeCenter I) (s/2),0≤F (u x) ∧ F (u x)≤ε)
    (Z₀ Z : ι→CoordSpace ι→ℝ)
    (hZ₀ : ∀ i,ContDiff ℝ 1 (Z₀ i)) (hZ₀s : ∀ i,HasCompactSupport (Z₀ i))
    (hZ₀e : ∀ x∈closedBall (cubeCenter I) (s/2),∀ i,Z₀ i=ᶠ[𝓝 x] truncatedPseudoGradient (c/2) u F v i)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) (hZs : ∀ i,HasCompactSupport (Z i))
    (hZe : ∀ x∈closedBall (cubeCenter I) (s/2),∀ i,Z i=ᶠ[𝓝 x] truncatedPseudoGradient c u F v i)
    (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (hGe : ∀ x∈closedBall (cubeCenter I) (s/2),G x=pseudoVector u F x)
    (hmean : 32*c≤‖physicalCubeMean I G‖)
    (hE : (∫ x in coordBoxSet I,‖G x-physicalCubeMean I G‖^2)≤e^2*Dyadic.mass I)
    (heSmall : e≤((4*(c/2)/3)/(4*(2:ℝ)^(Fintype.card ι))))
    (hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖G (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>G (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J)
    (hcontract :
      let N := Fintype.card ι
      let T := cubeTailCoefficient c D N
      let E := (ε/(2*c^2))^2*(1+T)+(η+T)
      let A := cubeRepairConstant N M K L
      let Q := cubeOscillationConstant N C (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι)))
      4*(T+A*E)*(θ^N)⁻¹+2*Q*θ^2≤1/4) :
    (∫ x in coordBoxSet J,‖G x-physicalCubeMean J G‖^2)≤Dyadic.mass J*(e/2)^2 := by
  let N := Fintype.card ι
  let r := s/2
  let x₀ := cubeCenter I
  let S := closedBall x₀ r
  let S₁ := closedBall x₀ (r/2)
  let S₂ := closedBall x₀ (r/4)
  let S₃ := closedBall x₀ (r/8)
  let P := coordBoxSet I
  let P' := coordBoxSet J
  let b₀ := physicalCubeMean I G
  let B := fun x=>G x-b₀
  let V₀ := ∫ x in P,‖B x‖^2
  let T := cubeTailCoefficient c D N
  let E := (ε/(2*c^2))^2*(1+T)+(η+T)
  let A := cubeRepairConstant N M K L
  let b := RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))
  let Q := cubeOscillationConstant N C b
  let H₀ := fun i=>scalarConvolution (μ:=volume) (Z i) (mollifier (V:=CoordSpace ι) N b (r/8))
  let H := synthesizeCoordinates v H₀
  let ZV := synthesizeCoordinates v Z
  have hr : 0<r := by dsimp [r]; positivity
  have hrs : r<s := by dsimp [r]; linarith
  have hN : Module.finrank ℝ (CoordSpace ι)=N := finrank_euclideanSpace
  have hNm : m+1=N := hm.symm.trans hN
  have hT : 0≤T := by dsimp [T,cubeTailCoefficient]; positivity
  have hEpos : 0≤E := by dsimp [E]; positivity
  have hA : 0≤A := by dsimp [A,cubeRepairConstant]; positivity
  have hbpos : 0<b := RadialKernel.spatialBumpMass_pos
  have hQ : 0≤Q := by dsimp [Q,cubeOscillationConstant]; positivity
  have hBc : Continuous B := hG.sub continuous_const
  have hV₀ : 0≤V₀ := integral_nonneg (fun _=>sq_nonneg _)
  have heV : V₀≤e^2*Dyadic.mass I := hE
  have hpar : (∫ x in P,‖B x‖)≤((4*(c/2)/3)/(4*(2:ℝ)^N))*Dyadic.mass I :=
    (physicalCubeMean_average_bound I B hBc e he heV).trans
      (mul_le_mul_of_nonneg_right heSmall (Dyadic.mass_pos I).le)
  have hv : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖B (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>B (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J := by
    intro J hJI hj
    exact (physicalCubeMean_variance_shift J G hG b₀).trans_le (hvar J hJI hj)
  have hBmatch : ∀ x∈S,B x=pseudoVector u F x-b₀ := fun x hx=>by rw [show B x=G x-b₀ from rfl,hGe x hx]
  have hZVmatch : ∀ x∈S,ZV x=truncatedVector c (G x) := by
    intro x hx
    apply synthesizeCoordinates_eq
    intro i
    rw [(hZe x hx i).eq_of_nhds,hGe x hx]
    exact truncatedPseudoGradient_actual_coordinate u F v x c i (hFn x hx).1
  have hDC := relative_divcurl_ball I s r c ε η M K D hr hrs hw hI hc hε hη hη1 hM hK hD hb
    u F f v hKbound hsmall hu hF hF' hFn Z₀ Z hZ₀ hZ₀s hZ₀e hZ hZe b₀ hmean B hBc hBmatch hpar hv
  change (∫ x in S₁,localDivCurlSq v Z x)≤
    36*(1+2*M)^2*(16*((N:ℝ)^2*(16+144*N*M))^2*(K/r)^2)*E*V₀ at hDC
  have hrep := vector_mollifier_repair m r L hr hL hm v Z hZ hZs x₀ hbase
  rw [hNm] at hrep
  change (∫ x in S₃,‖ZV x-H x‖^2)≤(N:ℝ)*8*(r/8)^2*
    ((Fintype.card (Option ι):ℝ)*L^2*(∫ x in S₁,localDivCurlSq v Z x)) at hrep
  have hrep' : (∫ x in S₃,‖ZV x-H x‖^2)≤A*E*V₀ := by
    apply hrep.trans
    have hh := mul_le_mul_of_nonneg_left hDC
      (show 0≤(N:ℝ)*8*(r/8)^2*((Fintype.card (Option ι):ℝ)*L^2) by positivity)
    refine (by simpa only [mul_assoc] using hh : _≤_).trans_eq ?_
    simp only [Fintype.card_option,Nat.cast_succ]
    unfold A cubeRepairConstant
    field_simp [hr.ne']
    ring
  have hS₃ : S₃⊆S := closedBall_subset_closedBall (by linarith)
  have htr := physical_pseudo_trunc_error I s (r/8) c D (by linarith) hw hI hc hD G b₀ hmean hG B rfl hpar hv
  have htr' : (∫ x in S₃,‖G x-ZV x‖^2)≤T*V₀ := by
    refine (setIntegral_congr_fun measurableSet_closedBall (fun x hx=>by rw [hZVmatch x (hS₃ hx)])).trans_le htr
  have hH₀ : ∀ i,Continuous (H₀ i) := fun i=>scalarConvolution_continuous _ _ (hZ i).continuous
    (mollifier_continuous _ _ _) (hZs i) (mollifier_compact _ _ _ (by positivity))
  have hH := synthesizeCoordinates_continuous v H₀ hH₀
  have hZVc := synthesizeCoordinates_continuous v Z (fun i=>(hZ i).continuous)
  have hcomb : (∫ x in S₃,‖G x-H x‖^2)≤2*(T+A*E)*V₀ := by
    have hh := vector_error_combined (volume.restrict S₃) G ZV H
      (((hG.sub hZVc).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (((hZVc.sub hH).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (((hG.sub hH).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (T*V₀) (A*E*V₀) htr' hrep'
    exact hh.trans_eq (by ring)
  have hP' : P'⊆S₃ := by
    have h := coordBoxSet_subset_ball J (θ*s) (by positivity) hJw
    rw [hJc] at h
    exact h.trans (closedBall_subset_closedBall (by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right hθN hs.le]))
  have hrepP : (∫ x in P',‖G x-H x‖^2)≤2*(T+A*E)*(θ^N)⁻¹*Dyadic.mass J*e^2 := by
    have hGI : IntegrableOn (fun x=>‖G x-H x‖^2) S₃ volume :=
      (((hG.sub hH).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    apply (setIntegral_mono_set hGI (ae_of_all _ (fun x=>sq_nonneg _)) (Filter.Eventually.of_forall hP')).trans
    apply hcomb.trans
    refine (mul_le_mul_of_nonneg_left heV (by positivity : 0≤2*(T+A*E))).trans_eq ?_
    rw [cube_mass_width I s hw,cube_mass_width J (θ*s) hJw]
    have hnz : θ^N≠0 := pow_ne_zero _ hθ.ne'
    rw [show 2*(θ*s)=θ*(2*s) by ring,mul_pow]
    field_simp [hnz]
    ring
  have hpt : ∀ x∈S₂,∀ i,(Z i x-⟪b₀,v i⟫_ℝ)^2≤9*‖B x‖^2 := by
    intro x hx i
    have hx' : x∈S := closedBall_subset_closedBall (by linarith : r/4≤r) hx
    rw [(hZe x hx' i).eq_of_nhds,hBmatch x hx']
    exact actual_truncated_coordinate_error u F v c hc b₀ (by linarith) x (hFn x hx').1 i
  have hosc : ∀ x∈S₃,‖H x-H x₀‖^2≤
      (9*(N:ℝ)^2*C*(b^2*(r/8)^(N+2))⁻¹*V₀)*‖x-x₀‖^2 := by
    intro x hx
    have hh := vector_mollifier_oscillation I s r C hr hrs hw v hC hCbase Z
      (fun i=>(hZ i).continuous) hZs (fun i=>⟪b₀,v i⟫_ℝ) B hBc hpt x hx
    rw [hN] at hh
    exact hh
  have hoscP : ∀ x∈P',‖H x-H x₀‖≤(Real.sqrt Q*θ)*e := by
    intro x hx
    have hdist : ‖x-x₀‖≤(N:ℝ)*(θ*s) := by
      have hh := coordBoxSet_subset_ball J (θ*s) (by positivity) hJw hx
      rw [hJc] at hh
      simpa [mem_closedBall,dist_eq_norm,N] using hh
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist
    have hh := hosc x (hP' hx)
    have hV : V₀≤e^2*(2*s)^N := by simpa [cube_mass_width I s hw,N] using heV
    have hcoef : 0≤9*(N:ℝ)^2*C*(b^2*(r/8)^(N+2))⁻¹ := by positivity
    have hh' : ‖H x-H x₀‖^2≤(9*(N:ℝ)^2*C*(b^2*(r/8)^(N+2))⁻¹*(e^2*(2*s)^N))*((N:ℝ)*(θ*s))^2 :=
      hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hV hcoef) hsq (sq_nonneg _) (by positivity))
    have heq : (9*(N:ℝ)^2*C*(b^2*(r/8)^(N+2))⁻¹*(e^2*(2*s)^N))*((N:ℝ)*(θ*s))^2=Q*θ^2*e^2 := by
      unfold Q cubeOscillationConstant
      have hr8 : r/8=s/16 := by dsimp [r]; ring
      rw [hr8,div_pow,mul_pow,pow_add,div_eq_mul_inv]
      field_simp [hs.ne',hbpos.ne',pow_ne_zero _ hs.ne',pow_ne_zero _ (by norm_num : (16:ℝ)≠0)]
    rw [heq] at hh'
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hQ]
    exact hh'
  apply physical_variance_repair J G H hG hH (H x₀) e (2*(T+A*E)*(θ^N)⁻¹)
    (Real.sqrt Q*θ) he (by positivity) (by positivity) hrepP hoscP
  rw [mul_pow,Real.sq_sqrt hQ]
  change 4*(T+A*E)*(θ^N)⁻¹+2*Q*θ^2≤1/4 at hcontract
  linarith

end Brezis

