import UniformCubeStep

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem pseudoVector_local_extension (u : CoordSpace ι→ℝ) (F : ℝ→ℝ)
    (R : ℝ) (hR : 0<R) (hF : Continuous F)
    (hu : ∀ x∈closedBall (0:CoordSpace ι) R,ContDiffAt ℝ 2 u x ∧ 0≤F (u x)) :
    ∃ G : CoordSpace ι→CoordSpace ι,Continuous G ∧
      ∀ x∈closedBall (0:CoordSpace ι) (R/4),G x=pseudoVector u F x := by
  let G := fun x=>ballTrim (R/2) (0:CoordSpace ι) x • pseudoVector u F x
  have hc : ∀ x∈ball (0:CoordSpace ι) R,ContinuousAt (pseudoVector u F) x := by
    intro x hx
    apply pseudoVector_continuousAt u F x (hu x (ball_subset_closedBall hx)).1 hF.continuousAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hu y (ball_subset_closedBall hy)).2
  refine ⟨G,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x∈ball (0:CoordSpace ι) R
    · exact (ballTrim_C2 (R/2) (0:CoordSpace ι)).continuous.continuousAt.smul (hc x hx)
    · have hdist : R/2<dist x 0 := by
        have hh : R≤dist x 0 := le_of_not_gt hx
        linarith
      have he : G=ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hdist)] with y hy
        change ballTrim (R/2) (0:CoordSpace ι) y • pseudoVector u F y=0
        rw [ballTrim_zero (R/2) (by positivity) 0 y (by simpa [dist_eq_norm] using hy.le),zero_smul]
      exact continuousAt_const.congr_of_eventuallyEq he
  · intro x hx
    unfold G
    have h : ‖x-(0:CoordSpace ι)‖≤R/2/2 := by
      rw [sub_zero]
      have hh : ‖x‖≤R/4 := by simpa [mem_closedBall,dist_zero_right] using hx
      linarith
    rw [ballTrim_one (R/2) (by positivity) 0 x h,one_smul]

theorem subcube_geometry (x₀ : CoordSpace ι) (s : ℝ) (hs : 0<s)
    (J : Box ι) (hJ : J≤centeredCube x₀ s hs) (hCube : Dyadic.IsCube J) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ (∀ i,J.upper i-J.lower i=2*t) ∧
      ‖cubeCenter J-x₀‖≤(Fintype.card ι:ℝ)*s := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let t := (J.upper i₀-J.lower i₀)/2
  have ht : 0<t := by dsimp [t]; linarith [J.lower_lt_upper i₀]
  have hb := Box.le_iff_bounds.mp hJ
  have hL : ∀ i,x₀ i-s≤J.lower i := hb.1
  have hU : ∀ i,J.upper i≤x₀ i+s := hb.2
  have hts : t≤s := by dsimp [t]; linarith [hL i₀,hU i₀]
  have hw : ∀ i,J.upper i-J.lower i=2*t := by
    intro i
    rw [hCube i i₀]
    dsimp [t]; ring
  have hcoord : ∀ i,|(cubeCenter J-x₀) i|≤s := by
    intro i
    change |(J.lower i+J.upper i)/2-x₀ i|≤s
    rw [abs_le]
    constructor <;> linarith [hL i,hU i,J.lower_lt_upper i]
  have hsq : ‖cubeCenter J-x₀‖^2≤(Fintype.card ι:ℝ)*s^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : ι,s^2 := Finset.sum_le_sum (fun i _=>by
        have h := (sq_le_sq₀ (abs_nonneg _) hs.le).mpr (hcoord i)
        rwa [sq_abs] at h)
      _ = _ := by simp
  have hN1 : 1≤(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨t,ht,hts,hw,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  have h := mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ)≤(Fintype.card ι:ℝ)^2 by nlinarith) (sq_nonneg s)
  nlinarith

theorem physicalCubeMean_error (I : Box ι) (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (p : CoordSpace ι) (a : ℝ) (ha : 0≤a)
    (hE : (∫ x in coordBoxSet I,‖G x-p‖^2)≤a^2*Dyadic.mass I) :
    dist (physicalCubeMean I G) p≤a := by
  let B := fun x=>G x-p
  let ν := volume.restrict (coordBoxSet I)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite I).ne
  have hm : ν.real univ=Dyadic.mass I := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]
  have hp : 0<ν.real univ := by rw [hm]; exact Dyadic.mass_pos I
  have hBc : Continuous B := hG.sub continuous_const
  have hBi : Integrable B ν := coordBoxSet_vector_integrableOn I B hBc
  have hBs : Integrable (fun x=>‖B x‖^2) ν := coordBoxSet_integrableOn I _ (hBc.norm.pow 2)
  have hh := measureMean_norm_sq_le ν B hp hBi hBs
  change ‖physicalCubeMean I B‖^2≤(ν.real univ)⁻¹*(∫ x in coordBoxSet I,‖B x‖^2) at hh
  rw [physicalCubeMean_sub_const I G hG,hm] at hh
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) ha).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr (Dyadic.mass_pos I).le)).trans_eq
    (by field_simp [(Dyadic.mass_pos I).ne']))

/-- The subcube variance input from normalized physical-ball oscillation
    on a uniform interior range. Every cube is literal and arbitrary,
    including all dyadic stopping descendants. -/
theorem subcube_pseudo_variance (u : CoordSpace ι→ℝ) (F : ℝ→ℝ)
    (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (R s τ ε : ℝ) (hR : 0<R) (hs : 0<s) (hτ : 0≤τ) (hε : 0≤ε)
    (hsR : (Fintype.card ι:ℝ)*s≤R/16)
    (x₀ : CoordSpace ι) (hx₀ : ‖x₀‖≤R/16)
    (hu : ∀ x∈closedBall (0:CoordSpace ι) R,ContDiffAt ℝ 2 u x ∧
      0≤F (u x) ∧ F (u x)≤ε)
    (hGe : ∀ x∈closedBall (0:CoordSpace ι) (R/4),G x=pseudoVector u F x)
    (hosc : ∀ y∈closedBall (0:CoordSpace ι) (R/2),∀ r>0,r≤R/16→
      ∃ p : CoordSpace ι→L[ℝ]ℝ,(∫ x in closedBall (0:CoordSpace ι) 1,
        gradientSquare (normalizedDilation u y r-(p:CoordSpace ι→ℝ)) x)≤τ)
    (J : Box ι) (hJ : J≤centeredCube x₀ s hs) (hJc : Dyadic.IsCube J) :
    (∫ x in J,‖G (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>G (WithLp.toLp 2 y))‖^2)≤
      (2*((Fintype.card ι:ℝ)/2)^(Fintype.card ι)*τ+4*ε)*Dyadic.mass J := by
  let N := Fintype.card ι
  obtain ⟨t,ht,hts,hw,hcenter⟩ := subcube_geometry x₀ s hs J hJ hJc
  have hN : 0<(N:ℝ) := by exact_mod_cast Fintype.card_pos
  have htR : (N:ℝ)*t≤R/16 := (mul_le_mul_of_nonneg_left hts hN.le).trans hsR
  have hJcenter : ‖cubeCenter J‖≤R/8 := by
    have hh := norm_add_le (cubeCenter J-x₀) x₀
    rw [sub_add_cancel] at hh
    linarith
  have hJc' : cubeCenter J∈closedBall (0:CoordSpace ι) (R/2) := by
    rw [mem_closedBall,dist_zero_right]; linarith
  have hball : closedBall (cubeCenter J) ((N:ℝ)*t)⊆closedBall (0:CoordSpace ι) (R/4) := by
    intro y hy
    have hh : ‖y-cubeCenter J‖≤(N:ℝ)*t := by simpa [mem_closedBall,dist_eq_norm] using hy
    have h := norm_add_le (y-cubeCenter J) (cubeCenter J)
    rw [sub_add_cancel] at h
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hballR : closedBall (cubeCenter J) ((N:ℝ)*t)⊆closedBall (0:CoordSpace ι) R :=
    hball.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨p,hp⟩ := hosc (cubeCenter J) hJc' ((N:ℝ)*t) (by positivity) htR
  rw [physical_gradient_error u p (cubeCenter J) ((N:ℝ)*t) (by positivity)
    (fun x hx=>(hu x (hballR hx)).1.differentiableAt (by norm_num)),finrank_euclideanSpace] at hp
  have hPE : (∫ x in closedBall (cubeCenter J) ((N:ℝ)*t),gradientSquare (u-(p:CoordSpace ι→ℝ)) x)
      ≤((N:ℝ)*t)^N*τ := by
    have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg (by positivity : 0≤(N:ℝ)*t) N)
    rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by positivity)),one_mul] at hh
    exact hh
  let B := fun y : ι→ℝ=>G (WithLp.toLp 2 y)
  have hBc : ContinuousOn B (Box.Icc J) := (hG.comp (PiLp.continuous_toLp 2 (fun _ : ι=>ℝ))).continuousOn
  have hY : ∀ y∈J,WithLp.toLp 2 y∈closedBall (0:CoordSpace ι) (R/4) := fun y hy=>
    hball (coordBoxSet_subset_ball J t ht hw (by exact hy))
  exact pseudo_cube_variance J t τ ε ht hτ hε hw u F p B hBc
    (fun y hy=>hGe _ (hY y hy)) (fun x hx=>(hu x (hballR hx)).1)
    (fun y hy=>(hu _ ((closedBall_subset_closedBall (by linarith : R/4≤R)) (hY y hy))).2) hPE

end Brezis

