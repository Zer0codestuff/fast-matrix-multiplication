import PseudoAffineEnergy

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral
attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis
set_option maxHeartbeats 1000000

/-- Full deterministic local upgrade from affine scalar closeness plus
    all-scale oscillation to uniform gradient closeness. The nonzero
    affine direction guarantees the means remain away from zero at all
    shrinking cube scales. -/
theorem local_noncritical_gradient_upgrade (p : CoordSpace ι→L[ℝ]ℝ)
    (hp : p≠0) (c R dGoal : ℝ) (hR : 0<R) (hGoal : 0<dGoal) :
    ∃ ε₀ τ d₀ : ℝ,0<ε₀ ∧ 0<τ ∧ 0<d₀ ∧
      ∀ (u : CoordSpace ι→ℝ) (F f : ℝ→ℝ) (ε d : ℝ),
      0≤ε→ε≤ε₀→0≤d→d≤d₀→
      (∀ x∈closedBall (0:CoordSpace ι) R,ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x) ∧
        0≤f (u x) ∧ 0≤F (u x) ∧ F (u x)≤ε)→
      ContDiff ℝ 1 F→(∀ t,HasDerivAt F (f t) t)→
      (∀ x∈closedBall (0:CoordSpace ι) R,|u x-(c+p x)|≤d)→
      (∀ y∈closedBall (0:CoordSpace ι) (R/2),∀ r>0,r≤R/16→
        ∃ q : CoordSpace ι→L[ℝ]ℝ,(∫ x in closedBall (0:CoordSpace ι) 1,
          gradientSquare (normalizedDilation u y r-(q:CoordSpace ι→ℝ)) x)≤τ)→
      ∀ x∈closedBall (0:CoordSpace ι) (R/16),
        ‖gradient u x-(InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p‖≤dGoal := by
  let a := (InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p
  have ha : 0<‖a‖ := by dsimp [a]; rw [LinearIsometryEquiv.norm_map]; exact norm_pos_iff.mpr hp
  let M := ‖a‖/2
  let z := M/32
  have hM : 0<M := by dsimp [M]; positivity
  have hz : 0<z := by dsimp [z]; positivity
  obtain ⟨θ,δ,hθ,hθ1,hδ,hstep⟩ := uniform_actual_cube_step (ι:=ι) z hz
  let N := Fintype.card ι
  have hN : 0<(N:ℝ) := by exact_mod_cast Fintype.card_pos
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast Fintype.card_pos
  let C := (θ^N)⁻¹
  have hC : 0<C := inv_pos.mpr (pow_pos hθ N)
  have hCvol : 1≤C^2*θ^N := by
    have hh : θ^N≤1 := pow_le_one₀ hθ.le hθ1.le
    have hpos : 0<θ^N := pow_pos hθ N
    have he : C^2*θ^N=(θ^N)⁻¹ := by dsimp [C]; field_simp [hpos.ne']
    rw [he]
    exact (one_le_inv₀ hpos).mpr hh
  let e₀ := min (M/(2*(1+2*C))) (dGoal/(2*(1+2*C)))
  have he₀ : 0<e₀ := by dsimp [e₀]; positivity
  have heM : (1+2*C)*e₀≤M/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*(1+2*C))).mp (min_le_left (M/(2*(1+2*C))) (dGoal/(2*(1+2*C))))
    change e₀*(2*(1+2*C))≤M at hh
    nlinarith
  have heGoal : (1+2*C)*e₀≤dGoal/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*(1+2*C))).mp (min_le_right (M/(2*(1+2*C))) (dGoal/(2*(1+2*C))))
    change e₀*(2*(1+2*C))≤dGoal at hh
    nlinarith
  let D := min δ (e₀^2)
  have hD : 0<D := by dsimp [D]; positivity
  have hDδ : D≤δ := min_le_left _ _
  have hDe : D≤e₀^2 := min_le_right _ _
  let C₁ := 2*((N:ℝ)/2)^N
  let τ := D/(4*(1+C₁))
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hτD : C₁*τ≤D/4 := by
    have hh : τ*(4*(1+C₁))=D := by dsimp [τ]; field_simp
    nlinarith
  let s := R/(64*(N:ℝ))
  have hs : 0<s := by dsimp [s]; positivity
  have hsN : (N:ℝ)*s=R/64 := by dsimp [s]; field_simp
  have hsR : (N:ℝ)*s≤R/16 := by linarith
  have h3s : ∀ t : ℝ,t≤s→3*t+R/16≤R := by
    intro t ht
    nlinarith [mul_le_mul_of_nonneg_right hN1 hs.le,hsN]
  let V := (2*s)^N
  have hV : 0<V := by dsimp [V]; positivity
  let W : ℝ := ∫ x : CoordSpace ι,|(Δ (ballTrim (R/4) (0:CoordSpace ι))) x|
  let U := volume.real (closedBall (0:CoordSpace ι) (R/8))
  have hW : 0≤W := integral_nonneg (fun _=>abs_nonneg _)
  have hU : 0≤U := ENNReal.toReal_nonneg
  let ε₀ := min (δ) (min (D/8) (min (e₀^2*V/(8*(U+1))) (dGoal^2/8)))
  let d₀ := min 1 (e₀^2*V/(8*(W+1)))
  have hε₀ : 0<ε₀ := by dsimp [ε₀]; positivity
  have hd₀ : 0<d₀ := by dsimp [d₀]; positivity
  refine ⟨ε₀,τ,d₀,hε₀,hτ,hd₀,?_⟩
  intro u F f ε d hε hεsmall hd hdsmall hu hF hF' hclose hosc x₀ hx₀
  have hεδ : ε≤δ := hεsmall.trans (min_le_left _ _)
  have hεD : ε≤D/8 := hεsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεV : ε≤e₀^2*V/(8*(U+1)) := hεsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεGoal : ε≤dGoal^2/8 := hεsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd1 : d≤1 := hdsmall.trans (min_le_left _ _)
  have hdV : d≤e₀^2*V/(8*(W+1)) := hdsmall.trans (min_le_right _ _)
  have h4d : 4*d^2*W≤e₀^2*V/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<8*(W+1))).mp hdV
    have hd2 : d^2≤d := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hd2 hW]
  have h4ε : 4*ε*U≤e₀^2*V/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<8*(U+1))).mp hεV
    nlinarith
  have hDvar : C₁*τ+4*ε≤D := by linarith
  obtain ⟨G,hG,hGe⟩ := pseudoVector_local_extension u F R hR hF.continuous
    (fun x hx=>⟨(hu x hx).1,(hu x hx).2.2.2.1⟩)
  have hxnorm : ‖x₀‖≤R/16 := by simpa [mem_closedBall,dist_zero_right] using hx₀
  let I := centeredCube x₀ s hs
  have hI : Dyadic.IsCube I := centeredCube_isCube x₀ s hs
  have hvar : ∀ J≤I,Dyadic.IsCube J→
      (∫ x in J,‖G (WithLp.toLp 2 x)-Dyadic.boxMean J (fun y=>G (WithLp.toLp 2 y))‖^2)≤D*Dyadic.mass J := by
    intro J hj hJ
    have h := subcube_pseudo_variance u F G hG R s τ ε hR hs hτ.le hε hsR x₀ hxnorm
      (fun x hx=>⟨(hu x hx).1,(hu x hx).2.2.2⟩) hGe hosc J hj hJ
    exact h.trans (mul_le_mul_of_nonneg_right hDvar (Dyadic.mass_pos J).le)
  have hvarI := hvar I le_rfl hI
  rw [←physicalCubeMean_eq I G,coordBoxSet_integral I (fun x=>‖G x-physicalCubeMean I G‖^2)] at hvarI
  have heI : physicalCubeRMS I G≤e₀ :=
    physicalCubeRMS_le I G e₀ he₀.le (hvarI.trans (by nlinarith [mul_le_mul_of_nonneg_right hDe (Dyadic.mass_pos I).le]))
  have hQ : coordBoxSet I⊆closedBall (0:CoordSpace ι) (R/8) := by
    intro x hx
    have hh := coordBoxSet_subset_ball I s hs (centeredCube_width _ _ _) hx
    have hIcenter : cubeCenter I=x₀ := centeredCube_center _ _ _
    rw [hIcenter,mem_closedBall,dist_eq_norm] at hh
    have h := norm_add_le (x-x₀) x₀
    rw [sub_add_cancel] at h
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hL2 := pseudo_affine_L2 u F p c R d ε hR hd hε
    (fun x hx=>⟨(hu x hx).1,by rw [(hu x hx).2.1]; exact (hu x hx).2.2.1,
      (hu x hx).2.2.2⟩) hclose G hG hGe
  change (∫ x in closedBall (0:CoordSpace ι) (R/8),‖G x-a‖^2)≤4*d^2*W+4*ε*U at hL2
  have hGI : IntegrableOn (fun x=>‖G x-a‖^2) (closedBall (0:CoordSpace ι) (R/8)) volume :=
    ((hG.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmean : dist (physicalCubeMean I G) a≤e₀ := by
    apply physicalCubeMean_error I G hG a e₀ he₀.le
    rw [cube_mass_width I s (centeredCube_width _ _ _)]
    exact (setIntegral_mono_set hGI (ae_of_all _ (fun x=>sq_nonneg _)) (Filter.Eventually.of_forall hQ)).trans
      (hL2.trans (by linarith only [h4d,h4ε]))
  have hInit : dist (physicalCubeMean I G) a+2*C*physicalCubeRMS I G≤‖a‖-M := by
    have h := mul_le_mul_of_nonneg_left heI (by positivity : 0≤2*C)
    rw [show ‖a‖-M=M by dsimp [M]; ring]
    nlinarith only [h,hmean,heM,hM.le]
  have hiter : ∀ t (ht : 0<t),t≤s→
      let It := centeredCube x₀ t ht
      let Jt := centeredCube x₀ (θ*t) (mul_pos hθ ht)
      M≤‖physicalCubeMean It G‖→physicalCubeRMS Jt G≤physicalCubeRMS It G/2 := by
    intro t ht hts
    dsimp only
    intro hmean'
    let It := centeredCube x₀ t ht
    have hIt : It≤I := centeredCube_le x₀ t s ht hs hts
    have hS : closedBall x₀ (3*t)⊆closedBall (0:CoordSpace ι) R := by
      intro x hx
      have hh : ‖x-x₀‖≤3*t := by simpa [mem_closedBall,dist_eq_norm] using hx
      have h := norm_add_le (x-x₀) x₀
      rw [sub_add_cancel] at h
      rw [mem_closedBall,dist_zero_right]
      linarith [h3s t hts]
    have hGsmall : ∀ x∈closedBall x₀ (t/2),G x=pseudoVector u F x := by
      intro x hx
      apply hGe
      have hh : ‖x-x₀‖≤t/2 := by simpa [mem_closedBall,dist_eq_norm] using hx
      have h := norm_add_le (x-x₀) x₀
      rw [sub_add_cancel] at h
      rw [mem_closedBall,dist_zero_right]
      nlinarith [mul_le_mul_of_nonneg_right hN1 hs.le,hsN]
    have hm' : 32*z≤‖physicalCubeMean It G‖ := by dsimp [z]; linarith
    exact hstep u F f ε D hε hεδ hD.le hDδ x₀ t ht
      (fun x hx=>⟨(hu x (hS hx)).1,(hu x (hS hx)).2.1,(hu x (hS hx)).2.2.2⟩)
      hF hF' G hG hGsmall (fun J hj hJ=>hvar J (hj.trans hIt) hJ) hm'
  have hGdrift := physicalCube_contraction_limit x₀ s θ M C hs hθ hθ1 hC.le hCvol
    G hG a hInit hiter
  have hGa : ‖G x₀-a‖≤dGoal/2 := by
    have hh := dist_triangle (G x₀) (physicalCubeMean I G) a
    rw [dist_eq_norm] at hh
    have h := mul_le_mul_of_nonneg_left heI (by positivity : 0≤2*C)
    nlinarith only [hh,hGdrift,h,hmean,heGoal]
  have hxe : x₀∈closedBall (0:CoordSpace ι) (R/4) := closedBall_subset_closedBall (by linarith) hx₀
  have hGR : ‖gradient u x₀-G x₀‖≤dGoal/2 := by
    rw [hGe x₀ hxe,norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hf := (hu x₀ (closedBall_subset_closedBall (by linarith : R/16≤R) hx₀)).2.2.2
    exact (radialPseudoVector_error (gradient u x₀) (F (u x₀)) hf.1).trans (by nlinarith [hf.2,hεGoal])
  change ‖gradient u x₀-a‖≤dGoal
  have hh := norm_add_le (gradient u x₀-G x₀) (G x₀-a)
  rw [show (gradient u x₀-G x₀)+(G x₀-a)=gradient u x₀-a by abel] at hh
  linarith

end Brezis

