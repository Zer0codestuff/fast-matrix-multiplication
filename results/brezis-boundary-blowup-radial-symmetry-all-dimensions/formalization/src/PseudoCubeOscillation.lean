import PseudoGradientVector

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem speed_actual_norm (u : V→ℝ) (v : OrthonormalBasis ι ℝ V) (x : V) :
    speed (gradientCoordinate u v) x=‖gradient u x‖ := by
  unfold speed speedSq gradientCoordinate
  simp_rw [←inner_gradient_left]
  rw [OrthonormalBasis.sum_sq_inner_left,Real.sqrt_sq (norm_nonneg _)]

theorem pseudoModulus_actual_norm (u : V→ℝ) (F : ℝ→ℝ) (v : OrthonormalBasis ι ℝ V)
    (x : V) (hf : 0≤F (u x)) :
    pseudoModulus u F v x=‖pseudoVector u F x‖ := by
  unfold pseudoModulus solPressure pressure
  rw [←speed_sq,speed_actual_norm]
  exact (radialPseudoVector_norm (gradient u x) (F (u x)) hf).symm

theorem truncatedPseudoGradient_actual_coordinate (u : V→ℝ) (F : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ V) (x : V) (c : ℝ) (i : ι) (hf : 0≤F (u x)) :
    truncatedPseudoGradient c u F v i x=⟪truncatedVector c (pseudoVector u F x),v i⟫_ℝ := by
  unfold truncatedPseudoGradient truncatedVector
  rw [targetTrunc, pseudoModulus_actual_norm u F v x hf,real_inner_smul_left]
  unfold pseudoVector radialPseudoVector
  rw [real_inner_smul_left]
  have hn := radialPseudoVector_norm (gradient u x) (F (u x)) hf
  unfold radialPseudoVector at hn
  rw [hn]
  unfold unitDirection
  rw [speed_actual_norm,gradientCoordinate,←inner_gradient_left]
  ring

theorem gradientSquare_sub_linear (u : V→ℝ) (p : V→L[ℝ] ℝ) (x : V)
    (hu : DifferentiableAt ℝ u x) :
    gradientSquare (u-(p:V→ℝ)) x=‖gradient u x-(InnerProductSpace.toDual ℝ V).symm p‖^2 := by
  rw [gradientSquare_eq_norm_gradient]
  unfold gradient
  rw [fderiv_sub hu p.differentiableAt,p.fderiv,map_sub]

theorem pseudoVector_square_error_linear (u : V→ℝ) (F : ℝ→ℝ) (p : V→L[ℝ] ℝ)
    (x : V) (hu : DifferentiableAt ℝ u x) (hF : 0≤F (u x)) :
    ‖pseudoVector u F x-(InnerProductSpace.toDual ℝ V).symm p‖^2≤
      2*gradientSquare (u-(p:V→ℝ)) x+4*F (u x) := by
  let a := (InnerProductSpace.toDual ℝ V).symm p
  let G := pseudoVector u F x
  let q := gradient u x
  have hh := norm_add_le (G-q) (q-a)
  rw [show (G-q)+(q-a)=G-a by abel] at hh
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
  have he := radialPseudoVector_error q (F (u x)) hF
  change ‖G-q‖^2≤2*F (u x) at he
  rw [gradientSquare_sub_linear u p x hu]
  change ‖G-a‖^2≤2*‖q-a‖^2+4*F (u x)
  nlinarith [sq_nonneg (‖G-q‖-‖q-a‖)]

open BoxIntegral
variable [Nonempty ι]

/-- From physical-ball gradient energy, obtain the true cube-average
    pseudo-gradient quadratic oscillation, with the exact ordinary
    coordinate volume and optimal Bochner mean. -/
theorem pseudo_cube_variance (I : Box ι) (s τ ε : ℝ) (hs : 0<s) (hτ : 0≤τ) (hε : 0≤ε)
    (hwidth : ∀ i,I.upper i-I.lower i=2*s)
    (u : CoordSpace ι→ℝ) (F : ℝ→ℝ) (p : CoordSpace ι→L[ℝ] ℝ)
    (B : (ι→ℝ)→CoordSpace ι)
    (hBc : ContinuousOn B (Box.Icc I))
    (hB : ∀ y∈I,B y=pseudoVector u F (WithLp.toLp 2 y))
    (hu : ∀ x∈closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s),ContDiffAt ℝ 2 u x)
    (hF : ∀ y∈I,0≤F (u (WithLp.toLp 2 y)) ∧ F (u (WithLp.toLp 2 y))≤ε)
    (hE : (∫ x in closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s),gradientSquare (u-(p:CoordSpace ι→ℝ)) x)
       ≤((Fintype.card ι:ℝ)*s)^(Fintype.card ι)*τ) :
    (∫ y in I,‖B y-Dyadic.boxMean I B‖^2)≤
      (2*((Fintype.card ι:ℝ)/2)^(Fintype.card ι)*τ+4*ε)*Dyadic.mass I := by
  let a := (InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p
  let S := (I : Set (ι→ℝ))
  have hsub : ∀ y∈S,WithLp.toLp 2 y∈closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s) :=
    fun y hy=>coordBoxSet_subset_ball I s hs hwidth (by
      change y∈(I : Set (ι→ℝ)) at hy
      change (MeasurableEquiv.toLp 2 (ι→ℝ)).symm (WithLp.toLp 2 y)∈(I : Set (ι→ℝ))
      exact hy)
  have hc : ContinuousOn (gradientSquare (u-(p:CoordSpace ι→ℝ)))
      (closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s)) := by
    intro x hx
    have hh := (hu x hx).sub p.contDiff.contDiffAt
    have he : gradientSquare (u-(p:CoordSpace ι→ℝ))=fun x=>‖gradient (u-(p:CoordSpace ι→ℝ)) x‖^2 := by
      funext y
      exact gradientSquare_eq_norm_gradient _ _
    rw [he]
    have hgrad : ContinuousAt (gradient (u-(p:CoordSpace ι→ℝ))) x := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (CoordSpace ι)).symm.continuous.continuousAt.comp
        (hh.fderiv_right (m:=1) (by norm_num)).continuousAt
    exact (hgrad.norm.pow 2).continuousWithinAt
  have hGI : IntegrableOn (gradientSquare (u-(p:CoordSpace ι→ℝ)))
      (closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s)) volume := hc.integrableOn_compact (isCompact_closedBall _ _)
  have hGE := cube_energy_from_ball I s τ hs hwidth _ hGI (gradientSquare_nonneg _) hE
  have hBI : IntegrableOn B S volume := hBc.integrableOn_compact I.isCompact_Icc |>.mono_set Box.coe_subset_Icc
  have hBaI : IntegrableOn (fun y=>‖B y-a‖^2) S volume :=
    ((hBc.sub continuousOn_const).norm.pow 2 |>.integrableOn_compact I.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hBmI : IntegrableOn (fun y=>‖B y-Dyadic.boxMean I B‖^2) S volume :=
    ((hBc.sub continuousOn_const).norm.pow 2 |>.integrableOn_compact I.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hν : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (I.measure_coe_lt_top volume).ne
  have hm : 0<(volume.restrict S).real univ := by rw [Measure.real_def,Measure.restrict_apply_univ]; exact Dyadic.mass_pos I
  have hmEq : measureMean (volume.restrict S) B=Dyadic.boxMean I B := by
    unfold measureMean Dyadic.boxMean
    rw [Measure.real_def,Measure.restrict_apply_univ]
    rfl
  have hBmI' : Integrable (fun y=>‖B y-measureMean (volume.restrict S) B‖^2) (volume.restrict S) := by
    rw [hmEq]
    exact hBmI
  have hmean := measureMean_minimizes_square (volume.restrict S) B hm hBI a hBmI' hBaI
  rw [hmEq] at hmean
  apply hmean.trans
  have hi : IntegrableOn (fun y=>gradientSquare (u-(p:CoordSpace ι→ℝ)) (WithLp.toLp 2 y)) S volume := by
    let T := MeasurableEquiv.toLp 2 (ι→ℝ)
    have hmp : MeasurePreserving T volume volume := PiLp.volume_preserving_toLp ι
    have himage : T '' S⊆closedBall (cubeCenter I) ((Fintype.card ι:ℝ)*s) := by
      rintro x ⟨y,hy,rfl⟩
      exact hsub y hy
    exact (hmp.integrableOn_image T.measurableEmbedding).mp (hGI.mono_set himage)
  have hpt : ∀ y∈S,‖B y-a‖^2≤2*gradientSquare (u-(p:CoordSpace ι→ℝ)) (WithLp.toLp 2 y)+4*ε := by
    intro y hy
    rw [hB y hy]
    have h := pseudoVector_square_error_linear u F p (WithLp.toLp 2 y)
      ((hu _ (hsub y hy)).differentiableAt (by norm_num)) (hF y hy).1
    dsimp [a]
    linarith [(hF y hy).2]
  have hI := setIntegral_mono_on hBaI ((hi.const_mul 2).add (integrable_const (4*ε))) I.measurableSet_coe hpt
  change (∫ y in I,‖B y-a‖^2)≤∫ y in I,2*gradientSquare (u-(p:CoordSpace ι→ℝ)) (WithLp.toLp 2 y)+4*ε at hI
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul] at hI
  change (∫ y in I,‖B y-a‖^2)≤2*(∫ y in I,gradientSquare (u-(p:CoordSpace ι→ℝ)) (WithLp.toLp 2 y))+Dyadic.mass I*(4*ε) at hI
  linarith

end Brezis
