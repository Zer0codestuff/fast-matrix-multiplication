import PoissonMass

set_option maxHeartbeats 1000000
open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem poissonKernel_nonnegative (R : ℝ) (hR : 0<R) (x : V)
    (hx : ‖x‖≤R) (y : V) : 0≤poissonKernel R y x := by
  unfold poissonKernel inverseRadiusPower
  rw [ballCutoff_value,sub_zero]
  have h : 0≤R^2-‖x‖^2 := by nlinarith [norm_nonneg x]
  positivity

theorem poissonKernel_far_upper (R ρ δ : ℝ) (hR : 0<R) (hδ : 0<δ)
    (hρ : R<ρ) (hdρ : ρ-R≤R*δ/2) (e y : UnitSphere V)
    (hy : δ≤dist e y) :
    poissonKernel ρ (ρ • (y:V)) (R • (e:V))≤
      ρ^((Module.finrank ℝ V:ℤ)-2)*(ρ^2-R^2)*((R*δ/2)^(Module.finrank ℝ V))⁻¹ := by
  have he : R*dist e y≤‖R • (e:V)-ρ • (y:V)‖+(ρ-R) := by
    have hh := norm_add_le (R • (e:V)-ρ • (y:V)) ((ρ-R) • (y:V))
    have hg : (R • (e:V)-ρ • (y:V))+(ρ-R) • (y:V)=R • ((e:V)-(y:V)) := by module
    rw [hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR.le,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hρ.le),unitSphere_norm,mul_one] at hh
    simpa [Subtype.dist_eq,dist_eq_norm] using hh
  have hp := mul_le_mul_of_nonneg_left hy hR.le
  have hlow : R*δ/2≤‖R • (e:V)-ρ • (y:V)‖ := by linarith
  have hld : 0<R*δ/2 := by positivity
  have hpow := pow_le_pow_left₀ hld.le hlow (Module.finrank ℝ V)
  have hinv := inv_le_inv₀ (pow_pos (hld.trans_le hlow) (Module.finrank ℝ V)) (pow_pos hld (Module.finrank ℝ V)) |>.mpr hpow
  unfold poissonKernel inverseRadiusPower
  rw [ballCutoff_value,sub_zero,unitSphere_scaled_norm R hR.le,zpow_neg,zpow_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by nlinarith : 0≤ρ^2-R^2))
    (zpow_nonneg (hR.trans hρ).le _)

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis
/-- Uniform recovery of a continuous boundary trace from ordinary Poisson
    kernels with poles on a slightly larger sphere. -/
theorem poisson_boundary_approx (y₀ : UnitSphere V) (R : ℝ) (hR : 0<R)
    (b : UnitSphere V→ℝ) (hb : Continuous b) (ε : ℝ) (hε : 0<ε) :
    ∃ ρ>R,∀ e : UnitSphere V,
      |(∫ y,b y*poissonKernel ρ (ρ • (y:V)) (R • (e:V)) ∂(angularProbability y₀))-b e|≤ε := by
  letI : IsProbabilityMeasure (angularProbability y₀) := angularProbability_isProbability y₀
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hb) (ε/2) (by positivity)
  obtain ⟨e₀,he₀,hmax⟩ := (isCompact_univ : IsCompact (univ : Set (UnitSphere V))).exists_isMaxOn
    ⟨y₀,mem_univ _⟩ (hb.abs.continuousOn)
  let B := 2*|b e₀|+1
  have hB : 0<B := by dsimp [B]; positivity
  have hbound : ∀ e y : UnitSphere V,|b y-b e|≤B := by
    intro e y
    have h1 := hmax (mem_univ e)
    have h2 := hmax (mem_univ y)
    change |b e|≤|b e₀| at h1
    change |b y|≤|b e₀| at h2
    dsimp [B]
    linarith [abs_sub (b y) (b e)]
  let Q := fun ρ : ℝ=>ρ^((Module.finrank ℝ V:ℤ)-2)*(ρ^2-R^2)*((R*δ/2)^(Module.finrank ℝ V))⁻¹
  have hQ : ContinuousAt Q R := by
    have h1 : ContinuousAt (fun z : ℝ=>z^((Module.finrank ℝ V:ℤ)-2)) R :=
      continuousAt_zpow₀ R _ (Or.inl hR.ne')
    have h2' : ContinuousAt ((id : ℝ→ℝ)^2-(fun _ : ℝ=>R^2)) R :=
      (continuousAt_id.pow 2).sub continuousAt_const
    have h2 : ContinuousAt (fun z : ℝ=>z^2-R^2) R := by
      change ContinuousAt ((id : ℝ→ℝ)^2-(fun _ : ℝ=>R^2)) R
      exact h2'
    have h3 : ContinuousAt (fun _ : ℝ=>((R*δ/2)^(Module.finrank ℝ V))⁻¹) R := continuousAt_const
    exact (h1.mul h2).mul h3
  have hQ0 : Q R=0 := by simp [Q]
  obtain ⟨η,hη,hQη⟩ := Metric.continuousAt_iff.mp hQ (ε/(2*B)) (by positivity)
  let ρ := R+min (η/2) (R*δ/4)
  have hρ : R<ρ := by
    change R<R+min (η/2) (R*δ/4)
    exact lt_add_of_pos_right _ (lt_min (by positivity) (by positivity))
  have hdρ : ρ-R≤R*δ/2 := by
    dsimp [ρ]
    linarith [min_le_right (η/2) (R*δ/4)]
  have hρnear : dist ρ R<η := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hρ)]
    dsimp [ρ]
    linarith [min_le_left (η/2) (R*δ/4)]
  have hQbound := hQη hρnear
  rw [hQ0,Real.dist_eq,sub_zero] at hQbound
  have hQsmall : Q ρ*B≤ε/2 := by
    have hh := (abs_le.mp hQbound.le).2
    exact (le_div_iff₀ hB).mp (by
      calc Q ρ ≤ ε/(2*B) := hh
           _ = (ε/2)/B := by field_simp)
  refine ⟨ρ,hρ,?_⟩
  intro e
  let K := fun y : UnitSphere V=>poissonKernel ρ (ρ • (y:V)) (R • (e:V))
  have hK : Continuous K := by
    apply continuousOn_univ.mp
    have hF := poissonKernel_joint_continuousOn (V:=V) ρ R hρ (hR.trans hρ) (fun _=>1) continuous_const
    have hmap : MapsTo (fun y : UnitSphere V=>(R • (e:V),y)) univ (closedBall 0 R ×ˢ univ) := by
      intro y hy
      refine ⟨?_,mem_univ _⟩
      rw [mem_closedBall,dist_zero_right,unitSphere_scaled_norm R hR.le]
    have hmapc : Continuous (fun y : UnitSphere V=>(R • (e:V),y)) := continuous_const.prodMk continuous_id
    have hc := hF.comp hmapc.continuousOn hmap
    simpa only [Function.comp_def,one_mul,K] using hc
  have hnonneg : ∀ y,0≤K y := fun y=>poissonKernel_nonnegative _ (hR.trans hρ) _
    (by rw [unitSphere_scaled_norm R hR.le]; exact hρ.le) _
  have hmass : (∫ y,K y ∂(angularProbability y₀))=1 := poissonMass_one y₀ ρ (hR.trans hρ)
    (R • (e:V)) (by rw [unitSphere_scaled_norm R hR.le]; exact hρ)
  have hI : Integrable K (angularProbability y₀) := hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbI : Integrable (fun y=>b y*K y) (angularProbability y₀) := by
    change Integrable (b*K) (angularProbability y₀)
    exact (hb.mul hK).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff : (∫ y,b y*K y ∂(angularProbability y₀))-b e=
      ∫ y,(b y-b e)*K y ∂(angularProbability y₀) := by
    simp_rw [sub_mul]
    rw [integral_sub hbI (hI.const_mul _),integral_const_mul,hmass,mul_one]
  change |(∫ y,b y*K y ∂(angularProbability y₀))-b e|≤ε
  rw [hdiff]
  have hpoint : ∀ y,|(b y-b e)*K y|≤(ε/2)*K y+ε/2 := by
    intro y
    rw [abs_mul,abs_of_nonneg (hnonneg y)]
    by_cases hnear : dist y e<δ
    · have hh := huc hnear
      rw [Real.dist_eq] at hh
      linarith [mul_le_mul_of_nonneg_right hh.le (hnonneg y)]
    · have hh : K y≤Q ρ := poissonKernel_far_upper R ρ δ hR hδ hρ hdρ e y
        (by rw [dist_comm]; exact le_of_not_gt hnear)
      have hd := mul_le_mul (hbound e y) hh (hnonneg y) hB.le
      linarith [mul_nonneg (by positivity : 0≤ε/2) (hnonneg y)]
  have hdiffI : Integrable (fun y=>|(b y-b e)*K y|) (angularProbability y₀) :=
    (hbI.sub (hI.const_mul (b e))).abs.congr (ae_of_all _ (fun y=>by
      change |b y*K y-b e*K y|=|(b y-b e)*K y|
      rw [sub_mul]))
  have hnorm := norm_integral_le_integral_norm (μ:=angularProbability y₀) (fun y=>(b y-b e)*K y)
  simp_rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  calc
    _ ≤ ∫ y,(ε/2)*K y+ε/2 ∂(angularProbability y₀) :=
      integral_mono hdiffI ((hI.const_mul _).add (integrable_const _)) hpoint
    _ = ε := by rw [integral_add (hI.const_mul _) (integrable_const _),integral_const_mul,hmass]; simp

end Brezis
