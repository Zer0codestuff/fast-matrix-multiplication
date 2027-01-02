import ActualCubeContraction

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

def centeredCube (x : CoordSpace ι) (s : ℝ) (hs : 0<s) : Box ι where
  lower i := x i-s
  upper i := x i+s
  lower_lt_upper i := by linarith

theorem centeredCube_width (x : CoordSpace ι) (s : ℝ) (hs : 0<s) (i : ι) :
    (centeredCube x s hs).upper i-(centeredCube x s hs).lower i=2*s := by
  simp [centeredCube]; ring

theorem centeredCube_center (x : CoordSpace ι) (s : ℝ) (hs : 0<s) :
    cubeCenter (centeredCube x s hs)=x := by
  ext i
  change (x i-s+(x i+s))/2=x i
  ring

theorem centeredCube_isCube (x : CoordSpace ι) (s : ℝ) (hs : 0<s) :
    Dyadic.IsCube (centeredCube x s hs) := fun i j=>by rw [centeredCube_width,centeredCube_width]

theorem centeredCube_le (x : CoordSpace ι) (s t : ℝ) (hs : 0<s) (ht : 0<t) (hst : s≤t) :
    centeredCube x s hs≤centeredCube x t ht := by
  rw [Box.le_iff_bounds]
  constructor <;> intro i <;> simp only [centeredCube] <;> linarith

theorem coordBoxSet_mono {I J : Box ι} (h : I≤J) : coordBoxSet I⊆coordBoxSet J :=
  fun x hx=>Box.coe_subset_coe.mpr h hx

noncomputable def physicalCubeRMS (I : Box ι) (G : CoordSpace ι→CoordSpace ι) : ℝ :=
  Real.sqrt ((Dyadic.mass I)⁻¹*(∫ x in coordBoxSet I,‖G x-physicalCubeMean I G‖^2))

theorem physicalCubeRMS_nonneg (I : Box ι) (G : CoordSpace ι→CoordSpace ι) :
    0≤physicalCubeRMS I G := Real.sqrt_nonneg _

theorem physicalCubeRMS_exact (I : Box ι) (G : CoordSpace ι→CoordSpace ι) :
    (∫ x in coordBoxSet I,‖G x-physicalCubeMean I G‖^2)=
      Dyadic.mass I*(physicalCubeRMS I G)^2 := by
  unfold physicalCubeRMS
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Dyadic.mass_pos I).le) (integral_nonneg (fun _=>sq_nonneg _))),
    ←mul_assoc,mul_inv_cancel₀ (Dyadic.mass_pos I).ne',one_mul]

theorem physicalCubeRMS_le (I : Box ι) (G : CoordSpace ι→CoordSpace ι) (a : ℝ) (ha : 0≤a)
    (h : (∫ x in coordBoxSet I,‖G x-physicalCubeMean I G‖^2)≤Dyadic.mass I*a^2) :
    physicalCubeRMS I G≤a := by
  rw [physicalCubeRMS_exact] at h
  exact (sq_le_sq₀ (physicalCubeRMS_nonneg I G) ha).mp
    (le_of_mul_le_mul_left h (Dyadic.mass_pos I))

theorem physicalCubeMean_drift (I J : Box ι) (hJI : J≤I) (G : CoordSpace ι→CoordSpace ι)
    (hG : Continuous G) (C : ℝ) (hC : 0≤C)
    (hvol : Dyadic.mass I≤C^2*Dyadic.mass J) :
    dist (physicalCubeMean J G) (physicalCubeMean I G)≤C*physicalCubeRMS I G := by
  let B := fun x=>G x-physicalCubeMean I G
  let P := coordBoxSet I
  let Q := coordBoxSet J
  let ν := volume.restrict Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite J).ne
  have hm : ν.real univ=Dyadic.mass J := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]
  have hp : 0<ν.real univ := by rw [hm]; exact Dyadic.mass_pos J
  have hBc : Continuous B := hG.sub continuous_const
  have hBi : Integrable B ν := coordBoxSet_vector_integrableOn J B hBc
  have hBs : Integrable (fun x=>‖B x‖^2) ν := coordBoxSet_integrableOn J _ (hBc.norm.pow 2)
  have hh := measureMean_norm_sq_le ν B hp hBi hBs
  change ‖physicalCubeMean J B‖^2≤(ν.real univ)⁻¹*(∫ x in Q,‖B x‖^2) at hh
  rw [physicalCubeMean_sub_const J G hG,hm] at hh
  have hPQ : Q⊆P := coordBoxSet_mono hJI
  have hI : IntegrableOn (fun x=>‖B x‖^2) P volume := coordBoxSet_integrableOn I _ (hBc.norm.pow 2)
  have he : (∫ x in Q,‖B x‖^2)≤Dyadic.mass I*(physicalCubeRMS I G)^2 := by
    refine (setIntegral_mono_set hI (ae_of_all _ (fun x=>sq_nonneg _)) (Filter.Eventually.of_forall hPQ)).trans_eq ?_
    exact physicalCubeRMS_exact I G
  have hE := mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right hvol (sq_nonneg _))) (inv_nonneg.mpr (Dyadic.mass_pos J).le)
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (physicalCubeRMS_nonneg _ _))).mp
  refine hh.trans (hE.trans_eq ?_)
  field_simp [(Dyadic.mass_pos J).ne']

theorem physicalCubeMean_near_point (I : Box ι) (G : CoordSpace ι→CoordSpace ι)
    (hG : Continuous G) (a : CoordSpace ι) (δ : ℝ) (hδ : 0≤δ)
    (hclose : ∀ x∈coordBoxSet I,‖G x-a‖≤δ) :
    ‖physicalCubeMean I G-a‖≤δ := by
  let B := fun x=>G x-a
  let Q := coordBoxSet I
  let ν := volume.restrict Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite I).ne
  have hm : ν.real univ=Dyadic.mass I := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]
  have hp : 0<ν.real univ := by rw [hm]; exact Dyadic.mass_pos I
  have hBc : Continuous B := hG.sub continuous_const
  have hBi : Integrable B ν := coordBoxSet_vector_integrableOn I B hBc
  have hBs : Integrable (fun x=>‖B x‖^2) ν := coordBoxSet_integrableOn I _ (hBc.norm.pow 2)
  have hh := measureMean_norm_sq_le ν B hp hBi hBs
  change ‖physicalCubeMean I B‖^2≤(ν.real univ)⁻¹*(∫ x in Q,‖B x‖^2) at hh
  rw [physicalCubeMean_sub_const I G hG] at hh
  have hsq : ∀ᵐ x ∂ν,‖B x‖^2≤δ^2 := by
    filter_upwards [ae_restrict_mem (coordBoxSet_measurable I)] with x hx
    exact (sq_le_sq₀ (norm_nonneg _) hδ).mpr (hclose x hx)
  have hi := integral_mono_ae hBs (integrable_const (δ^2)) hsq
  rw [integral_const,smul_eq_mul] at hi
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)).trans_eq (by field_simp [hp.ne']))

theorem centeredCubeMeans_limit (x : CoordSpace ι) (s θ : ℝ)
    (hs : 0<s) (hθ : 0<θ) (hθ1 : θ<1)
    (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G) :
    Tendsto (fun j : ℕ=>physicalCubeMean (centeredCube x (s*θ^j) (mul_pos hs (pow_pos hθ j))) G)
      atTop (𝓝 (G x)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hcont := Metric.continuousAt_iff.mp (hG.continuousAt (x:=x)) (δ/2) (by positivity)
  obtain ⟨ε,hε,hcont⟩ := hcont
  have hpow : Tendsto (fun j : ℕ=>((Fintype.card ι:ℝ)*s)*θ^j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  have hev := hpow.eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with j hj
  let I := centeredCube x (s*θ^j) (mul_pos hs (pow_pos hθ j))
  have hsub : coordBoxSet I⊆closedBall x ((Fintype.card ι:ℝ)*(s*θ^j)) := by
    have hh := coordBoxSet_subset_ball I (s*θ^j) (mul_pos hs (pow_pos hθ j)) (centeredCube_width _ _ _)
    rwa [centeredCube_center] at hh
  have hh := physicalCubeMean_near_point I G hG (G x) (δ/2) (by positivity)
    (fun y hy=>by
      have hy' := hsub hy
      change dist y x≤(Fintype.card ι:ℝ)*(s*θ^j) at hy'
      have hlt : dist y x<ε := hy'.trans_lt (by change ((Fintype.card ι:ℝ)*s)*θ^j<ε at hj; nlinarith)
      exact (by simpa [dist_eq_norm] using (hcont hlt).le))
  change dist (physicalCubeMean I G) (G x)<δ
  rw [dist_eq_norm]
  exact hh.trans_lt (by linarith)

/-- Actual geometric nested physical cubes, with no assumption that
    later means stay nonzero. The nondegenerate contraction inductively
    supplies exactly the hypothesis for every subsequent step. -/
theorem physicalCube_contraction_limit (x : CoordSpace ι) (s θ M C : ℝ)
    (hs : 0<s) (hθ : 0<θ) (hθ1 : θ<1) (hC : 0≤C)
    (hCvol : 1≤C^2*θ^(Fintype.card ι))
    (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G) (p : CoordSpace ι)
    (hinit :
      let I := centeredCube x s hs
      dist (physicalCubeMean I G) p+2*C*physicalCubeRMS I G≤‖p‖-M)
    (hstep : ∀ t (ht : 0<t),t≤s→
      let I := centeredCube x t ht
      let J := centeredCube x (θ*t) (mul_pos hθ ht)
      M≤‖physicalCubeMean I G‖→physicalCubeRMS J G≤physicalCubeRMS I G/2) :
    dist (G x) (physicalCubeMean (centeredCube x s hs) G)≤
      2*C*physicalCubeRMS (centeredCube x s hs) G := by
  let r := fun j : ℕ=>s*θ^j
  have hr : ∀ j,0<r j := fun j=>mul_pos hs (pow_pos hθ j)
  let I := fun j=>centeredCube x (r j) (hr j)
  let a := fun j=>physicalCubeMean (I j) G
  let e := fun j=>physicalCubeRMS (I j) G
  have hrnext : ∀ j,r (j+1)=θ*r j := by intro j; simp only [r,pow_succ]; ring
  have hrle : ∀ j,r j≤s := fun j=>by
    have h := pow_le_one₀ hθ.le hθ1.le (n:=j)
    simpa [r] using mul_le_mul_of_nonneg_left h hs.le
  have hI0 : I 0=centeredCube x s hs := by
    have hh : r 0=s := by simp [r]
    simp [I,hh]
  have hinit' : dist (a 0) p+2*C*e 0≤‖p‖-M := by simpa only [a,e,hI0] using hinit
  have hs' : ∀ j,M≤‖a j‖→e (j+1)≤e j/2 := by
    intro j hj
    have hh := hstep (r j) (hr j) (hrle j) hj
    have heq : I (j+1)=centeredCube x (θ*r j) (mul_pos hθ (hr j)) := by
      simp only [I,hrnext]
    simpa only [e,heq] using hh
  have hd : ∀ j,dist (a (j+1)) (a j)≤C*e j := by
    intro j
    have hle : r (j+1)≤r j := by rw [hrnext]; nlinarith [hr j]
    have hJI := centeredCube_le x (r (j+1)) (r j) (hr (j+1)) (hr j) hle
    have hv : Dyadic.mass (I j)≤C^2*Dyadic.mass (I (j+1)) := by
      rw [cube_mass_width (I j) (r j) (centeredCube_width _ _ _),
        cube_mass_width (I (j+1)) (r (j+1)) (centeredCube_width _ _ _),hrnext,
        show 2*(θ*r j)=θ*(2*r j) by ring,mul_pow θ (2*r j)]
      have h := mul_le_mul_of_nonneg_right hCvol (pow_nonneg (by positivity : 0≤2*r j) (Fintype.card ι))
      simpa only [one_mul,mul_assoc] using h
    exact physicalCubeMean_drift (I j) (I (j+1)) hJI G hG C hC hv
  have hl : Tendsto a atTop (𝓝 (G x)) := centeredCubeMeans_limit x s θ hs hθ hθ1 G hG
  have hh := centered_mean_limit a e p (G x) M C hC (fun j=>physicalCubeRMS_nonneg _ _) hinit' hs' hd hl
  simpa only [a,e,hI0] using hh

end Brezis

