import RadialDirichletBetween

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

noncomputable def shellMax (u : V→ℝ) (r : ℝ) : ℝ :=
  sSup ((fun e : V=>u (r • e)) '' sphere (0:V) 1)

noncomputable def shellMin (u : V→ℝ) (r : ℝ) : ℝ :=
  -shellMax (fun x=>-u x) r

theorem sphere_smul_mem_closedBall (e : V) (he : e∈sphere (0:V) 1) (r b : ℝ)
    (hr : 0≤r) (hrb : r≤b) : r • e∈closedBall (0:V) b := by
  have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hen,mul_one]
  exact hrb

theorem shellMax_attains (u : V→ℝ) (r b : ℝ) (hr : 0≤r) (hrb : r≤b)
    (hu : ContinuousOn u (closedBall (0:V) b)) :
    ∃ e∈sphere (0:V) 1,shellMax u r=u (r • e) ∧ ∀ z∈sphere (0:V) 1,u (r • z)≤shellMax u r := by
  let S := sphere (0:V) 1
  let f := fun e : V=>u (r • e)
  have hc : ContinuousOn f S := hu.comp (continuous_const.smul continuous_id).continuousOn
    (fun e he=>sphere_smul_mem_closedBall e he r b hr hrb)
  have hs : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨e,he,hm⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn hs hc
  have hG : IsGreatest (f '' S) (f e) := by
    refine ⟨⟨e,he,rfl⟩,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact hm hx
  have heq : shellMax u r=f e := hG.csSup_eq
  exact ⟨e,he,heq,fun z hz=>heq ▸ hm hz⟩

theorem shellMin_attains (u : V→ℝ) (r b : ℝ) (hr : 0≤r) (hrb : r≤b)
    (hu : ContinuousOn u (closedBall (0:V) b)) :
    ∃ e∈sphere (0:V) 1,shellMin u r=u (r • e) ∧ ∀ z∈sphere (0:V) 1,shellMin u r≤u (r • z) := by
  obtain ⟨e,he,hE,hM⟩ := shellMax_attains (fun x=>-u x) r b hr hrb hu.neg
  exact ⟨e,he,by simp [shellMin,hE],fun z hz=>by unfold shellMin; linarith [hM z hz]⟩

theorem shell_extrema_at (u : V→ℝ) (x : V) (b : ℝ) (hx : ‖x‖≤b) (hx0 : x≠0)
    (hu : ContinuousOn u (closedBall (0:V) b)) :
    shellMin u ‖x‖≤u x ∧ u x≤shellMax u ‖x‖ := by
  let e := ‖x‖⁻¹ • x
  have hp := norm_pos_iff.mpr hx0
  have he : e∈sphere (0:V) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hex : ‖x‖ • e=x := by unfold e; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  obtain ⟨_,_,_,hm⟩ := shellMin_attains u ‖x‖ b hp.le hx hu
  obtain ⟨_,_,_,hM⟩ := shellMax_attains u ‖x‖ b hp.le hx hu
  exact ⟨by simpa only [hex] using hm e he,by simpa only [hex] using hM e he⟩

theorem shellMax_continuousOn (u : V→ℝ) (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (hu : ContinuousOn u (closedBall (0:V) b)) :
    ContinuousOn (shellMax u) (Icc a b) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:V) b).uniformContinuousOn_of_continuous hu)
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := huc ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr s hs hrs
  obtain ⟨er,her,hrE,hrM⟩ := shellMax_attains u r b (ha.trans hr.1) hr.2 hu
  obtain ⟨es,hes,hsE,hsM⟩ := shellMax_attains u s b (ha.trans hs.1) hs.2 hu
  have hdist : ∀ e∈sphere (0:V) 1,dist (r • e) (s • e)=dist r s := by
    intro e he
    have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
    rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,hen,mul_one,Real.dist_eq]
  have h1 := hd (r • er) (sphere_smul_mem_closedBall er her r b (ha.trans hr.1) hr.2)
    (s • er) (sphere_smul_mem_closedBall er her s b (ha.trans hs.1) hs.2) (by rwa [hdist er her])
  have h2 := hd (r • es) (sphere_smul_mem_closedBall es hes r b (ha.trans hr.1) hr.2)
    (s • es) (sphere_smul_mem_closedBall es hes s b (ha.trans hs.1) hs.2) (by rwa [hdist es hes])
  rw [Real.dist_eq,abs_lt] at h1 h2 ⊢
  constructor <;> linarith [hrM es hes,hsM er her]

theorem shellMin_continuousOn (u : V→ℝ) (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (hu : ContinuousOn u (closedBall (0:V) b)) :
    ContinuousOn (shellMin u) (Icc a b) :=
  (shellMax_continuousOn (fun x=>-u x) a b ha hab hu.neg).neg

theorem laplacian_nonpos_of_local_max (u : V→ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) : (Δ u) x≤0 := by
  have hmin : IsLocalMin (-u) x := by
    filter_upwards [hmax] with y hy
    exact neg_le_neg hy
  have hh := laplacian_nonneg_of_local_min (-u) x hu.neg hmin
  rw [show -u=(-1:ℝ) • u by funext y; simp,InnerProductSpace.laplacian_smul (-1:ℝ) hu,neg_one_smul] at hh
  linarith

theorem radial_test_laplacian (φ : ℝ→ℝ) (x : V) (m : ℕ)
    (hx : x≠0) (hm : Module.finrank ℝ V=m+1)
    (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    (Δ (fun y : V=>φ ‖y‖)) x=deriv (deriv φ) ‖x‖+(m:ℝ)/‖x‖*deriv φ ‖x‖ := by
  change (Δ (φ ∘ (norm : V→ℝ))) x=_
  rw [laplacian_scalar_comp _ _ _ (contDiffAt_norm ℝ hx) hφ,gradientSquare_norm x hx,laplacian_norm x hx,hm]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_one]
  ring

/-- The actual extrema of a classical semilinear solution on each sphere
    are one-dimensional viscosity sub- and supersolutions for the literal
    radial equation. This is the bridge from the original PDE to the
    verified minimal radial Dirichlet construction. -/
theorem shell_viscosity (u : V→ℝ) (f : ℝ→ℝ) (m : ℕ)
    (hm : Module.finrank ℝ V=m+1) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hu : ContinuousOn u (closedBall (0:V) b))
    (hPDE : ∀ x:V,‖x‖∈Ioo a b→ContDiffAt ℝ 2 u x ∧ (Δ u) x=f (u x)) :
    RadialEnergy.scalarSubsolution (RadialEnergy.radialCoefficient m a) f (shellMax u) a b ∧
    RadialEnergy.scalarSupersolution (RadialEnergy.radialCoefficient m a) f (shellMin u) a b := by
  constructor
  · refine ⟨shellMax_continuousOn u a b ha.le hab.le hu,?_⟩
    intro r hr φ hφ hmax
    have hrp : 0<r := ha.trans hr.1
    obtain ⟨e,he,hE,hM⟩ := shellMax_attains u r b hrp.le hr.2.le hu
    let x := r • e
    have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
    have hxr : ‖x‖=r := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp,hen,mul_one]
    have hxn : x≠0 := norm_ne_zero_iff.mp (by rw [hxr]; exact hrp.ne')
    let Φ := fun y : V=>φ ‖y‖
    have hΦ : ContDiffAt ℝ 2 Φ x := (show ContDiffAt ℝ 2 φ ‖x‖ by rwa [hxr]).comp x (contDiffAt_norm ℝ hxn)
    have hU := hPDE x (by rwa [hxr])
    have hloc : IsLocalMax (u-Φ) x := by
      have hnear : ∀ᶠ y : V in 𝓝 x,‖y‖∈Ioo a b :=
        continuous_norm.continuousAt.eventually (Ioo_mem_nhds (by change a<‖x‖; rw [hxr]; exact hr.1) (by change ‖x‖<b; rw [hxr]; exact hr.2))
      have hh := continuous_norm.continuousAt.tendsto.eventually (show ∀ᶠ t in 𝓝 ‖x‖,
        (shellMax u-φ) t≤(shellMax u-φ) r from by rwa [hxr])
      filter_upwards [hnear,hh] with y hy hymax
      have hyn : y≠0 := norm_ne_zero_iff.mp (ha.trans hy.1).ne'
      have hEy := (shell_extrema_at u y b hy.2.le hyn hu).2
      change u y-φ ‖y‖≤u x-φ ‖x‖
      rw [hxr,←hE]
      exact (sub_le_sub_right hEy _).trans hymax
    have hΔ := laplacian_nonpos_of_local_max (u-Φ) x (hU.1.sub hΦ) hloc
    rw [hU.1.laplacian_sub hΦ,hU.2] at hΔ
    have hT := radial_test_laplacian φ x m hxn hm (by rwa [hxr])
    change (Δ Φ) x=_ at hT
    rw [hT,hxr,←hE] at hΔ
    rw [RadialEnergy.radialCoefficient_eq m a r ha hr.1.le]
    linarith
  · refine ⟨shellMin_continuousOn u a b ha.le hab.le hu,?_⟩
    intro r hr φ hφ hmin
    have hrp : 0<r := ha.trans hr.1
    obtain ⟨e,he,hE,hM⟩ := shellMin_attains u r b hrp.le hr.2.le hu
    let x := r • e
    have hen : ‖e‖=1 := by simpa [mem_sphere,dist_zero_right] using he
    have hxr : ‖x‖=r := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp,hen,mul_one]
    have hxn : x≠0 := norm_ne_zero_iff.mp (by rw [hxr]; exact hrp.ne')
    let Φ := fun y : V=>φ ‖y‖
    have hΦ : ContDiffAt ℝ 2 Φ x := (show ContDiffAt ℝ 2 φ ‖x‖ by rwa [hxr]).comp x (contDiffAt_norm ℝ hxn)
    have hU := hPDE x (by rwa [hxr])
    have hloc : IsLocalMin (u-Φ) x := by
      have hnear : ∀ᶠ y : V in 𝓝 x,‖y‖∈Ioo a b :=
        continuous_norm.continuousAt.eventually (Ioo_mem_nhds (by change a<‖x‖; rw [hxr]; exact hr.1) (by change ‖x‖<b; rw [hxr]; exact hr.2))
      have hh := continuous_norm.continuousAt.tendsto.eventually (show ∀ᶠ t in 𝓝 ‖x‖,
        (shellMin u-φ) r≤(shellMin u-φ) t from by rwa [hxr])
      filter_upwards [hnear,hh] with y hy hymin
      have hyn : y≠0 := norm_ne_zero_iff.mp (ha.trans hy.1).ne'
      have hEy := (shell_extrema_at u y b hy.2.le hyn hu).1
      change u x-φ ‖x‖≤u y-φ ‖y‖
      rw [hxr,←hE]
      exact hymin.trans (sub_le_sub_right hEy _)
    have hΔ := laplacian_nonneg_of_local_min (u-Φ) x (hU.1.sub hΦ) hloc
    rw [hU.1.laplacian_sub hΦ,hU.2] at hΔ
    have hT := radial_test_laplacian φ x m hxn hm (by rwa [hxr])
    change (Δ Φ) x=_ at hT
    rw [hT,hxr,←hE] at hΔ
    rw [RadialEnergy.radialCoefficient_eq m a r ha hr.1.le]
    linarith

end Brezis

