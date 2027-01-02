import MovingPlane

open Filter Set
open scoped Topology InnerProductSpace Laplacian
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spherical-boundary comparison that remains to be deduced from
    the original radial-collar and affine-gradient compactness proof. -/
def GoodSphereCondition (u : E → ℝ) : Prop :=
  ∀ e : E, ‖e‖=1 → ∀ l₀ r : ℝ, 0<l₀ → l₀≤r → r<1 →
    ∃ R : ℝ, r<R ∧ R<1 ∧
      ∀ l ∈ Icc l₀ R, ∀ x, ‖x‖=R → l<⟪e,x⟫_ℝ →
      u (reflect e l x)<u x

theorem positive_plane_comparison (f : ℝ → ℝ) (u : E → ℝ)
    (hn : 0<Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hu : ∀ x, ‖x‖<1 → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<1 → (Δ u) x=f (u x))
    (hgood : GoodSphereCondition u) :
    ∀ e : E, ‖e‖=1 → ∀ l : ℝ, 0<l → ∀ x, ‖x‖<1 →
      l≤⟪e,x⟫_ℝ → u (reflect e l x)≤u x := by
  intro e he l hl x hx hx'
  have hnorm := real_inner_le_norm e x
  rw [he,one_mul] at hnorm
  have hle : l≤‖x‖ := hx'.trans hnorm
  obtain ⟨R,hR,hR1,hsphere⟩ := hgood e he l ‖x‖ hl hle hx
  exact finite_semilinear_moving_plane_C1 e l R f u he hl.le (lt_of_le_of_lt hle hR)
    hn hf (fun y hy => hu y (lt_of_le_of_lt hy hR1))
    (fun y hy => hPDE y (hy.trans hR1)) hsphere l ⟨le_rfl,hle.trans hR.le⟩
      x ⟨hR.le,hx'⟩

theorem central_reflect_opposite (e x : E) :
    reflect (-e) 0 x = reflect e 0 x := by
  unfold reflect
  simp [inner_neg_left]

/-- Passage to the central planes and exact radial equality. -/
theorem radial_of_good_spheres (f : ℝ → ℝ) (u : E → ℝ)
    (hn : 0<Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hu : ∀ x, ‖x‖<1 → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<1 → (Δ u) x=f (u x))
    (hgood : GoodSphereCondition u) :
    ∀ x y, ‖x‖<1 → ‖x‖=‖y‖ → u x=u y := by
  have hp := positive_plane_comparison f u hn hf hu hPDE hgood
  have hpos : ∀ e : E, ‖e‖=1 → ∀ x, ‖x‖<1 → 0≤⟪e,x⟫_ℝ →
      u (reflect e 0 x)≤u x := by
    intro e he x hx he'
    by_cases hz : ⟪e,x⟫_ℝ=0
    · rw [reflect_plane_fixed e 0 x hz]
    have hlt : 0<⟪e,x⟫_ℝ := lt_of_le_of_ne he' (Ne.symm hz)
    by_contra hneg
    have hu' : ‖reflect e 0 x‖<1 := (central_reflect_norm e x he).symm ▸ hx
    have hcont : ContinuousAt (fun l : ℝ => u (reflect e l x)) 0 := by
      have hh : ContinuousAt (fun l : ℝ => reflect e l x) 0 := by
        have hmap : ContinuousAt (fun l : ℝ => (l,x)) 0 := by fun_prop
        exact (reflect_continuous e).continuousAt.comp hmap
      exact (hu _ hu').continuousAt.comp_of_eq hh rfl
    have hbad : ∀ᶠ l : ℝ in 𝓝[>] (0:ℝ), u x < u (reflect e l x) :=
      eventually_nhdsWithin_of_eventually_nhds (hcont.eventually (Ioi_mem_nhds (lt_of_not_ge hneg)))
    have hsmall : ∀ᶠ l : ℝ in 𝓝[>] (0:ℝ), l<⟪e,x⟫_ℝ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
    have hpos' : ∀ᶠ l : ℝ in 𝓝[>] (0:ℝ), 0<l := self_mem_nhdsWithin
    obtain ⟨l,hb,hs,hh⟩ := (hbad.and (hsmall.and hpos')).exists
    exact (not_lt_of_ge (hp e he l hh x hx hs.le)) hb
  have hall : ∀ e : E, ‖e‖=1 → ∀ x, ‖x‖<1 → u (reflect e 0 x)≤u x := by
    intro e he x hx
    by_cases h : 0≤⟪e,x⟫_ℝ
    · exact hpos e he x hx h
    · have h' : 0≤⟪-e,x⟫_ℝ := by rw [inner_neg_left]; linarith
      have hh := hpos (-e) (by simp [he]) x hx h'
      rwa [central_reflect_opposite] at hh
  apply radial_of_central_reflections
  intro e he x hx
  have hy : ‖reflect e 0 x‖<1 := (central_reflect_norm e x he).symm ▸ hx
  have hh := hall e he (reflect e 0 x) hy
  rw [centralRef_involutive e he x] at hh
  exact le_antisymm (hall e he x hx) hh

/-- Strict comparison on every interior positive half-ball. -/
theorem strict_positive_plane_comparison (f : ℝ → ℝ) (u : E → ℝ)
    (hn : 0<Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hu : ∀ x, ‖x‖<1 → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<1 → (Δ u) x=f (u x))
    (hgood : GoodSphereCondition u)
    (e : E) (he : ‖e‖=1) (l : ℝ) (hl : 0<l) (hl1 : l<1) :
    ∀ x, ‖x‖<1 → l<⟪e,x⟫_ℝ → u (reflect e l x)<u x := by
  intro x hx hx'
  let w : E → ℝ := fun y => u y-u (reflect e l y)
  obtain ⟨R',hR',hR'1,hsphere⟩ := hgood e he l l hl le_rfl hl1
  let R := (max R' ‖x‖+1)/2
  have hR1 : R<1 := by dsimp [R]; have hh := max_lt hR'1 hx; linarith
  have hRR : R'<R := by dsimp [R]; have hh := max_lt hR'1 hx; linarith [le_max_left R' ‖x‖]
  have hxR : ‖x‖<R := by dsimp [R]; have hh := max_lt hR'1 hx; linarith [le_max_right R' ‖x‖]
  obtain ⟨C,hC,hLip⟩ := compact_reaction_bound R f u hf
    (fun y hy => (hu y (lt_of_le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hy) hR1)).continuousAt.continuousWithinAt)
  have hpos := positive_plane_comparison f u hn hf hu hPDE hgood
  have hw : ∀ y ∈ openCap e l R, ContDiffAt ℝ 2 w y ∧ (Δ w) y≤C*w y := by
    intro y hy
    have hn' : ‖reflect e l y‖<R := lt_of_le_of_lt (reflect_norm_le e he l hl.le y hy.2.le) hy.1
    let g := u ∘ reflect e l
    have hg : ContDiffAt ℝ 2 g y := (hu _ (hn'.trans hR1)).comp y (reflect_smooth e l y)
    have huc := hu y (hy.1.trans hR1)
    have hΔ : (Δ w) y = (Δ u) y-(Δ g) y := huc.laplacian_sub hg
    have hΔg : (Δ g) y = f (g y) := by
      change (Δ (u ∘ reflect e l)) y = _
      rw [laplacian_reflect e he l u y,hPDE _ (hn'.trans hR1)]
      rfl
    have hnon := sub_nonneg.mpr (hpos e he l hl y (hy.1.trans hR1) hy.2.le)
    refine ⟨huc.sub hg,?_⟩
    rw [hΔ,hΔg,hPDE y (hy.1.trans hR1)]
    calc
      _ ≤ |f (u y)-f (u (reflect e l y))| := le_abs_self _
      _ ≤ C*|u y-u (reflect e l y)| := hLip y _ hy.1.le hn'.le
      _ = C*w y := by rw [abs_of_nonneg hnon]
  have hnonneg : ∀ y ∈ openCap e l R, 0≤w y :=
    fun y hy => sub_nonneg.mpr (hpos e he l hl y (hy.1.trans hR1) hy.2.le)
  let z := R' • e
  have hzp : 0<R' := hl.trans hR'
  have hzn : ‖z‖=R' := by simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos hzp,he]
  have hze : ⟪e,z⟫_ℝ=R' := by simp [z,real_inner_smul_right,he,real_inner_self_eq_norm_sq]
  have hz : z ∈ openCap e l R := ⟨by rwa [hzn],by rwa [hze]⟩
  have hzpos : 0<w z := sub_pos.mpr (hsphere l ⟨le_rfl,hR'.le⟩ z hzn (by rwa [hze]))
  exact sub_pos.mp (strong_positive (openCap e l R) w C
    (openCap_isOpen e l R) (openCap_preconnected e l R) hC hnonneg hw
      ⟨z,hz,hzpos⟩ x ⟨hxR,hx'⟩)

/-- At the plane, the reflected solution has twice the inward derivative
    of the original function in the plane normal direction. -/
theorem reflection_difference_fderiv (e x : E) (he : ‖e‖=1) (l : ℝ) (u : E → ℝ)
    (hx : ⟪e,x⟫_ℝ=l) (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fun y => u y-u (reflect e l y)) x e = 2*fderiv ℝ u x e := by
  let w : E → ℝ := fun y => u y-u (reflect e l y)
  have hw : DifferentiableAt ℝ w x := by
    exact (hu.sub ((by rw [reflect_plane_fixed e l x hx]; exact hu : ContDiffAt ℝ 2 u (reflect e l x)).comp x (reflect_smooth e l x))).differentiableAt (by norm_num)
  have hline : ∀ t : ℝ, reflect e l (x+t • e)=x-t • e := by
    intro t
    unfold reflect
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hx]
    simp
    module
  have hfun : (fun t : ℝ => w (x+t • e)) = fun t => u (x+t • e)-u (x-t • e) := by
    funext t
    exact congrArg (fun z => u (x+t • e)-u z) (hline t)
  change fderiv ℝ w x e=_
  rw [← line_first_eq_fderiv w x e hw,hfun]
  have hl : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have hr : HasDerivAt (fun t : ℝ => x-t • e) (-e) 0 := by
    change HasDerivAt ((fun _ : ℝ => x)-(fun t : ℝ => t • e)) (-e) 0
    simpa using (hasDerivAt_const (0:ℝ) x).sub ((hasDerivAt_id (0:ℝ)).smul_const e)
  have hd := hu.differentiableAt (by norm_num) |>.hasFDerivAt
  have hleft := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hright := hd.comp_hasDerivAt_of_eq 0 hr (by simp)
  have hh := hleft.sub hright
  have hfuns : (fun t : ℝ => u (x+t • e)-u (x-t • e)) =
      (u ∘ (fun t : ℝ => x+t • e)) - (u ∘ (fun t : ℝ => x-t • e)) := by funext t; rfl
  rw [hfuns]
  simpa only [map_neg,sub_neg_eq_add,two_mul] using hh.deriv

/-- The good-sphere condition implies the true strict outward derivative,
    by a tangent ball after establishing strict positive-plane comparison. -/
theorem strict_radial_derivative_of_good_spheres (f : ℝ → ℝ) (u : E → ℝ)
    (hn : 0<Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hu : ∀ x, ‖x‖<1 → ContDiffAt ℝ 2 u x)
    (hPDE : ∀ x, ‖x‖<1 → (Δ u) x=f (u x))
    (hgood : GoodSphereCondition u) :
    ∀ x, ‖x‖<1 → x≠0 → 0<fderiv ℝ u x x := by
  intro x hx hx0
  let l := ‖x‖
  have hl : 0<l := norm_pos_iff.mpr hx0
  let e := l⁻¹ • x
  have he : ‖e‖=1 := by simp [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),l,hl.ne']
  have hex : l • e=x := by dsimp [e]; rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  have hproj : ⟪e,x⟫_ℝ=l := by
    dsimp [e]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    change l⁻¹*l^2=l
    field_simp [hl.ne']
  let R := (l+1)/2
  have hR : l<R := by dsimp [R,l]; linarith
  have hR1 : R<1 := by dsimp [R,l]; linarith
  let r := (R-l)/4
  have hr : 0<r := by dsimp [r]; linarith
  let a := x+r • e
  let w : E → ℝ := fun y => u y-u (reflect e l y)
  have hxa : x-a=-(r • e) := by dsimp [a]; abel
  have hax : a-x=r • e := by dsimp [a]; abel
  have hnormxa : ‖x-a‖=r := by rw [hxa,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one]
  have haBound : ‖a‖≤l+r := by
    calc
      ‖a‖ ≤ ‖x‖+‖r • e‖ := norm_add_le _ _
      _ = _ := by simp [l,norm_smul,Real.norm_eq_abs,abs_of_pos hr,he]
  have haProj : ⟪e,a⟫_ℝ=l+r := by simp [a,inner_add_right,real_inner_smul_right,hproj,he,real_inner_self_eq_norm_sq]
  have hball : ∀ y, ‖y-a‖≤r → ‖y‖<R ∧ l≤⟪e,y⟫_ℝ := by
    intro y hy
    have h1 : ‖y‖≤‖y-a‖+‖a‖ := by simpa using (norm_add_le (y-a) a)
    have h2 := real_inner_le_norm e (a-y)
    rw [inner_sub_right,haProj,he,one_mul,norm_sub_rev] at h2
    exact ⟨by dsimp [r] at hy haBound; linarith,by linarith⟩
  have hball' : ∀ y, ‖y-a‖<r → l<⟪e,y⟫_ℝ := by
    intro y hy
    have h2 := real_inner_le_norm e (a-y)
    rw [inner_sub_right,haProj,he,one_mul,norm_sub_rev] at h2
    linarith
  obtain ⟨C,hC,hLip⟩ := compact_reaction_bound R f u hf
    (fun y hy => (hu y (lt_of_le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hy) hR1)).continuousAt.continuousWithinAt)
  have hwx : w x=0 := by simp [w,reflect_plane_fixed e l x hproj]
  have hnonneg : ∀ y, ‖y-a‖≤r → 0≤w y := fun y hy =>
    sub_nonneg.mpr (positive_plane_comparison f u hn hf hu hPDE hgood e he l hl y
      ((hball y hy).1.trans hR1) (hball y hy).2)
  have hwSmooth : ∀ y, ‖y-a‖≤r → ContDiffAt ℝ 2 w y := by
    intro y hy
    have hh := hball y hy
    have hyy := (reflect_norm_le e he l hl.le y hh.2).trans hh.1.le
    exact (hu y (hh.1.trans hR1)).sub ((hu _ (lt_of_le_of_lt hyy hR1)).comp y (reflect_smooth e l y))
  have hwPDE : ∀ y, ‖y-a‖<r → ContDiffAt ℝ 2 w y ∧ (Δ w) y≤C*w y := by
    intro y hy
    have hh := hball y hy.le
    have hyy : ‖reflect e l y‖<R := lt_of_le_of_lt (reflect_norm_le e he l hl.le y hh.2) hh.1
    let g := u ∘ reflect e l
    have hg : ContDiffAt ℝ 2 g y := (hu _ (hyy.trans hR1)).comp y (reflect_smooth e l y)
    have hΔ : (Δ w) y = (Δ u) y-(Δ g) y := (hu y (hh.1.trans hR1)).laplacian_sub hg
    have hΔg : (Δ g) y=f (g y) := by
      change (Δ (u ∘ reflect e l)) y=_
      rw [laplacian_reflect e he l u y,hPDE _ (hyy.trans hR1)]
      rfl
    refine ⟨hwSmooth y hy.le,?_⟩
    rw [hΔ,hΔg,hPDE y (hh.1.trans hR1)]
    calc
      _ ≤ |f (u y)-f (u (reflect e l y))| := le_abs_self _
      _ ≤ C*|u y-u (reflect e l y)| := hLip y _ hh.1.le hyy.le
      _ = C*w y := by rw [abs_of_nonneg (hnonneg y hy.le)]
  have hhopf := inward_Hopf_ball a r C w x hr hC hnormxa hwx
      ((hwSmooth x hnormxa.le).differentiableAt (by norm_num))
      (fun y hy => (hwSmooth y (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)).continuousAt.continuousWithinAt)
      (fun y hy => sub_pos.mpr (strict_positive_plane_comparison f u hn hf hu hPDE hgood e he l hl hx
        y ((hball y hy.le).1.trans hR1) (hball' y hy)))
      hnonneg hwPDE
  rw [hax] at hhopf
  simp only [map_smul,smul_eq_mul] at hhopf
  have heq : fderiv ℝ w x e = 2*fderiv ℝ u x e :=
    reflection_difference_fderiv e x he l u hproj (hu x hx)
  rw [heq] at hhopf
  have heval : fderiv ℝ u x x = l*fderiv ℝ u x e := by
    calc
      _ = fderiv ℝ u x (l • e) := congrArg (fderiv ℝ u x) hex.symm
      _ = _ := by simp
  rw [heval]
  have hp : 0<fderiv ℝ u x e := by
    by_contra hh
    have hnon := mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2) (le_of_not_gt hh))
    linarith
  exact mul_pos hl hp

end Brezis
