import Statement
import GoodSphereConclusion

open Filter Set Metric
open scoped Topology InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The good annulus output of the original radial-collar and uniform
    affine C1 compactness argument, in literal geometric form. -/
def GoodAnnulusCondition (u : V → ℝ) : Prop :=
  ∀ e : V, ‖e‖=1 → ∀ l₀ r : ℝ, 0<l₀ → l₀≤r → r<1 →
    ∃ R h : ℝ, r<R ∧ R<1 ∧ 0<h ∧ h/2≤R ∧ R*h≤l₀^2 ∧
      (∀ x y, ‖x‖=R → ‖y‖≤R-h/2 → u y<u x) ∧
      (∀ z, R-h/2≤‖z‖ → ‖z‖≤R → l₀/2≤⟪e,z⟫_ℝ →
        0<fderiv ℝ u z e)

/-- Pure geometric passage from the actual good annulus to spherical
    moving-plane comparison.  The segment of the reflection lies entirely
    in the collar when the reflected endpoint is not already deeper. -/
theorem good_sphere_of_annulus (u : V → ℝ)
    (hu : ∀ x, ‖x‖<1 → ContDiffAt ℝ 2 u x) (hgood : GoodAnnulusCondition u) :
    GoodSphereCondition u := by
  intro e he l₀ r hl₀ hlr hr
  obtain ⟨R,h,hR,hR1,hh,hhR,hsmall,hgap,hgrad⟩ := hgood e he l₀ r hl₀ hlr hr
  refine ⟨R,hR,hR1,?_⟩
  intro l hl x hx hs
  let y := reflect e l x
  have hlpos : 0<l := hl₀.trans_le hl.1
  have hy : ‖y‖≤R := (reflect_norm_le e he l hlpos.le x hs.le).trans hx.le
  by_cases hdeep : ‖y‖≤R-h/2
  · exact hgap x y hx hdeep
  have hyclose : R-h/2<‖y‖ := lt_of_not_ge hdeep
  let D := 2*(⟪e,x⟫_ℝ-l)
  have hD : 0<D := by dsimp [D]; linarith
  have hxy : y+D • e=x := by
    change x-D • e+D • e=x
    abel
  have hgap2 : R^2-‖y‖^2=2*l*D := by
    have hh := reflection_radial_gap e x l he
    rw [hx] at hh
    change R^2-‖y‖^2=4*l*(⟪e,x⟫_ℝ-l) at hh
    rw [hh]
    simp [D]
    ring
  have hDupper : D≤l₀/2 := by
    have h1 : R-‖y‖<h/2 := by linarith
    have h2 : R+‖y‖≤2*R := by linarith
    have hRp : 0<R := lt_of_le_of_lt (hl₀.le.trans hlr) hR
    have h3 := mul_le_mul h1.le h2 (by positivity : 0≤R+‖y‖) (by positivity : 0≤h/2)
    have h4 : 2*l*D≤l₀^2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right hl.1 hD.le
    have hh : 2*l₀*D≤l₀^2 := by linarith
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      have hh' : 2*D≤l₀ := (mul_le_mul_iff_right₀ hl₀).mp (by nlinarith)
      linarith)
  have hye : ⟪e,y⟫_ℝ=l-D/2 := by
    change ⟪e,x-D • e⟫_ℝ=l-D/2
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    simp [D]
    ring
  have hyePos : l₀/2≤⟪e,y⟫_ℝ := by rw [hye]; linarith [hl.1]
  let z := fun t : ℝ => y+t • e
  have hnormSq : ∀ t : ℝ, ‖z t‖^2=‖y‖^2+2*t*⟪e,y⟫_ℝ+t^2 := by
    intro t
    dsimp [z]
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm y e,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    ring
  have hgeom : ∀ t ∈ Icc 0 D, R-h/2≤‖z t‖ ∧ ‖z t‖≤R ∧ l₀/2≤⟪e,z t⟫_ℝ := by
    intro t ht
    have h1 := hnormSq t
    have h2 := hnormSq D
    change ‖y+D • e‖^2= _ at h2
    rw [hxy,hx] at h2
    have ht' : 0≤t := ht.1
    have htD : t≤D := ht.2
    have hye0 : 0≤⟪e,y⟫_ℝ := by linarith
    have hLower : ‖y‖^2≤‖z t‖^2 := by nlinarith [mul_nonneg ht' hye0,sq_nonneg t]
    have hUpper : ‖z t‖^2≤R^2 := by
      have hA := mul_le_mul_of_nonneg_right htD hye0
      have hB : t^2≤D^2 := by nlinarith
      linarith
    have hCoord : ⟪e,z t⟫_ℝ=⟪e,y⟫_ℝ+t := by
      simp [z,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    exact ⟨by nlinarith [norm_nonneg (z t),norm_nonneg y],
      by nlinarith [norm_nonneg (z t),norm_nonneg y],
      by rw [hCoord]; linarith⟩
  have hc : ContinuousOn (u ∘ z) (Icc 0 D) := by
    intro t ht
    have hzt : ‖z t‖<1 := (hgeom t ht).2.1.trans_lt hR1
    have hzcont : ContinuousAt z t := by dsimp [z]; fun_prop
    exact ((hu _ hzt).continuousAt.comp hzcont).continuousWithinAt
  have hdpos : ∀ t ∈ interior (Icc 0 D), 0<deriv (u ∘ z) t := by
    intro t ht
    have ht' := interior_subset ht
    have hg := hgeom t ht'
    have hzt := hg.2.1.trans_lt hR1
    have hd : HasDerivAt z e t := by
      dsimp [z]
      simpa using ((hasDerivAt_id t).smul_const e).const_add y
    have hd' := ((hu _ hzt).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    exact hgrad _ hg.1 hg.2.1 hg.2.2
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 D) hc hdpos
  have hh' := hmono (left_mem_Icc.mpr hD.le) (right_mem_Icc.mpr hD.le) hD
  change u (y+(0:ℝ) • e)<u (y+D • e) at hh'
  simpa [hxy] using hh'

/-- This proves the literal conclusion RadialStrict from the remaining
    good-annulus lemma, with all original PDE/boundary definitions intact.
    It is intentionally not an assertion of Brezis.Statement yet. -/
theorem radialStrict_from_good_annuli {n : ℕ} (hn : 2≤n) (f : ℝ → ℝ) (u : E n → ℝ)
    (hf : ContDiff ℝ 1 f) (hu : LargeSolution f u)
    (hgood : GoodAnnulusCondition u) : RadialStrict u := by
  have hopen : IsOpen (unitBall n) := isOpen_ball
  have hU : ∀ x : E n, ‖x‖<1 → ContDiffAt ℝ 2 u x := by
    intro x hx
    apply hu.1.contDiffAt
    apply hopen.mem_nhds
    simpa [unitBall,mem_ball,dist_zero_right] using hx
  have hP : ∀ x : E n, ‖x‖<1 → (Δ u) x=f (u x) := by
    intro x hx
    have hm : x ∈ unitBall n := by simpa [unitBall,mem_ball,dist_zero_right] using hx
    have hs : UniqueDiffOn ℝ (unitBall n) := hopen.uniqueDiffOn
    have hh := hu.2.1 x hm
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs hm,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hU x hx) hm] at hh
    rwa [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hdim : 0<Module.finrank ℝ (E n) := by simpa [E] using (show 0<n by omega)
  have hgs := good_sphere_of_annulus u hU hgood
  refine ⟨?_,?_⟩
  · intro x hx y _ hxy
    exact radial_of_good_spheres f u hdim hf hU hP hgs x y
      (by simpa [unitBall,mem_ball,dist_zero_right] using hx) hxy
  · intro x hx hx0
    rw [fderivWithin_of_isOpen hopen hx]
    exact strict_radial_derivative_of_good_spheres f u hdim hf hU hP hgs x
      (by simpa [unitBall,mem_ball,dist_zero_right] using hx) hx0

end Brezis
