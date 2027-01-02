import ActualAffineAnnulusValues

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def annulusRescale (u : V→ℝ) (x₀ : V) (P h : ℝ) (z : V) : ℝ :=
  (u (h • z+x₀)-u x₀)/(P*h)

noncomputable def annulusPrimitive (F : ℝ→ℝ) (b P h ℓ t : ℝ) : ℝ :=
  (F (b+P*h*t)-F ℓ)/P^2

noncomputable def annulusReaction (f : ℝ→ℝ) (b P h t : ℝ) : ℝ :=
  h/P*f (b+P*h*t)

theorem annulusPrimitive_deriv (F f : ℝ→ℝ) (b P h ℓ t : ℝ) (hp : 0<P)
    (hF : ∀ t,HasDerivAt F (f t) t) :
    HasDerivAt (annulusPrimitive F b P h ℓ) (annulusReaction f b P h t) t := by
  have hd := ((hF (b+P*h*t)).comp t (((hasDerivAt_id t).const_mul (P*h)).const_add b)).sub_const (F ℓ)
  have he := hd.div_const (P^2)
  convert he using 1
  · rfl
  · dsimp [annulusReaction]
    field_simp [hp.ne']

theorem annulusRescale_eq (u : V→ℝ) (x₀ z : V) (P h : ℝ) :
    annulusRescale u x₀ P h z=normalizedDilation u x₀ h z/P := by
  unfold annulusRescale normalizedDilation
  rw [div_div,mul_comm h P]

theorem annulusRescale_fderiv (u : V→ℝ) (x₀ : V) (P h : ℝ) (hh : 0<h)
    (z : V) (hu : ContDiffAt ℝ 2 u (h • z+x₀)) :
    fderiv ℝ (annulusRescale u x₀ P h) z=P⁻¹ • fderiv ℝ u (h • z+x₀) := by
  have hD := (normalizedDilation_C2 u x₀ h z hu).differentiableAt (by norm_num)
  have hd := hD.hasFDerivAt.const_smul P⁻¹
  have heq : annulusRescale u x₀ P h=P⁻¹ • normalizedDilation u x₀ h := by
    funext z
    rw [annulusRescale_eq]
    change _=P⁻¹*normalizedDilation u x₀ h z
    ring
  rw [heq,hd.fderiv,normalizedDilation_fderiv u x₀ h hh z (hu.differentiableAt (by norm_num))]

theorem annulusRescale_gradient (u : V→ℝ) (x₀ : V) (P h : ℝ) (hh : 0<h)
    (z : V) (hu : ContDiffAt ℝ 2 u (h • z+x₀)) :
    gradient (annulusRescale u x₀ P h) z=P⁻¹ • gradient u (h • z+x₀) := by
  unfold gradient
  rw [annulusRescale_fderiv u x₀ P h hh z hu,map_smul]

theorem annulusRescale_semilinear (u : V→ℝ) (f : ℝ→ℝ) (x₀ : V) (P h : ℝ)
    (hp : 0<P) (hh : 0<h) (z : V)
    (hu : ContDiffAt ℝ 2 u (h • z+x₀))
    (hΔ : (Δ u) (h • z+x₀)=f (u (h • z+x₀))) :
    ContDiffAt ℝ 2 (annulusRescale u x₀ P h) z ∧
      (Δ (annulusRescale u x₀ P h)) z=
       annulusReaction f (u x₀) P h (annulusRescale u x₀ P h z) := by
  have heq : annulusRescale u x₀ P h=P⁻¹ • normalizedDilation u x₀ h := by
    funext z
    rw [annulusRescale_eq]
    change _=P⁻¹*normalizedDilation u x₀ h z
    ring
  have hC := normalizedDilation_C2 u x₀ h z hu
  refine ⟨heq ▸ hC.const_smul P⁻¹,?_⟩
  rw [heq,InnerProductSpace.laplacian_smul P⁻¹ hC,
    normalizedDilation_laplacian u x₀ h hh z hu,hΔ]
  rw [←heq]
  change P⁻¹*(h*f (u (h • z+x₀)))=
    h/P*f (u x₀+P*h*annulusRescale u x₀ P h z)
  have he : u x₀+P*h*annulusRescale u x₀ P h z=u (h • z+x₀) := by
    unfold annulusRescale
    field_simp [hp.ne',hh.ne']
    ring
  rw [he]
  ring

end Brezis
