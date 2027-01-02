import HarmonicLiouville

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Every entire globally Lipschitz classical harmonic scalar field has
    constant actual first derivative. Translate it and apply the bounded
    harmonic result to each scalar difference, not a spectral argument. -/
theorem lipschitz_harmonic_constant_fderiv (h : V→ℝ) (hh : ContDiff ℝ 2 h)
    (hΔ : ∀ x,(Δ h) x=0) (hN : 0<Module.finrank ℝ V)
    (B : ℝ) (hB : 0≤B) (hb : ∀ x y,|h x-h y|≤B*‖x-y‖) :
    ∀ x,fderiv ℝ h x=fderiv ℝ h 0 := by
  intro x
  let w := fun z=>h (z+x)-h z
  have hp : ContDiff ℝ 2 (fun z=>h (z+x)) := hh.comp (contDiff_id.add contDiff_const)
  have hw : ContDiff ℝ 2 w := hp.sub hh
  have hwΔ : ∀ z,(Δ w) z=0 := by
    intro z
    have he := hp.contDiffAt (x:=z) |>.laplacian_sub (hh.contDiffAt (x:=z))
    change (Δ w) z=(Δ (fun y=>h (y+x))) z-(Δ h) z at he
    rw [he,InnerProductSpace.laplacian_comp_add_const,hΔ,hΔ,sub_self]
  have hwB : ∀ z,|w z|≤B*‖x‖ := by
    intro z
    have hh := hb (z+x) z
    rw [show z+x-z=x by abel] at hh
    exact hh
  ext a
  have hz := bounded_harmonic_fderiv_zero w hw hwΔ hN (B*‖x‖) (by positivity) hwB 0 a
  have hd : fderiv ℝ (fun z=>h (z+x)) (0:V)=fderiv ℝ h x := by
    have h1 : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt h (fderiv ℝ h x) ((0:V)+x) := by simpa using h1
    have h3 := h2.comp (0:V) ((hasFDerivAt_id (0:V)).add_const x)
    have h4 : HasFDerivAt (fun z=>h (z+x)) (fderiv ℝ h x) (0:V) := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using h3
    exact h4.fderiv
  have he : fderiv ℝ w (0:V)=fderiv ℝ (fun z=>h (z+x)) 0-fderiv ℝ h 0 :=
    (hp.differentiable (by norm_num) 0).hasFDerivAt.sub ((hh.differentiable (by norm_num) 0).hasFDerivAt) |>.fderiv
  rw [he,hd] at hz
  change fderiv ℝ h x a-fderiv ℝ h 0 a=0 at hz
  linarith

theorem lipschitz_harmonic_affine (h : V→ℝ) (hh : ContDiff ℝ 2 h)
    (hΔ : ∀ x,(Δ h) x=0) (hN : 0<Module.finrank ℝ V)
    (B : ℝ) (hB : 0≤B) (hb : ∀ x y,|h x-h y|≤B*‖x-y‖) :
    ∀ x,h x=h 0+fderiv ℝ h 0 x := by
  let g := fun x=>h 0+fderiv ℝ h 0 x
  have hg : ∀ x,HasFDerivAt g (fderiv ℝ h 0) x := by
    intro x
    exact ((fderiv ℝ h 0).hasFDerivAt).const_add (h 0)
  have he := eq_of_fderiv_eq (hh.differentiable (by norm_num))
    (fun x=>(hg x).differentiableAt)
    (fun x=>by rw [(hg x).fderiv,lipschitz_harmonic_constant_fderiv h hh hΔ hN B hB hb x])
    0 (by simp [g])
  intro x
  exact congrFun he x

end Brezis
