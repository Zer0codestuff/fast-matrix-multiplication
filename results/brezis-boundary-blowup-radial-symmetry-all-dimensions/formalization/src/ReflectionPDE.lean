import Reflection
import AnnularBarrier

open Filter Set
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear map underlying the actual central reflection. -/
noncomputable def centralRefLinear (e : E) : E →ₗ[ℝ] E where
  toFun := reflect e 0
  map_add' x y := by
    simp [reflect,inner_add_right]
    module
  map_smul' c x := by
    simp [reflect,real_inner_smul_right]
    module

theorem centralRef_involutive (e : E) (he : ‖e‖=1) :
    Function.Involutive (reflect e 0) := by
  intro x
  unfold reflect
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  simp
  module

noncomputable def centralRefIso (e : E) (he : ‖e‖=1) : E ≃ₗᵢ[ℝ] E :=
  { LinearEquiv.ofInvolutive (centralRefLinear e) (centralRef_involutive e he) with
    norm_map' := fun x => central_reflect_norm e x he }

/-- Trace of the Hessian is invariant under a linear isometry.  The identity
    is proved directly using the actual mapped orthonormal basis. -/
theorem laplacian_comp_linearIsometryEquiv (g : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) :
    (Δ (u ∘ g)) x = (Δ u) (g x) := by
  let C := g.toContinuousLinearEquiv
  have hh : iteratedFDeriv ℝ 2 (u ∘ g) x =
      (iteratedFDeriv ℝ 2 u (g x)).compContinuousLinearMap
        (fun _ => C.toContinuousLinearMap) := by
    change iteratedFDeriv ℝ 2 (u ∘ C) x = (iteratedFDeriv ℝ 2 u (C x)).compContinuousLinearMap (fun _ => C.toContinuousLinearMap)
    simpa only [Set.preimage_univ,iteratedFDerivWithin_univ] using
      C.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (Set.mem_univ (C x)) 2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ ((stdOrthonormalBasis ℝ E).map g)]
  simp only [hh,ContinuousMultilinearMap.compContinuousLinearMap_apply,OrthonormalBasis.map_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  fin_cases j <;> rfl

theorem reflect_eq_affine (e : E) (he : ‖e‖=1) (l : ℝ) (x : E) :
    reflect e l x = centralRefIso e he x + (2*l) • e := by
  change reflect e l x = reflect e 0 x + (2*l) • e
  unfold reflect
  module

theorem reflect_continuous (e : E) : Continuous (fun p : ℝ × E => reflect e p.1 p.2) := by
  unfold reflect
  fun_prop

theorem reflect_smooth (e : E) (l : ℝ) (x : E) :
    ContDiffAt ℝ 2 (reflect e l) x := by
  change ContDiffAt ℝ 2 (fun y : E => y-(2*((innerSL ℝ e) y-l)) • e) x
  fun_prop

/-- The actual affine reflection preserves the Laplacian. -/
theorem laplacian_reflect (e : E) (he : ‖e‖=1) (l : ℝ) (u : E → ℝ) (x : E) :
    (Δ (u ∘ reflect e l)) x = (Δ u) (reflect e l x) := by
  let g := centralRefIso e he
  let a := (2*l) • e
  have h : u ∘ reflect e l = (fun y => u (y+a)) ∘ g := by
    funext y
    simp only [Function.comp_apply,reflect_eq_affine e he l y]
    rfl
  rw [h,laplacian_comp_linearIsometryEquiv,reflect_eq_affine e he l x]
  exact InnerProductSpace.laplacian_comp_add_const (f:=u) (x:=g x) (k:=a)

/-- Reflection of a positive cap stays inside the same ball. -/
theorem reflect_norm_le (e : E) (he : ‖e‖=1) (l : ℝ) (hl : 0 ≤ l) (x : E)
    (hx : l ≤ ⟪e,x⟫_ℝ) : ‖reflect e l x‖ ≤ ‖x‖ := by
  have h := reflection_radial_gap e x l he
  have hnon := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hl) (sub_nonneg.mpr hx)
  nlinarith [norm_nonneg x,norm_nonneg (reflect e l x)]

theorem reflect_plane_fixed (e : E) (l : ℝ) (x : E) (hx : ⟪e,x⟫_ℝ=l) :
    reflect e l x=x := by simp [reflect,hx]

end Brezis
