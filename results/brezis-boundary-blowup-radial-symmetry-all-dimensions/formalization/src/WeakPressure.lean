import MeanOscillation
import PseudoGradient

set_option maxHeartbeats 500000

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pressure_directional_no_speed_assumption (u : V→ℝ) (F : ℝ→ℝ)
    (v : ι→V) (x a : V) (f : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hF : HasDerivAt F f (u x)) :
    fderiv ℝ (solPressure u F v) x a=
    2*(∑ i,gradientCoordinate u v i x*fderiv ℝ (gradientCoordinate u v i) x a)-
      2*f*fderiv ℝ u x a := by
  let U := gradientCoordinate u v
  have hU : ∀ i, ContDiffAt ℝ 1 (U i) x := fun i=>gradientCoordinate_contDiffAt u v i x hu
  have h1 := (speedSq_contDiffAt U x hU).differentiableAt (by norm_num) |>.hasFDerivAt
  have h2 := (hF.comp_hasFDerivAt x (hu.differentiableAt (by norm_num)).hasFDerivAt).const_smul (2:ℝ)
  rw [show fderiv ℝ (solPressure u F v) x=
    fderiv ℝ (speedSq U) x-(2:ℝ) • (f • fderiv ℝ u x) from (h1.sub h2).fderiv]
  change fderiv ℝ (speedSq U) x a-2*(f*fderiv ℝ u x a)=_
  rw [speedSq_fderiv U x a hU]
  unfold U
  ring

/-- Weak pressure Laplacian at exactly C² solution regularity. Only the
    equation on the support of the C¹ test is used. The cancellation is
    the weak integrated Hessian mixed-minor identity, not an assumption
    of third derivatives or differentiability of the Laplacian. -/
theorem weak_pressure_laplacian (u ζ : V→ℝ) (F f : ℝ→ℝ)
    (v : OrthonormalBasis ι ℝ V) (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ x∈tsupport ζ,(Δ u) x=f (u x)) :
    (∫ x,∑ j,fderiv ℝ (solPressure u F v) x (v j)*fderiv ℝ ζ x (v j) ∂μ)=
    -(∫ x,2*ζ x*(Algebra.frob (actualHessian u v x)-(f (u x))^2) ∂μ) := by
  let U := gradientCoordinate u v
  let H := actualHessian u v
  let T := fun i : ι=>ζ*U i
  have hU : ∀ i, ContDiff ℝ 1 (U i) := fun i=>contDiff_iff_contDiffAt.mpr
    (fun x=>gradientCoordinate_contDiffAt u v i x hu.contDiffAt)
  have hUs : ∀ i, HasCompactSupport (U i) := fun i=>hus.fderiv_apply ℝ (v i)
  have hT : ∀ i, ContDiff ℝ 1 (T i) := fun i=>hζ.mul (hU i)
  have hTs : ∀ i,HasCompactSupport (T i) := fun i=>hζs.mul_right
  have hD : ∀ x i j,fderiv ℝ (T i) x (v j)=
      U i x*fderiv ℝ ζ x (v j)+ζ x*H x i j := by
    intro x i j
    have hh := ((hζ.differentiable (by norm_num) x).hasFDerivAt.mul
      ((hU i).differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [show fderiv ℝ (T i) x=ζ x • fderiv ℝ (U i) x+U i x • fderiv ℝ ζ x from hh]
    simp [H,actualHessian,jacobianComponents,U,smul_eq_mul]
    ring
  let A := fun i j x=>H x i j*(U i x*fderiv ℝ ζ x (v j)+ζ x*H x i j)
  let B := fun i j x=>H x j j*(U i x*fderiv ℝ ζ x (v i)+ζ x*H x i i)
  have hAB : ∀ i j,(∫ x,A i j x ∂μ)=∫ x,B i j x ∂μ := by
    intro i j
    have hh := integral_mixed_minor_C1 (μ:=μ) (U j) (T i) (v i) (v j) (hU j) (hT i) (hUs j) (hTs i)
    simp_rw [hD] at hh
    change (∫ x,H x j i*(U i x*fderiv ℝ ζ x (v j)+ζ x*H x i j) ∂μ)=_ at hh
    have hsym : ∀ x,H x j i=H x i j := fun x=>actualHessian_symmetric u v x hu.contDiffAt i j
    simp_rw [hsym] at hh
    exact hh
  have hA : ∀ i j, Integrable (A i j) μ := by
    intro i j
    have he : A i j=fun x=>H x i j*fderiv ℝ (T i) x (v j) := by funext x; simp [A,hD]
    rw [he]
    exact ((continuous_directional_deriv _ _ (hU i)).mul (continuous_directional_deriv _ _ (hT i))).integrable_of_hasCompactSupport
      ((hTs i).fderiv_apply ℝ (v j)).mul_left
  have hB : ∀ i j, Integrable (B i j) μ := by
    intro i j
    have he : B i j=fun x=>H x j j*fderiv ℝ (T i) x (v i) := by funext x; simp [B,hD]
    rw [he]
    exact ((continuous_directional_deriv _ _ (hU j)).mul (continuous_directional_deriv _ _ (hT i))).integrable_of_hasCompactSupport
      ((hTs i).fderiv_apply ℝ (v i)).mul_left
  have hsum : (∫ x,∑ i,∑ j,A i j x ∂μ)=∫ x,∑ i,∑ j,B i j x ∂μ := by
    have h1 : (∫ x,∑ i,∑ j,A i j x ∂μ)=∑ i,∫ x,∑ j,A i j x ∂μ :=
      integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hA i j))
    have h2 : (∫ x,∑ i,∑ j,B i j x ∂μ)=∑ i,∫ x,∑ j,B i j x ∂μ :=
      integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hB i j))
    rw [h1,h2]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j _=>hA i j),integral_finsetSum _ (fun j _=>hB i j)]
    exact Finset.sum_congr rfl (fun j _=>hAB i j)
  let L := fun x=>∑ j,fderiv ℝ (solPressure u F v) x (v j)*fderiv ℝ ζ x (v j)
  let S := fun x=>2*ζ x*(Algebra.frob (H x)-(f (u x))^2)
  have hp : ∀ x,L x+S x=2*((∑ i,∑ j,A i j x)-(∑ i,∑ j,B i j x)) := by
    intro x
    by_cases hx : x∈tsupport ζ
    · have htr : (∑ i,H x i i)=f (u x) := (actualHessian_trace u v x hu.contDiffAt).trans (hPDE x hx)
      have hLP : ∀ j,fderiv ℝ (solPressure u F v) x (v j)=
          2*(∑ i,U i x*H x i j)-2*f (u x)*U j x :=
        fun j=>pressure_directional_no_speed_assumption u F v x (v j) (f (u x)) hu.contDiffAt (hF _)
      have hAs : (∑ i,∑ j,A i j x)=
          (∑ j,(∑ i,U i x*H x i j)*fderiv ℝ ζ x (v j))+ζ x*Algebra.frob (H x) := by
        unfold A Algebra.frob
        simp_rw [mul_add,Finset.sum_add_distrib,←mul_assoc]
        have h1 : (∑ i,∑ j,H x i j*U i x*fderiv ℝ ζ x (v j))=
            ∑ j,(∑ i,U i x*H x i j)*fderiv ℝ ζ x (v j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        rw [h1]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hBs : (∑ i,∑ j,B i j x)=
          f (u x)*(∑ i,U i x*fderiv ℝ ζ x (v i))+ζ x*(f (u x))^2 := by
        unfold B
        simp_rw [←Finset.sum_mul,htr,mul_add,Finset.sum_add_distrib]
        rw [←Finset.mul_sum]
        congr 1
        rw [show (∑ i,f (u x)*(ζ x*H x i i))=(f (u x)*ζ x)*(∑ i,H x i i) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring,htr]
        ring
      unfold L S
      simp_rw [hLP,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
      rw [hAs,hBs]
      ring
    · have hz : ζ x=0 := Function.notMem_support.mp (fun h=>hx (subset_tsupport _ h))
      have hd : fderiv ℝ ζ x=0 := Function.notMem_support.mp (fun h=>hx ((tsupport_fderiv_subset ℝ) (subset_tsupport _ h)))
      simp [L,S,A,B,hz,hd]
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t=>(hF t).differentiableAt,by
      have hh : deriv F=f := funext (fun t=>(hF t).deriv)
      rw [hh]
      exact hf⟩
  have hPc : ContDiff ℝ 1 (solPressure u F v) := contDiff_iff_contDiffAt.mpr
    (fun x=>solPressure_contDiffAt u F v x hu.contDiffAt hFc.contDiffAt)
  have hLi : Integrable L μ := integrable_finsetSum _ (fun j _=>
    ((continuous_directional_deriv _ _ hPc).mul (continuous_directional_deriv _ _ hζ)).integrable_of_hasCompactSupport
      ((hζs.fderiv_apply ℝ (v j)).mul_left))
  have hHc : ∀ i j,Continuous (fun x=>H x i j) :=
    fun i j=>continuous_directional_deriv (U i) (v j) (hU i)
  have hfr : Continuous (fun x=>Algebra.frob (H x)) := by
    unfold Algebra.frob
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>(hHc i j).pow 2))
  have hSc : Continuous S := (continuous_const.mul hζ.continuous).mul
      (hfr.sub ((hf.comp hu.continuous).pow 2))
  have hSi : Integrable S μ := hSc.integrable_of_hasCompactSupport (hζs.mul_left.mul_right)
  have hAi : Integrable (fun x=>∑ i,∑ j,A i j x) μ :=
    integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hA i j))
  have hBi : Integrable (fun x=>∑ i,∑ j,B i j x) μ :=
    integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hB i j))
  have hz : (∫ x,L x+S x ∂μ)=0 := by
    simp_rw [hp]
    rw [integral_const_mul,integral_sub hAi hBi,hsum,sub_self,mul_zero]
  rw [integral_add hLi hSi] at hz
  change (∫ x,L x ∂μ)=-(∫ x,S x ∂μ)
  linarith

end Brezis
