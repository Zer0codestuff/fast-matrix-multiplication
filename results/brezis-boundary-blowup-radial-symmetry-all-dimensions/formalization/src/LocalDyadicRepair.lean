import DivCurlRepair
import ConvolutionL2

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_convolution_sq_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F K : κ → V → ℝ) (L : ℝ) (hL : 0≤L)
    (hF : ∀ j,Continuous (F j)) (hK : ∀ j,Continuous (K j))
    (hFs : ∀ j,HasCompactSupport (F j)) (hKs : ∀ j,HasCompactSupport (K j))
    (hL1 : ∀ j,(∫ x,|K j x| ∂μ)≤L) :
    (∫ x,(∑ j,scalarConvolution (μ:=μ) (F j) (K j) x)^2 ∂μ)≤
      (Fintype.card κ : ℝ)*L^2*(∑ j,∫ x,(F j x)^2 ∂μ) := by
  let g := fun j=>scalarConvolution (μ:=μ) (F j) (K j)
  have hc : ∀ j,Continuous (g j) := fun j=>scalarConvolution_continuous _ _ (hF j) (hK j) (hFs j) (hKs j)
  have hs : ∀ j,HasCompactSupport (g j) := fun j=>scalarConvolution_compact _ _ (hFs j) (hKs j)
  have hgi : ∀ j, Integrable (fun x=>(g j x)^2) μ := fun j=>
    ((hc j).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hs j).mul_right)
  have hsumc : Continuous (fun x=>∑ j,g j x) := continuous_finsetSum _ (fun j _=>hc j)
  have hsums : HasCompactSupport (fun x=>∑ j,g j x) := by
    have H : ∀ s : Finset κ,HasCompactSupport (fun x=>∑ j ∈ s,g j x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change HasCompactSupport (0:V→ℝ)
        exact HasCompactSupport.zero
      | @insert j s hj h =>
        simp only [Finset.sum_insert hj]
        change HasCompactSupport (g j + fun x=>∑ j ∈ s,g j x)
        exact (hs j).add h
    exact H univ
  have hsi : Integrable (fun x=>(∑ j,g j x)^2) μ :=
    (hsumc.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hsums.mul_right)
  have hp : ∀ x,(∑ j,g j x)^2≤(Fintype.card κ : ℝ)*(∑ j,(g j x)^2) := by
    intro x
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
      (fun _=> (1:ℝ)) (fun j=>g j x)
    simpa using hh
  have hh : ∀ j,(∫ x,(g j x)^2 ∂μ)≤L^2*(∫ x,(F j x)^2 ∂μ) := by
    intro j
    apply (scalarConvolution_L2 (F j) (K j) (hF j) (hK j) (hFs j) (hKs j)).trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun x=>sq_nonneg _))
    exact (sq_le_sq₀ (integral_nonneg (fun x=>abs_nonneg _)) hL).mpr (hL1 j)
  calc
    _ ≤ ∫ x,(Fintype.card κ : ℝ)*(∑ j,(g j x)^2) ∂μ := integral_mono hsi
      ((integrable_finsetSum _ (fun j _=>hgi j)).const_mul _) hp
    _ = (Fintype.card κ : ℝ)*(∑ j,∫ x,(g j x)^2 ∂μ) := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _=>hgi j)]
    _ ≤ _ := by
      have hsum : (∑ j,∫ x,(g j x)^2 ∂μ)≤L^2*(∑ j,∫ x,(F j x)^2 ∂μ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _=>hh j)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

noncomputable def mollifier (N : ℕ) (M R : ℝ) (x : V) : ℝ :=
  RadialKernel.scaledBump N M R ‖x‖

theorem mollifier_continuous (N : ℕ) (M R : ℝ) :
    Continuous (mollifier (V:=V) N M R) :=
  (RadialKernel.scaledBump_continuous _ _ _).comp continuous_norm

theorem mollifier_compact (N : ℕ) (M R : ℝ) (hR : 0<R) :
    HasCompactSupport (mollifier (V:=V) N M R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hx (RadialKernel.scaledBump_zero N M R ‖x‖ hR (le_of_not_ge hn))

noncomputable def repairGradient (m : ℕ) (M R : ℝ) (a : V) (x : V) : ℝ :=
  fderiv ℝ (scalePotential (m+1) R (RadialKernel.baseRepairPotential (V:=V) m M)) (-x) a

theorem repairGradient_continuous (m : ℕ) (M R : ℝ) (a : V) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) : Continuous (repairGradient (V:=V) m M R a) := by
  have h := RadialKernel.dyadicRepairPotential_actual (V:=V) m M R hM hR hm
  exact ((directional_deriv_C1 _ h.1 a).continuous).comp continuous_neg

theorem repairGradient_compact (m : ℕ) (M R : ℝ) (a : V) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) : HasCompactSupport (repairGradient (V:=V) m M R a) := by
  have h := RadialKernel.dyadicRepairPotential_actual (V:=V) m M R hM hR hm
  exact (h.2.1.fderiv_apply ℝ a).comp_homeomorph (Homeomorph.neg V)

theorem repairGradient_zero (m : ℕ) (M R : ℝ) (a x : V) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) (hx : R<‖x‖) : repairGradient m M R a x=0 := by
  let ψ := RadialKernel.baseRepairPotential (V:=V) m M
  let P := scalePotential (m+1) R ψ
  have he : ∀ y : V,R≤‖y‖→P y=0 := by
    intro y hy
    have hh : 1≤‖R⁻¹ • y‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
      exact (le_div_iff₀ hR).mpr (by simpa using hy)
    have hz : ψ (R⁻¹ • y)=0 := RadialKernel.profile_zero_after_support m
      (RadialKernel.repairSource m M (1/2) 1)
      (RadialKernel.repairSource_continuous m M (1/2) 1) 1 1 ‖R⁻¹ • y‖ le_rfl hh
      (RadialKernel.repairSource_zero_mass m M (1/2) 1 hM (by norm_num) zero_lt_one (by norm_num))
      (fun s hs=>RadialKernel.repairSource_zero_after m M (1/2) 1 s (by norm_num) zero_lt_one (by norm_num) hs)
    simp [P,scalePotential,hz]
  have hloc : P =ᶠ[𝓝 (-x)] fun _=>0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds (by simpa using hx : R<‖-x‖))] with y hy
    exact he y hy.le
  change fderiv ℝ P (-x) a=0
  rw [hloc.fderiv_eq]
  simp

theorem repairGradient_L1 (m : ℕ) (M R : ℝ) (a : V) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) :
    (∫ x,|repairGradient (V:=V) m M R a x| ∂μ)=
    R*(∫ x,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=V) m M) x a| ∂μ) := by
  have hb := RadialKernel.repairPotential_actual (V:=V) m M (1/2) 1 hM (by norm_num)
    zero_lt_one (by norm_num) hm
  unfold repairGradient
  rw [integral_neg_eq_self (μ:=μ) (fun x : V=>|fderiv ℝ (scalePotential (m+1) R (RadialKernel.baseRepairPotential (V:=V) m M)) x a|)]
  simpa only [hm] using scalePotential_deriv_L1 (μ:=μ) R (RadialKernel.baseRepairPotential m M) a hb.1 hR

end Brezis
