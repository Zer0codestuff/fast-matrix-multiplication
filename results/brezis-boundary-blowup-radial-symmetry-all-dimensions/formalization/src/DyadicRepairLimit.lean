import LocalRepairStep

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mollifier_translate_mass (R : ℝ) (hR : 0<R) (x : V) :
    ∫ y,mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) R (x-y) ∂μ=1 := by
  let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) R
  have hn := integral_neg_eq_self (μ:=μ) (fun y=>K (x+y))
  have ha := integral_add_left_eq_self (μ:=μ) K x
  change (∫ y,K (x-y) ∂μ)=1
  rw [show (fun y=>K (x-y))=(fun y=>K (x+-y)) by simp only [sub_eq_add_neg],hn,ha]
  exact RadialKernel.scaledBump_spatial_normalized R hR

theorem mollifier_difference_integral (F : V→ℝ) (hF : Continuous F)
    (R : ℝ) (hR : 0<R) (x : V) (B : ℝ) (hB : 0≤B)
    (hlocal : ∀ y,‖x-y‖≤R→|F y-F x|≤B) :
    |scalarConvolution (μ:=μ) F
      (mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) R) x-F x|≤B := by
  let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) R
  let k := fun y : V=>K (x-y)
  have hc : Continuous k := (mollifier_continuous _ _ _).comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport k := by
    let H : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
    have he : k=K ∘ H := by funext y; simp [k,H,sub_eq_add_neg]
    rw [he]
    exact (mollifier_compact _ _ _ hR).comp_homeomorph H
  have hki : Integrable k μ := hc.integrable_of_hasCompactSupport hs
  have hm : (∫ y,k y ∂μ)=1 := mollifier_translate_mass R hR x
  have hkn : ∀ y,0≤k y := fun y=>RadialKernel.scaledBump_nonneg _ _ _ _ RadialKernel.spatialBumpMass_pos hR
  have hfi : Integrable (fun y=>F y*k y) μ := (hF.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have he : scalarConvolution (μ:=μ) F K x-F x=∫ y,(F y-F x)*k y ∂μ := by
    unfold scalarConvolution
    simp_rw [sub_mul]
    rw [integral_sub hfi (hki.const_mul _),integral_const_mul,hm,mul_one]
  change |scalarConvolution (μ:=μ) F K x-F x|≤B
  rw [he]
  have hh := norm_integral_le_integral_norm (μ:=μ) (fun y=>(F y-F x)*k y)
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hkn _)] at hh
  apply hh.trans
  have hi : Integrable (fun y=>|F y-F x| * k y) μ := ((hF.sub continuous_const).abs.mul hc).integrable_of_hasCompactSupport hs.mul_left
  calc
    _ ≤ ∫ y,B*k y ∂μ := integral_mono hi (hki.const_mul B) (fun y=>by
      by_cases hy : ‖x-y‖≤R
      · exact mul_le_mul_of_nonneg_right (hlocal y hy) (hkn y)
      · have hk : k y=0 := RadialKernel.scaledBump_zero _ _ _ _ hR (le_of_not_ge hy)
        rw [hk,mul_zero,mul_zero])
    _ = _ := by rw [integral_const_mul,hm,mul_one]

/-- Ordinary normalized compact mollifications tend pointwise to a
    continuous scalar field, proved directly by the support and mass. -/
theorem dyadic_mollifier_tendsto (F : V→ℝ) (hF : Continuous F) (R : ℝ)
    (hR : 0<R) (x : V) :
    Tendsto (fun n : ℕ=>scalarConvolution (μ:=μ) F
      (mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) (R*(1/2)^n)) x)
      atTop (𝓝 (F x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hloc⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε/2) (by positivity)
  have ht : Tendsto (fun n : ℕ=>R*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  have hev : ∀ᶠ n in atTop,R*(1/2:ℝ)^n<δ := ht (Iio_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨N,?_⟩
  intro n hn
  have h := mollifier_difference_integral (μ:=μ) F hF (R*(1/2)^n) (by positivity) x (ε/2) (by positivity) (fun y hy=>by
    apply (show |F y-F x|<ε/2 from ?_).le
    rw [←Real.dist_eq]
    exact hloc (by rw [dist_comm,dist_eq_norm]; exact hy.trans_lt (hN n hn)))
  rw [Real.dist_eq]
  exact h.trans_lt (by linarith)

/-- A finite weighted Cauchy telescope, valid with the actual restricted
    measure and pointwise differences. -/
theorem finite_L2_telescope (ν : Measure V) (A : ℕ→V→ℝ) (R C : ℝ)
    (hR : 0<R) (hC : 0≤C)
    (hI : ∀ n,Integrable (fun x=>(A n x-A 0 x)^2) ν)
    (hstepI : ∀ n,Integrable (fun x=>(A (n+1) x-A n x)^2) ν)
    (hstep : ∀ n,(∫ x,(A (n+1) x-A n x)^2 ∂ν)≤(R*(1/2)^n)^2*C) (k : ℕ) :
    (∫ x,(A k x-A 0 x)^2 ∂ν)≤4*R^2*C := by
  by_cases hk : k=0
  · subst k; simp; positivity
  let r := fun n : ℕ=>R*(1/2:ℝ)^n
  have hr : ∀ n,0<r n := fun n=>by dsimp [r]; positivity
  have hsum : (∑ j∈range k,r j)≤2*R := by
    unfold r
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le k) hR.le).trans_eq (mul_comm _ _)
  have hsumpos : 0<(∑ j∈range k,r j) :=
    Finset.sum_pos (fun j _=>hr j) ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)⟩
  let q := fun j x=>(A (j+1) x-A j x)^2/r j
  have hq : ∀ j,Integrable (q j) ν := fun j=>(hstepI j).div_const _
  have hp : ∀ x,(A k x-A 0 x)^2≤2*R*(∑ j∈range k,q j x) := by
    intro x
    have hs := Finset.sq_sum_div_le_sum_sq_div (range k)
      (fun j=>A (j+1) x-A j x) (g:=r) (fun j _=>hr j)
    have ht : ∀ l : ℕ,(∑ j∈range l,(A (j+1) x-A j x))=A l x-A 0 x := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        rw [sum_range_succ,ih]
        ring
    rw [ht k] at hs
    have hh := (div_le_iff₀ hsumpos).mp hs
    have hnon : 0≤(∑ j∈range k,q j x) := Finset.sum_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hr j).le)
    exact hh.trans (by
      rw [mul_comm (2*R)]
      exact mul_le_mul_of_nonneg_left hsum hnon)
  have hqint : ∀ j,(∫ x,q j x ∂ν)≤r j*C := by
    intro j
    unfold q
    rw [integral_div]
    apply (div_le_iff₀ (hr j)).mpr
    have hh := hstep j
    change (∫ x,(A (j+1) x-A j x)^2 ∂ν)≤(r j)^2*C at hh
    exact hh.trans_eq (by ring)
  calc
    _ ≤ ∫ x,2*R*(∑ j∈range k,q j x) ∂ν :=
      integral_mono (hI k) ((integrable_finsetSum _ (fun j _=>hq j)).const_mul _) hp
    _ = 2*R*(∑ j∈range k,∫ x,q j x ∂ν) := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _=>hq j)]
    _ ≤ 2*R*((∑ j∈range k,r j)*C) := by
      rw [Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _=>hqint j)) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsum hC,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hC) (by positivity : 0≤2*R)]

end Brezis
