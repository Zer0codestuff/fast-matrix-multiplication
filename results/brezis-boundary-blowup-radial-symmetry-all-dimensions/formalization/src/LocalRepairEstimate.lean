import DyadicRepairLimit

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Genuine localized mollifier repair in L², derived solely from the
    compact dyadic potential, weak C1 div/curl identity and weighted
    telescoping. The given continuous trimmed scalar fields agree with
    the div/curl on the radius-R buffer of D. -/
theorem local_mollifier_repair (m : ℕ) (R L B : ℝ)
    (hR : 0<R) (hL : 0≤L) (hB : 0≤B) (hm : Module.finrank ℝ V=m+1)
    (v : OrthonormalBasis ι ℝ V) (Z : ι → V → ℝ) (i : ι)
    (hZ : ∀ j, ContDiff ℝ 1 (Z j)) (hZs : ∀ j,HasCompactSupport (Z j))
    (hZb : ∀ x,|Z i x|≤B)
    (D : Set V) (hD : MeasurableSet D) (hDf : μ D<⊤)
    (F : Option ι → V → ℝ)
    (hF : ∀ j,Continuous (F j)) (hFs : ∀ j,HasCompactSupport (F j))
    (hDiv : ∀ x∈D,∀ y,‖x-y‖≤R→F none y=spatialDiv v Z y)
    (hCurl : ∀ x∈D,∀ y,‖x-y‖≤R→∀ j,F (some j) y=spatialCurl v Z i j y)
    (hbase : ∀ j,(∫ x,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=V) m
      (RadialKernel.spatialBumpMass μ)) x (v j)| ∂μ)≤L) :
    (∫ x in D,(Z i x-scalarConvolution (μ:=μ) (Z i)
      (mollifier (m+1) (RadialKernel.spatialBumpMass μ) R) x)^2 ∂μ)≤
      4*R^2*((Fintype.card (Option ι):ℝ)*L^2*(∑ j,∫ x,(F j x)^2 ∂μ)) := by
  let M := RadialKernel.spatialBumpMass μ
  have hM : 0<M := RadialKernel.spatialBumpMass_pos
  let r := fun j : ℕ=>R*(1/2:ℝ)^j
  have hr : ∀ j,0<r j := fun j=>by dsimp [r]; positivity
  have hrR : ∀ j,r j≤R := fun j=>by
    unfold r
    have hh : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hh hR.le
  let A := fun j=>scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M (r j))
  have hAc : ∀ j,Continuous (A j) := fun j=>scalarConvolution_continuous _ _ (hZ i).continuous
    (mollifier_continuous _ _ _) (hZs i) (mollifier_compact _ _ _ (hr j))
  have hAs : ∀ j,HasCompactSupport (A j) := fun j=>scalarConvolution_compact _ _
    (hZs i) (mollifier_compact _ _ _ (hr j))
  have hInt : ∀ j k,Integrable (fun x=>(A j x-A k x)^2) μ := fun j k=>
    (((hAc j).sub (hAc k)).pow 2).integrable_of_hasCompactSupport
      (by have hh : HasCompactSupport (A j-A k) := (hAs j).sub (hAs k)
          simp only [pow_two]
          change HasCompactSupport ((A j-A k)*(A j-A k))
          exact hh.mul_right)
  let C := (Fintype.card (Option ι):ℝ)*L^2*(∑ j,∫ x,(F j x)^2 ∂μ)
  have hC : 0≤C := by
    unfold C
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>integral_nonneg (fun x=>sq_nonneg _)))
  have hstep : ∀ j,(∫ x in D,(A (j+1) x-A j x)^2 ∂μ)≤(R*(1/2)^j)^2*C := by
    intro j
    have hh := local_dyadic_repair_step (μ:=μ) m M (r j) L hM (hr j) hL hm v Z i hZ hZs D hD F hF hFs
      (fun x hx y hy=>hDiv x hx y (hy.trans (hrR j)))
      (fun x hx y hy=>hCurl x hx y (hy.trans (hrR j))) hbase
    have hrnext : r (j+1)=r j/2 := by simp only [r,pow_succ]; ring
    change (∫ x in D,(A (j+1) x-A j x)^2 ∂μ)≤(r j)^2*C
    unfold A
    rw [hrnext]
    apply hh.trans_eq
    unfold C
    ring
  have htel : ∀ j,(∫ x in D,(A j x-A 0 x)^2 ∂μ)≤4*R^2*C :=
    fun j=>finite_L2_telescope (μ.restrict D) A R C hR hC
      (fun k=>(hInt k 0).integrableOn) (fun k=>(hInt (k+1) k).integrableOn) hstep j
  have hAz : ∀ j x,|A j x-Z i x|≤2*B := by
    intro j x
    unfold A
    rw [←hm]
    exact mollifier_difference_integral (μ:=μ) (Z i) (hZ i).continuous (r j) (hr j) x (2*B)
      (by positivity) (fun y _=>by
        calc
          _ ≤ |Z i y|+|Z i x| := abs_sub _ _
          _ ≤ _ := by linarith [hZb y,hZb x])
  have hbound : ∀ j x,‖(A j x-A 0 x)^2‖≤16*B^2 := by
    intro j x
    have he : A j x-A 0 x=(A j x-Z i x)-(A 0 x-Z i x) := by ring
    have hh : |A j x-A 0 x|≤4*B := by
      rw [he]
      exact (abs_sub _ _).trans (by linarith [hAz j x,hAz 0 x])
    rw [Real.norm_eq_abs,abs_pow,show 16*B^2=(4*B)^2 by ring]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  haveI : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hDf⟩
  have hlim : ∀ x,Tendsto (fun j=>A j x) atTop (𝓝 (Z i x)) := by
    intro x
    unfold A r
    rw [←hm]
    exact dyadic_mollifier_tendsto (μ:=μ) (Z i) (hZ i).continuous R hR x
  have hconv := tendsto_integral_of_dominated_convergence (μ:=μ.restrict D)
    (F:=fun j x=>(A j x-A 0 x)^2) (f:=fun x=>(Z i x-A 0 x)^2)
    (fun _=>16*B^2) (fun j=>(hInt j 0).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (integrable_const _) (fun j=>Filter.Eventually.of_forall (hbound j))
    (Filter.Eventually.of_forall (fun x=>((hlim x).sub tendsto_const_nhds).pow 2))
  have hfinal := le_of_tendsto hconv (Filter.Eventually.of_forall htel)
  change (∫ x in D,(Z i x-A 0 x)^2 ∂μ)≤4*R^2*C at hfinal
  have hzero : r 0=R := by simp [r]
  simpa only [A,hzero,M,C] using hfinal

end Brezis
