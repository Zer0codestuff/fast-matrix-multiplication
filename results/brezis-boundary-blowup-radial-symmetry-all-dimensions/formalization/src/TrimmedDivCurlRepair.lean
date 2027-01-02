import RelativeDivCurlBall

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem spatialDiv_continuous (v : ι→CoordSpace ι) (Z : ι→CoordSpace ι→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) : Continuous (spatialDiv v Z) := by
  unfold spatialDiv
  fun_prop

theorem spatialCurl_continuous (v : ι→CoordSpace ι) (Z : ι→CoordSpace ι→ℝ)
    (hZ : ∀ i,ContDiff ℝ 1 (Z i)) (i j : ι) : Continuous (spatialCurl v Z i j) := by
  unfold spatialCurl
  fun_prop

theorem divcurl_row_sq (v : ι→CoordSpace ι) (Z : ι→CoordSpace ι→ℝ)
    (x : CoordSpace ι) (i : ι) :
    (spatialDiv v Z x)^2+∑ j,(spatialCurl v Z i j x)^2≤2*localDivCurlSq v Z x := by
  let A := jacobianComponents v Z x
  have he : spatialDiv v Z x=Algebra.tr A := rfl
  have hc : ∀ j,spatialCurl v Z i j x=A i j-A j i := fun j=>rfl
  rw [he]
  simp_rw [hc]
  unfold localDivCurlSq Algebra.curlEnergy
  change (Algebra.tr A)^2+∑ j,(A i j-A j i)^2≤
    2*((Algebra.tr A)^2+(∑ i,∑ j,(A j i-A i j)^2)/2)
  have hh : (∑ j,(A i j-A j i)^2)≤∑ i,∑ j,(A j i-A i j)^2 := by
    have h := Finset.single_le_sum (f:=fun i=>∑ j,(A j i-A i j)^2)
      (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _)) (mem_univ i)
    have he : (∑ j,(A i j-A j i)^2)=∑ j,(A j i-A i j)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rwa [he]
  linarith [sq_nonneg (Algebra.tr A)]

/-- Repair each actual nested cutoff coordinate on the inner ball. The
    compact test sources are constructed by trimming the actual divergence
    and curl on a slightly larger ball. -/
theorem local_trimmed_divcurl_repair (m : ℕ) (r L : ℝ)
    (hr : 0<r) (hL : 0≤L) (hm : Module.finrank ℝ (CoordSpace ι)=m+1)
    (v : OrthonormalBasis ι ℝ (CoordSpace ι)) (Z : ι→CoordSpace ι→ℝ)
    (hZ : ∀ j,ContDiff ℝ 1 (Z j)) (hZs : ∀ j,HasCompactSupport (Z j))
    (x₀ : CoordSpace ι) (i : ι)
    (hbase : ∀ j,(∫ x : CoordSpace ι,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=CoordSpace ι) m
      (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι)))) x (v j)|)≤L) :
    (∫ x in closedBall x₀ (r/8),(Z i x-scalarConvolution (μ:=volume) (Z i)
      (mollifier (V:=CoordSpace ι) (m+1) (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))) (r/8)) x)^2)≤
      8*(r/8)^2*((Fintype.card (Option ι):ℝ)*L^2*(∫ x in closedBall x₀ (r/2),localDivCurlSq v Z x)) := by
  let R := r/8
  let S := closedBall x₀ (r/2)
  let D := closedBall x₀ R
  let χ := ballTrim (r/2) x₀
  let F₀ : Option ι→CoordSpace ι→ℝ := fun j=>match j with
    | none => spatialDiv v Z
    | some j => spatialCurl v Z i j
  let F := fun j x=>χ x*F₀ j x
  have hχc : Continuous χ := (ballTrim_C2 _ _).continuous
  have hχs : HasCompactSupport χ := ballTrim_compact _ (by positivity) _
  have hFc : ∀ j,Continuous (F j) := by
    intro j
    apply hχc.mul
    cases j
    · exact spatialDiv_continuous v Z hZ
    · exact spatialCurl_continuous v Z hZ _ _
  have hFs : ∀ j,HasCompactSupport (F j) := fun j=>hχs.mul_right
  have hF0 : ∀ x∈D,∀ y,‖x-y‖≤R→χ y=1 := by
    intro x hx y hy
    have hxd : ‖x-x₀‖≤R := by simpa [D,mem_closedBall,dist_eq_norm] using hx
    have h := norm_add_le (y-x) (x-x₀)
    rw [show (y-x)+(x-x₀)=y-x₀ by abel,norm_sub_rev y x] at h
    exact ballTrim_one (r/2) (by positivity) x₀ y (by dsimp [R] at *; linarith)
  have hDiv : ∀ x∈D,∀ y,‖x-y‖≤R→F none y=spatialDiv v Z y := by
    intro x hx y hy
    change χ y*spatialDiv v Z y=_
    rw [hF0 x hx y hy,one_mul]
  have hCurl : ∀ x∈D,∀ y,‖x-y‖≤R→∀ j,F (some j) y=spatialCurl v Z i j y := by
    intro x hx y hy j
    change χ y*spatialCurl v Z i j y=_
    rw [hF0 x hx y hy,one_mul]
  obtain ⟨B,hB⟩ := (hZs i).isCompact.bddAbove_image ((hZ i).continuous.abs.continuousOn)
  let B₀ := max B 0
  have hB₀ : 0≤B₀ := le_max_right _ _
  have hZb : ∀ x,|Z i x|≤B₀ := by
    intro x
    by_cases hx : x∈tsupport (Z i)
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp (fun h=>hx (subset_tsupport _ h)),abs_zero]
      exact hB₀
  have hDf : volume D<⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hh := local_mollifier_repair (μ:=volume) m R L B₀ (by dsimp [R]; positivity) hL hB₀ hm
    v Z i hZ hZs hZb D measurableSet_closedBall hDf F hFc hFs hDiv hCurl hbase
  have hFi : ∀ j,Integrable (fun x=>(F j x)^2) volume := fun j=>
    ((hFc j).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hFs j).mul_right)
  have hFzero : ∀ x∉S,∀ j,F j x=0 := by
    intro x hx j
    have h : r/2≤‖x-x₀‖ := le_of_lt (by simpa [S,mem_closedBall,dist_eq_norm,not_le] using hx)
    simp [F,χ,ballTrim_zero _ (by positivity) _ _ h]
  have hsum : (∑ j,∫ x,(F j x)^2)≤2*(∫ x in S,localDivCurlSq v Z x) := by
    have he : ∀ j,(∫ x,(F j x)^2)=∫ x in S,(F j x)^2 := by
      intro j
      rw [←integral_indicator measurableSet_closedBall]
      apply integral_congr_ae
      filter_upwards with x
      change (F j x)^2=S.indicator (fun x=>(F j x)^2) x
      by_cases hx : x∈S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,hFzero x hx j]; norm_num
    simp_rw [he]
    rw [←integral_finsetSum _ (fun j _=>(hFi j).integrableOn),←integral_const_mul]
    apply setIntegral_mono_on (integrable_finsetSum _ (fun j _=>(hFi j).integrableOn))
      (((localDivCurlSq_continuous v Z hZ).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).const_mul 2) measurableSet_closedBall
    intro x hx
    have hχ : χ x^2≤1 := (sq_le_sq₀ (ballTrim_bounds (r/2) x₀ x).1 zero_le_one).mpr
      (ballTrim_bounds (r/2) x₀ x).2 |>.trans_eq (one_pow 2)
    have hχn : 0≤χ x^2 := sq_nonneg _
    have hFbound : ∀ j,(F j x)^2≤(F₀ j x)^2 := by
      intro j
      change (χ x*F₀ j x)^2≤_
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hχ (sq_nonneg (F₀ j x))
    calc
      _ ≤ ∑ j,(F₀ j x)^2 := Finset.sum_le_sum (fun j _=>hFbound j)
      _ = (spatialDiv v Z x)^2+∑ j,(spatialCurl v Z i j x)^2 := by
        rw [Fintype.sum_option]
      _ ≤ _ := divcurl_row_sq v Z x i
  have hcoef : 0≤4*R^2*((Fintype.card (Option ι):ℝ)*L^2) := by positivity
  change (∫ x in D,(Z i x-scalarConvolution (μ:=volume) (Z i)
    (mollifier (V:=CoordSpace ι) (m+1) (RadialKernel.spatialBumpMass (volume : Measure (CoordSpace ι))) R) x)^2)≤_
  refine hh.trans ?_
  change 4*R^2*((Fintype.card (Option ι):ℝ)*L^2*(∑ j,∫ x,(F j x)^2))≤_
  have h := mul_le_mul_of_nonneg_left hsum hcoef
  calc
    _ ≤ 4*R^2*((Fintype.card (Option ι):ℝ)*L^2)*(2*(∫ x in S,localDivCurlSq v Z x)) := by simpa only [mul_assoc] using h
    _ = _ := by dsimp [R,S]; ring

end Brezis

