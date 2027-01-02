import LocalDyadicRepair

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem local_dyadic_repair_step (m : ℕ) (M R L : ℝ)
    (hM : 0<M) (hR : 0<R) (hL : 0≤L) (hm : Module.finrank ℝ V=m+1)
    (v : OrthonormalBasis ι ℝ V) (Z : ι → V → ℝ) (i : ι)
    (hZ : ∀ j, ContDiff ℝ 1 (Z j)) (hZs : ∀ j,HasCompactSupport (Z j))
    (D : Set V) (hD : MeasurableSet D)
    (F : Option ι → V → ℝ)
    (hF : ∀ j,Continuous (F j)) (hFs : ∀ j,HasCompactSupport (F j))
    (hDiv : ∀ x∈D,∀ y,‖x-y‖≤R→F none y=spatialDiv v Z y)
    (hCurl : ∀ x∈D,∀ y,‖x-y‖≤R→∀ j,F (some j) y=spatialCurl v Z i j y)
    (hbase : ∀ j,(∫ x,|fderiv ℝ (RadialKernel.baseRepairPotential (V:=V) m M) x (v j)| ∂μ)≤L) :
    (∫ x in D,(scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M (R/2)) x-
      scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M R) x)^2 ∂μ)≤
      (Fintype.card (Option ι):ℝ)*(R*L)^2*(∑ j,∫ x,(F j x)^2 ∂μ) := by
  let K : Option ι → V → ℝ := fun j=>repairGradient m M R (v (j.getD i))
  have hK : ∀ j,Continuous (K j) := fun j=>repairGradient_continuous m M R _ hM hR hm
  have hKs : ∀ j,HasCompactSupport (K j) := fun j=>repairGradient_compact m M R _ hM hR hm
  have hK1 : ∀ j,(∫ x,|K j x| ∂μ)≤R*L := by
    intro j
    rw [show K j=repairGradient m M R (v (j.getD i)) by rfl,repairGradient_L1 m M R _ hM hR hm]
    exact mul_le_mul_of_nonneg_left (hbase (j.getD i)) hR.le
  let g := fun j=>scalarConvolution (μ:=μ) (F j) (K j)
  have hg : ∀ j,Continuous (g j) := fun j=>scalarConvolution_continuous _ _ (hF j) (hK j) (hFs j) (hKs j)
  have hgs : ∀ j,HasCompactSupport (g j) := fun j=>scalarConvolution_compact _ _ (hFs j) (hKs j)
  have hsumc : Continuous (fun x=>∑ j,g j x) := continuous_finsetSum _ (fun j _=>hg j)
  have hsums : HasCompactSupport (fun x=>∑ j,g j x) := by
    have H : ∀ s : Finset (Option ι),HasCompactSupport (fun x=>∑ j∈s,g j x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change HasCompactSupport (0:V→ℝ)
        exact HasCompactSupport.zero
      | @insert j s hj h =>
        simp only [Finset.sum_insert hj]
        change HasCompactSupport (g j+fun x=>∑ j∈s,g j x)
        exact (hgs j).add h
    exact H univ
  have hi : Integrable (fun x=>(∑ j,g j x)^2) μ :=
    (hsumc.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hsums.mul_right)
  have he : ∀ x∈D,
      scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M (R/2)) x-
      scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M R) x=-(∑ j,g j x) := by
    intro x hx
    let ψR := scalePotential (m+1) R (RadialKernel.baseRepairPotential (V:=V) m M)
    let test := fun y : V=>ψR (y-x)
    have h := dyadic_divcurl_repair (μ:=μ) m M R hM hR hm v Z hZ i x
    have hder : ∀ y j,fderiv ℝ test y (v j)=repairGradient m M R (v j) (x-y) := by
      intro y j
      have hh := fderiv_comp_add_right (𝕜:=ℝ) (f:=ψR) (x:=y) (-x)
      change fderiv ℝ (fun y=>ψR (y+-x)) y= fderiv ℝ ψR (y+-x) at hh
      unfold test repairGradient
      rw [show (fun y=>ψR (y-x))=(fun y=>ψR (y+-x)) by simp only [sub_eq_add_neg],hh]
      congr 2
      abel
    have hI : ∀ T>0,Integrable (fun y=>Z i y*mollifier (m+1) M T (x-y)) μ := by
      intro T hT
      exact ((hZ i).continuous.mul ((mollifier_continuous (V:=V) (m+1) M T).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (hZs i).mul_right
    have hleft : scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M (R/2)) x-
      scalarConvolution (μ:=μ) (Z i) (mollifier (m+1) M R) x =
      ∫ y,Z i y*(RadialKernel.scaledBump (m+1) M (R/2) ‖y-x‖-
        RadialKernel.scaledBump (m+1) M R ‖y-x‖) ∂μ := by
      unfold scalarConvolution
      rw [←integral_sub (hI (R/2) (by positivity)) (hI R hR)]
      apply integral_congr_ae
      filter_upwards with y
      simp only [mollifier,←mul_sub,norm_sub_rev x y]
    rw [hleft,h]
    have hpoint : ∀ y,spatialDiv v Z y*fderiv ℝ test y (v i)+
        ∑ j,spatialCurl v Z i j y*fderiv ℝ test y (v j) =
        ∑ j,F j y*K j (x-y) := by
      intro y
      simp only [Fintype.sum_option,K,Option.getD_none,Option.getD_some,hder]
      by_cases hy : ‖x-y‖≤R
      · rw [hDiv x hx y hy]
        simp_rw [hCurl x hx y hy]
      · have hz : ∀ a : V,repairGradient m M R a (x-y)=0 :=
          fun a=>repairGradient_zero m M R a (x-y) hM hR hm (lt_of_not_ge hy)
        simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]
    have hIK : ∀ j, Integrable (fun y=>F j y*K j (x-y)) μ := fun j=>
      ((hF j).mul ((hK j).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (hFs j).mul_right
    change -(∫ y,spatialDiv v Z y*fderiv ℝ test y (v i)+
        ∑ j,spatialCurl v Z i j y*fderiv ℝ test y (v j) ∂μ)=_
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun j _=>hIK j)]
    rfl
  calc
    _ = ∫ x in D,(∑ j,g j x)^2 ∂μ := by
      apply setIntegral_congr_fun hD
      intro x hx
      dsimp only
      rw [he x hx,neg_sq]
    _ ≤ ∫ x,(∑ j,g j x)^2 ∂μ :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall (fun x=>sq_nonneg _))
    _ ≤ _ := finite_convolution_sq_bound F K (R*L) (mul_nonneg hR.le hL) hF hK hFs hKs hK1

end Brezis
