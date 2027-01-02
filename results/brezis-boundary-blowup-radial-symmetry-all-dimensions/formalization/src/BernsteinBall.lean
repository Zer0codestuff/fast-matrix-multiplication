import BernsteinCutoffAlgebra
import AnnularBarrier

set_option maxHeartbeats 400000
open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def ballCutoff (x₀ : V) (R : ℝ) (x : V) : ℝ :=
  R^2+annularArg x₀ 1 x

theorem ballCutoff_value (x₀ : V) (R : ℝ) (x : V) :
    ballCutoff x₀ R x=R^2-‖x-x₀‖^2 := by simp [ballCutoff,annularArg,sub_eq_add_neg]

theorem ballCutoff_contDiffAt (x₀ : V) (R : ℝ) (x : V) :
    ContDiffAt ℝ 2 (ballCutoff x₀ R) x := contDiffAt_const.add (annularArg_smooth x₀ 1 x)

theorem ballCutoff_gradientSquare (x₀ : V) (R : ℝ) (x : V) :
    gradientSquare (ballCutoff x₀ R) x=4*‖x-x₀‖^2 := by
  have hh := ((hasFDerivAt_const (R^2) x).add
    ((annularArg_smooth x₀ 1 x).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have he : fderiv ℝ (ballCutoff x₀ R) x=fderiv ℝ (annularArg x₀ 1) x := by
    change fderiv ℝ (ballCutoff x₀ R) x=_
    exact hh.trans (zero_add _)
  unfold gradientSquare
  rw [he]
  change gradientSquare (annularArg x₀ 1) x=_
  rw [annularArg_gradientSquare]
  ring

theorem ballCutoff_laplacian (x₀ : V) (R : ℝ) (x : V) :
    (Δ (ballCutoff x₀ R)) x=-2*(Module.finrank ℝ V:ℝ) := by
  have h := (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : V=>R^2) x).laplacian_add
    (annularArg_smooth x₀ 1 x)
  change (Δ (ballCutoff x₀ R)) x=(Δ (fun _ : V=>R^2)) x+(Δ (annularArg x₀ 1)) x at h
  rw [h,InnerProductSpace.laplacian_const,Pi.zero_apply,zero_add,annularArg_laplacian]
  ring

theorem ballCutoff_bounds (x₀ x : V) (R : ℝ) (hR : 0<R) (hx : x∈closedBall x₀ R) :
    0≤ballCutoff x₀ R x ∧ ballCutoff x₀ R x≤R^2 ∧
      gradientSquare (ballCutoff x₀ R) x≤4*R^2 ∧
      |ballCutoff x₀ R x*(Δ (ballCutoff x₀ R)) x|≤2*(Module.finrank ℝ V:ℝ)*R^2 := by
  have hn : ‖x-x₀‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hs : ‖x-x₀‖^2≤R^2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hn
  have h1 : 0≤ballCutoff x₀ R x := by rw [ballCutoff_value]; linarith
  have h2 : ballCutoff x₀ R x≤R^2 := by rw [ballCutoff_value]; linarith [sq_nonneg ‖x-x₀‖]
  refine ⟨h1,h2,?_,?_⟩
  · rw [ballCutoff_gradientSquare]
    linarith
  · have hN : 0≤(Module.finrank ℝ V:ℝ) := by positivity
    have hneg : -2*(Module.finrank ℝ V:ℝ)≤0 := by linarith
    rw [ballCutoff_laplacian,abs_mul,abs_of_nonneg h1,abs_of_nonpos hneg]
    have hh := mul_le_mul_of_nonneg_right h2 (by positivity : 0≤2*(Module.finrank ℝ V:ℝ))
    linarith

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis Mul.mul HMul.hMul Div.div HDiv.hDiv HPow.hPow Pow.pow Add.add HAdd.hAdd

/-- Uniform local Bernstein gradient estimate at the center of every
    actual compact interior ball. This is the pressure-gradient step
    in the published mathematical proof, at precisely C² regularity. -/
theorem local_bernstein_gradient_ball (u : V→ℝ) (F f : ℝ→ℝ) (x₀ : V)
    (R a M ε : ℝ) (hR : 0<R) (hM : 0<M) (hε : 0≤ε)
    (hu : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 u x)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ x∈closedBall x₀ R,(Δ u) x=f (u x))
    (hfn : ∀ x∈closedBall x₀ R,0≤f (u x))
    (hFbound : ∀ x∈closedBall x₀ R,0≤F (u x) ∧ F (u x)≤ε)
    (hsize : ∀ x∈closedBall x₀ R,M≤u x-a ∧ u x-a≤2*M) :
    gradientSquare u x₀≤
      8*(1024+32*(Module.finrank ℝ V:ℝ))*M^2/R^2+2*ε := by
  let K := closedBall x₀ R
  let η := ballCutoff x₀ R
  let P := solPressure u F (stdOrthonormalBasis ℝ V)
  let V0 := fun x=>u x-a
  let H := fun x=>pressureScore (P x) (η x) (V0 x)
  let C := (1024+32*(Module.finrank ℝ V:ℝ))
  have hC : 0<C := by dsimp [C]; positivity
  have hx₀ : x₀∈K := by simp [K,mem_closedBall,hR.le]
  have hP0 : P x₀=gradientSquare u x₀-2*F (u x₀) := rfl
  by_cases hpc : P x₀≤0
  · have hh := (hFbound x₀ hx₀).2
    rw [hP0] at hpc
    have hc : 0≤8*C*M^2/R^2 := by positivity
    change gradientSquare u x₀≤8*C*M^2/R^2+2*ε
    linarith
  have hpcpos : 0<P x₀ := lt_of_not_ge hpc
  have hv : ∀ x∈K,0<V0 x := fun x hx=>hM.trans_le (hsize x hx).1
  have hcF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t=>(hF t).differentiableAt,by have hh : deriv F=f := funext (fun t=>(hF t).deriv); rw [hh]; exact hf⟩
  have hPc : ContinuousOn P K := fun x hx=>
    (solPressure_contDiffAt u F (stdOrthonormalBasis ℝ V) x (hu x hx) hcF.contDiffAt).continuousAt.continuousWithinAt
  have hηc : ContinuousOn η K := fun x _=>(ballCutoff_contDiffAt x₀ R x).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V0 K := fun x hx=>((hu x hx).continuousAt.sub continuousAt_const).continuousWithinAt
  have hHc : ContinuousOn H K := by
    unfold H pressureScore
    have hm : ContinuousOn (fun x=>max 0 (P x)) K :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk hPc)
    have hp := ((hm.mul (hηc.pow 2)).pow 4).div hVc (fun x hx=>(hv x hx).ne')
    apply hp.congr
    intro y hy
    simp
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀,hx₀⟩ hHc
  have hη0 : η x₀=R^2 := by simp [η,ballCutoff_value]
  have hH0 : 0<H x₀ := by
    unfold H pressureScore
    rw [max_eq_right hpcpos.le,hη0]
    exact div_pos (by positivity) (hv _ hx₀)
  have hHx : 0<H x := hH0.trans_le (hmax hx₀)
  have hPx : 0<P x := by
    by_contra hn
    have hh := pressureScore_zero (P x) (η x) (V0 x) (Or.inl (le_of_not_gt hn))
    change H x=0 at hh
    linarith
  have hηx : 0<η x := by
    have h1 := (ballCutoff_bounds x₀ x R hR hx).1
    change 0≤η x at h1
    by_contra hn
    have heq : η x=0 := le_antisymm (le_of_not_gt hn) h1
    have hh := pressureScore_zero (P x) (η x) (V0 x) (Or.inr heq)
    change H x=0 at hh
    linarith
  have hxin : x∈ball x₀ R := by
    rw [mem_ball,dist_eq_norm]
    have hh : 0<R^2-‖x-x₀‖^2 := by simpa [η,ballCutoff_value] using hηx
    nlinarith [norm_nonneg (x-x₀)]
  let c := Real.log (P x)-Real.log (V0 x)/4+2*Real.log (η x)
  have hcont : P x=bernsteinTest V0 η c x := by
    unfold bernsteinTest bernsteinLog c
    exact (pressureScore_contact_constant _ _ _ hPx).symm
  have hupper : ∀ᶠ y in 𝓝 x,P y≤bernsteinTest V0 η c y := by
    have hηpos : ∀ᶠ y in 𝓝 x,0<η y := (ballCutoff_contDiffAt x₀ R x).continuousAt.eventually (Ioi_mem_nhds hηx)
    filter_upwards [closedBall_mem_nhds_of_mem hxin,hηpos] with y hy hey
    have hh := pressureScore_upper (P y) (η y) (V0 y) (P x) (η x) (V0 x)
      hPx hey (hv y hy) hηx (hv x hx) (hmax hy)
    exact hh
  have hPDEnear : ∀ᶠ y in 𝓝 x,(Δ u) y=f (u y) := Filter.Eventually.mono
    (show ∀ᶠ y in 𝓝 x,y∈closedBall x₀ R from closedBall_mem_nhds_of_mem hxin) (fun y hy=>hPDE y hy)
  have hQ := actual_bernstein_contact u η F f x a c (hu x hx) (ballCutoff_contDiffAt x₀ R x)
    hf hF hPDEnear (hfn x hx) (hFbound x hx).1
    (hv x hx) hηx hPx hcont hupper
  have hcut := ballCutoff_bounds x₀ x R hR hx
  have hcoef : 256*gradientSquare η x+16*|η x*(Δ η) x|≤C*R^2 := by
    unfold C
    change 256*gradientSquare (ballCutoff x₀ R) x+
      16*|ballCutoff x₀ R x*(Δ (ballCutoff x₀ R)) x|≤_
    linarith [hcut.2.2.1,hcut.2.2.2]
  have hsizeX : (V0 x)^2≤(2*M)^2 := (sq_le_sq₀ (hv x hx).le (by positivity)).mpr (hsize x hx).2
  have hPxbound : P x*(η x)^2≤4*C*M^2*R^2 := by
    have h1 : P x≤gradientSquare u x := by
      change gradientSquare u x-2*F (u x)≤gradientSquare u x
      linarith [(hFbound x hx).1]
    calc
      _ ≤ gradientSquare u x*(η x)^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ (V0 x)^2*(256*gradientSquare η x+16*|η x*(Δ η) x|) := hQ
      _ ≤ (V0 x)^2*(C*R^2) := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
      _ ≤ (2*M)^2*(C*R^2) := mul_le_mul_of_nonneg_right hsizeX (by positivity)
      _ = _ := by ring
  have hratio : V0 x₀≤2*V0 x := by linarith [(hsize x₀ hx₀).2,(hsize x hx).1]
  have hcomp := pressureScore_compare (P x₀) (η x₀) (V0 x₀) (P x) (η x) (V0 x)
    hpcpos.le hPx.le (hv _ hx₀) (hv _ hx) hratio (hmax hx₀)
  rw [hη0] at hcomp
  have hprod : P x₀*(R^2)^2≤8*C*M^2*R^2 := by linarith
  have hbound : P x₀≤8*C*M^2/R^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hR))
    calc
      P x₀*R^2*R^2 = P x₀*(R^2)^2 := by ring
      _ ≤ _ := hprod
  have hh := (hFbound x₀ hx₀).2
  rw [hP0] at hbound
  change gradientSquare u x₀≤8*C*M^2/R^2+2*ε
  linarith

end Brezis
