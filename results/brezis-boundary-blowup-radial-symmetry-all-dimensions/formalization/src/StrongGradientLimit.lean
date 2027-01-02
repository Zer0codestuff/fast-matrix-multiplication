import SubharmonicGradientEnergy
import ViscosityHarmonicInterior

set_option maxHeartbeats 500000
open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem ballTrim_compact (r : ℝ) (hr : 0<r) (x₀ : V) :
    HasCompactSupport (ballTrim r x₀) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra hn
  exact hx (ballTrim_zero r hr x₀ x (le_of_not_ge hn))

theorem ballTrim_laplacian_compact (r : ℝ) (hr : 0<r) (x₀ : V) :
    HasCompactSupport (Δ (ballTrim r x₀)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra hn
  have hd : r<dist x x₀ := by simpa [dist_eq_norm,not_le] using hn
  have he : ballTrim r x₀=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hd)] with y hy
    exact ballTrim_zero r hr x₀ y (by simpa [dist_eq_norm] using hy.le)
  exact hx (by
    rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds,InnerProductSpace.laplacian_const]
    rfl)

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis
/-- A completely local L² gradient estimate, requiring only uniform
    scalar closeness to a harmonic field and subharmonicity of the first
    field. The explicit test constant depends on the fixed ball only. -/
theorem local_subharmonic_gradient_error (u v : V→ℝ) (x₀ : V) (R δ : ℝ)
    (hR : 0<R) (hδ : 0≤δ)
    (hu : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 u x ∧ 0≤(Δ u) x)
    (hv : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 v x ∧ (Δ v) x=0)
    (hclose : ∀ x∈closedBall x₀ R,|u x-v x|≤δ) :
    (∫ x in closedBall x₀ (R/8),gradientSquare (u-v) x)≤
      2*δ^2*(∫ x,|(Δ (ballTrim (R/4) x₀)) x|) := by
  let w := fun x=>u x-v x+δ
  let W := fun x=>ballTrim (3*R/4) x₀ x*w x
  let η := ballTrim (R/4) x₀
  have hW : ContDiff ℝ 2 W := ballTrim_mul_C2 (3*R/4) R (by positivity) (by linarith) x₀ w
    (fun x hx=>((hu x hx).1.sub (hv x hx).1).add contDiffAt_const)
  have hWs : HasCompactSupport W := ballTrim_mul_compact (3*R/4) (by positivity) x₀ w
  have hη : ContDiff ℝ 2 η := ballTrim_C2 _ _
  have hηs : HasCompactSupport η := ballTrim_compact _ (by positivity) _
  have hηn : ∀ x,0≤η x := fun x=>(ballTrim_bounds _ _ _).1
  have hlocal : ∀ x,‖x-x₀‖≤R/4→W=ᶠ[𝓝 x] w := by
    intro x hx
    apply ballTrim_mul_eq_near _ (by positivity) _ _ _
    linarith
  have hwΔ : ∀ x∈closedBall x₀ R,0≤(Δ w) x := by
    intro x hx
    have hh := ((hu x hx).1.sub (hv x hx).1).laplacian_add (contDiffAt_const (c:=δ))
    have he : (Δ w) x=(Δ (u-v)) x+(Δ (fun _ : V=>δ)) x := by
      exact hh
    rw [he,(hu x hx).1.laplacian_sub (hv x hx).1,(hv x hx).2,
      InnerProductSpace.laplacian_const,Pi.zero_apply,add_zero,sub_zero]
    exact (hu x hx).2
  have hprod : ∀ x,0≤η x*W x*(Δ W) x := by
    intro x
    by_cases hx : ‖x-x₀‖≤R/4
    · have hloc := hlocal x hx
      rw [hloc.self_of_nhds,(InnerProductSpace.laplacian_congr_nhds hloc).self_of_nhds]
      have hxR : x∈closedBall x₀ R := by rw [mem_closedBall,dist_eq_norm]; linarith
      have hw : 0≤w x := by dsimp [w]; linarith [(abs_le.mp (hclose x hxR)).1]
      exact mul_nonneg (mul_nonneg (hηn x) hw) (hwΔ x hxR)
    · have hz : η x=0 := ballTrim_zero _ (by positivity) _ _ (le_of_not_ge hx)
      rw [hz,zero_mul,zero_mul]
  have hE := subharmonic_square_energy W η hW hη hWs hηs hηn hprod
  have hWbound : ∀ x,|W x|≤2*δ := by
    intro x
    by_cases hx : x∈closedBall x₀ R
    · have hh := abs_le.mp (hclose x hx)
      have hw : |w x|≤2*δ := by rw [abs_le]; dsimp [w]; constructor <;> linarith
      change |ballTrim (3*R/4) x₀ x*w x|≤_
      rw [abs_mul,abs_of_nonneg (ballTrim_bounds _ _ _).1]
      calc
        _ ≤ 1*|w x| := mul_le_mul_of_nonneg_right (ballTrim_bounds _ _ _).2 (abs_nonneg _)
        _ ≤ _ := by simpa using hw
    · have hz : ballTrim (3*R/4) x₀ x=0 := by
        apply ballTrim_zero _ (by positivity)
        have hh : R<‖x-x₀‖ := by simpa [mem_closedBall,dist_eq_norm,not_le] using hx
        linarith
      simp [W,hz,hδ]
  have hΔηc : Continuous (Δ η) := classical_laplacian_continuous (stdOrthonormalBasis ℝ V) η hη
  have hΔηs : HasCompactSupport (Δ η) := ballTrim_laplacian_compact _ (by positivity) _
  have hΔηI : Integrable (fun x=>|(Δ η) x|) volume := hΔηc.abs.integrable_of_hasCompactSupport hΔηs.abs
  have hWI : Integrable (fun x=>W x^2*(Δ η) x) volume :=
    ((hW.continuous.pow 2).mul hΔηc).integrable_of_hasCompactSupport hΔηs.mul_left
  have hb : (∫ x,W x^2*(Δ η) x)≤4*δ^2*(∫ x,|(Δ η) x|) := by
    rw [←integral_const_mul]
    apply integral_mono hWI (hΔηI.const_mul _)
    intro x
    have hh : W x^2≤4*δ^2 := by
      have ha := sq_le_sq₀ (abs_nonneg (W x)) (by positivity : 0≤2*δ) |>.mpr (hWbound x)
      rw [sq_abs] at ha
      nlinarith
    calc
      _ ≤ W x^2*|(Δ η) x| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have hEI : Integrable (fun x=>η x*gradientSquare W x) volume :=
    (hη.continuous.mul (gradientSquare_continuous W (hW.of_le (by norm_num)))).integrable_of_hasCompactSupport hηs.mul_right
  have hEn : ∀ x,0≤η x*gradientSquare W x := fun x=>mul_nonneg (hηn x) (gradientSquare_nonneg W x)
  have hlocalEq : ∀ x∈closedBall x₀ (R/8),gradientSquare (u-v) x=η x*gradientSquare W x := by
    intro x hx
    have hh : ‖x-x₀‖≤R/8 := by simpa [mem_closedBall,dist_eq_norm] using hx
    have hloc := hlocal x (by linarith)
    have hηx : η x=1 := ballTrim_one _ (by positivity) _ _ (by linarith)
    have hxR : x∈closedBall x₀ R := by rw [mem_closedBall,dist_eq_norm]; linarith
    have hD : fderiv ℝ W x=fderiv ℝ (u-v) x := by
      rw [hloc.fderiv_eq]
      have hd := (((hu x hxR).1.sub (hv x hxR).1).differentiableAt (by norm_num)).hasFDerivAt.add_const δ
      exact hd.fderiv
    rw [hηx,one_mul]
    unfold gradientSquare
    rw [hD]
  have hset := setIntegral_le_integral (s:=closedBall x₀ (R/8)) hEI (ae_of_all _ hEn)
  let A : ℝ := ∫ x in closedBall x₀ (R/8),gradientSquare (u-v) x
  let C : ℝ := ∫ x in closedBall x₀ (R/8),η x*gradientSquare W x
  let D : ℝ := ∫ x,η x*gradientSquare W x
  let E : ℝ := ∫ x,W x^2*(Δ η) x
  let F : ℝ := ∫ x,|(Δ η) x|
  have hEqI : A=C := by
    exact setIntegral_congr_fun (μ:=(volume : Measure V)) measurableSet_closedBall hlocalEq
  have hc : C≤D := hset
  have hd : D≤E/2 := hE
  have hb' : E≤4*δ^2*F := hb
  change A≤2*δ^2*F
  calc
    A = C := hEqI
    _ ≤ D := hc
    _ ≤ E/2 := hd
    _ ≤ 2*δ^2*F := by
      have hh := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr hb'
      calc E/2 ≤ (4*δ^2*F)/2 := hh
           _ = _ := by ring

end Brezis
