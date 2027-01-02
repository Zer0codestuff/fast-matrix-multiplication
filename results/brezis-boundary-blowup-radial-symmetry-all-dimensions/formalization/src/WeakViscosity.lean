import WeakMaximum
import Barrier

set_option maxHeartbeats 500000

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem classical_weak_laplacian (v : OrthonormalBasis ι ℝ V) (u ζ : V→ℝ)
    (hu : ContDiff ℝ 2 u) (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ) :
    (∫ x,∑ j,fderiv ℝ u x (v j)*fderiv ℝ ζ x (v j) ∂μ)=
    -(∫ x,(Δ u) x*ζ x ∂μ) := by
  let U := gradientCoordinate u v
  have hU : ∀ i,ContDiff ℝ 1 (U i) := fun i=>contDiff_iff_contDiffAt.mpr
    (fun x=>gradientCoordinate_contDiffAt u v i x hu.contDiffAt)
  have he : ∀ x,(Δ u) x*ζ x=∑ j,fderiv ℝ (U j) x (v j)*ζ x := by
    intro x
    rw [←actualHessian_trace u v x hu.contDiffAt]
    unfold Algebra.tr actualHessian jacobianComponents U
    rw [Finset.sum_mul]
  have h1 : ∀ j,Integrable (fun x=>U j x*fderiv ℝ ζ x (v j)) μ := fun j=>
    ((hU j).continuous.mul (continuous_directional_deriv _ _ hζ)).integrable_of_hasCompactSupport
      ((hζs.fderiv_apply ℝ (v j)).mul_left)
  have h2 : ∀ j,Integrable (fun x=>fderiv ℝ (U j) x (v j)*ζ x) μ := fun j=>
    ((continuous_directional_deriv _ _ (hU j)).mul hζ.continuous).integrable_of_hasCompactSupport hζs.mul_left
  have hcomp : ∀ j,(∫ x,U j x*fderiv ℝ ζ x (v j) ∂μ)=
      -(∫ x,fderiv ℝ (U j) x (v j)*ζ x ∂μ) := by
    intro j
    have hh := ibp_C1_compact_first (μ:=μ) ζ (U j) (v j) hζ (hU j) hζs
    have h3 : (∫ x,ζ x*fderiv ℝ (U j) x (v j) ∂μ)=
      ∫ x,fderiv ℝ (U j) x (v j)*ζ x ∂μ := by simp [mul_comm]
    have h4 : (∫ x,fderiv ℝ ζ x (v j)*U j x ∂μ)=
      ∫ x,U j x*fderiv ℝ ζ x (v j) ∂μ := by simp [mul_comm]
    rw [h3,h4] at hh
    linarith
  change (∫ x,∑ j,U j x*fderiv ℝ ζ x (v j) ∂μ)=_
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _=>h1 j),integral_finsetSum _ (fun j _=>h2 j)]
  simp_rw [hcomp,Finset.sum_neg_distrib]

theorem classical_laplacian_continuous (v : OrthonormalBasis ι ℝ V) (u : V→ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  have hU : ∀ i,ContDiff ℝ 1 (gradientCoordinate u v i) := fun i=>contDiff_iff_contDiffAt.mpr
    (fun x=>gradientCoordinate_contDiffAt u v i x hu.contDiffAt)
  have he : (Δ u)=fun x=>∑ j,fderiv ℝ (gradientCoordinate u v j) x (v j) := by
    funext x
    exact (actualHessian_trace u v x hu.contDiffAt).symm
  rw [he]
  exact continuous_finsetSum _ (fun j _=>continuous_directional_deriv _ _ (hU j))

/-- The actual smooth upper touching test inequality for a C¹ scalar
    field with continuous weak Laplacian, on a local ball. -/
theorem weak_laplacian_upper_test (v : OrthonormalBasis ι ℝ V)
    (P Q φ : V→ℝ) (hP : ContDiff ℝ 1 P) (hQ : Continuous Q) (hφ : ContDiff ℝ 2 φ)
    (x₀ : V) (R₀ : ℝ) (hR₀ : 0<R₀)
    (hcontact : P x₀=φ x₀) (hupper : ∀ᶠ x in 𝓝 x₀,P x≤φ x)
    (hweak : ∀ ζ : V→ℝ,ContDiff ℝ 1 ζ→HasCompactSupport ζ→
      tsupport ζ⊆closedBall x₀ R₀→
      (∫ x,∑ j,fderiv ℝ P x (v j)*fderiv ℝ ζ x (v j) ∂μ)=
        -(∫ x,Q x*ζ x ∂μ)) :
    Q x₀≤(Δ φ) x₀ := by
  by_contra hn
  have hgap : 0<Q x₀-(Δ φ) x₀ := sub_pos.mpr (lt_of_not_ge hn)
  let a : ℝ := Q x₀-(Δ φ) x₀
  let N : ℝ := Module.finrank ℝ V
  have ha : 0<a := hgap
  have hN0 : 0≤N := by dsimp [N]; positivity
  let ε := a/(4*(N+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  let B : V→ℝ := fun x=>‖x-x₀‖^2
  have hB : ContDiff ℝ 2 B := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  let ψ := fun x=>φ x+ε*B x
  have hψ : ContDiff ℝ 2 ψ := hφ.add (contDiff_const.mul hB)
  have hBΔ : ∀ x,(Δ B) x=2*(Module.finrank ℝ V:ℝ) := by
    intro x
    unfold B
    rw [show (fun y : V=>‖y-x₀‖^2)=(fun y : V=>(fun t : V=>‖t‖^2) (y+-x₀)) by
      funext y; simp only [sub_eq_add_neg]]
    rw [InnerProductSpace.laplacian_comp_add_const (f:=fun t : V=>‖t‖^2)]
    exact laplacian_norm_sq _
  have hψΔ : ∀ x,(Δ ψ) x=(Δ φ) x+2*ε*N := by
    intro x
    have hh := (hφ.contDiffAt (x:=x)).laplacian_add
      ((hB.contDiffAt (x:=x)).const_smul ε)
    have hsc : (Δ (fun y=>ε • B y)) x=ε • (Δ B) x :=
      InnerProductSpace.laplacian_smul ε hB.contDiffAt
    change (Δ (φ+fun y=>ε • B y)) x=_
    rw [hh,hsc,hBΔ,smul_eq_mul]
    unfold N
    ring
  let w := fun x=>P x-ψ x
  let q := fun x=>Q x-(Δ ψ) x
  have hw : ContDiff ℝ 1 w := hP.sub (hψ.of_le (by norm_num))
  have hq : Continuous q := hQ.sub (classical_laplacian_continuous v ψ hψ)
  have hq0 : 0<q x₀ := by
    unfold q
    rw [hψΔ]
    have hh : 2*ε*N<a := by
      unfold ε
      calc
        _ = (2*a*N)/(4*(N+1)) := by ring
        _ < _ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg ha.le hN0])
    have he : a=Q x₀-(Δ φ) x₀ := rfl
    linarith
  have hlocal : ∀ᶠ x in 𝓝 x₀,P x≤φ x ∧ 0<q x :=
    hupper.and (hq.continuousAt.eventually (Ioi_mem_nhds hq0))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let R := min (r/2) R₀
  have hR : 0<R := lt_min (by positivity) hR₀
  have hRR : R≤R₀ := min_le_right _ _
  have hinside : ∀ x∈closedBall x₀ R,P x≤φ x ∧ 0<q x := by
    intro x hx
    apply hball
    have hd : dist x x₀≤R := hx
    exact hd.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hw0 : w x₀=0 := by simp [w,ψ,B,hcontact]
  let d := ε*(R/2)^2
  have hd : 0<d := by dsimp [d]; positivity
  have hcollar : ∀ x,R/2≤‖x-x₀‖→‖x-x₀‖≤R→w x≤-d := by
    intro x hx hy
    have hh := (hinside x (by simpa [mem_closedBall,dist_eq_norm] using hy)).1
    dsimp [w,ψ,B,d]
    have hs : (R/2)^2≤‖x-x₀‖^2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hx
    linarith [mul_le_mul_of_nonneg_left hs hε.le]
  have hweakw : ∀ ζ : V→ℝ,ContDiff ℝ 1 ζ→HasCompactSupport ζ→
      tsupport ζ⊆closedBall x₀ R→
      (∫ x,∑ j,fderiv ℝ w x (v j)*fderiv ℝ ζ x (v j) ∂μ)=
        -(∫ x,q x*ζ x ∂μ) := by
    intro ζ hζ hζs hts
    have hh := hweak ζ hζ hζs (hts.trans (closedBall_subset_closedBall hRR))
    have hh' := classical_weak_laplacian (μ:=μ) v ψ ζ hψ hζ hζs
    let A := fun x=>∑ j,fderiv ℝ P x (v j)*fderiv ℝ ζ x (v j)
    let B := fun x=>∑ j,fderiv ℝ ψ x (v j)*fderiv ℝ ζ x (v j)
    have hA : Integrable A μ := integrable_finsetSum _ (fun j _=>
      ((continuous_directional_deriv _ _ hP).mul (continuous_directional_deriv _ _ hζ)).integrable_of_hasCompactSupport
        ((hζs.fderiv_apply ℝ (v j)).mul_left))
    have hB : Integrable B μ := integrable_finsetSum _ (fun j _=>
      ((continuous_directional_deriv _ _ (hψ.of_le (by norm_num))).mul (continuous_directional_deriv _ _ hζ)).integrable_of_hasCompactSupport
        ((hζs.fderiv_apply ℝ (v j)).mul_left))
    have he : ∀ x,∑ j,fderiv ℝ w x (v j)*fderiv ℝ ζ x (v j)=A x-B x := by
      intro x
      have hh := ((hP.differentiable (by norm_num) x).hasFDerivAt.sub
        ((hψ.differentiable (by norm_num) x).hasFDerivAt)).fderiv
      rw [show fderiv ℝ w x=fderiv ℝ P x-fderiv ℝ ψ x from hh]
      unfold A B
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      change ((fderiv ℝ P x (v j))-(fderiv ℝ ψ x (v j)))*fderiv ℝ ζ x (v j)=_
      ring
    have hQζ : Integrable (fun x=>Q x*ζ x) μ := (hQ.mul hζ.continuous).integrable_of_hasCompactSupport hζs.mul_left
    have hψζ : Integrable (fun x=>(Δ ψ) x*ζ x) μ :=
      ((classical_laplacian_continuous v ψ hψ).mul hζ.continuous).integrable_of_hasCompactSupport hζs.mul_left
    simp_rw [he]
    rw [integral_sub hA hB]
    change (∫ x,A x ∂μ)=_ at hh
    change (∫ x,B x ∂μ)=_ at hh'
    rw [hh,hh']
    unfold q
    simp_rw [sub_mul]
    rw [integral_sub hQζ hψζ]
    ring
  exact weak_strict_cap_impossible (μ:=μ) v w q hw hq x₀ R d hR hd hw0 hcollar
    (fun x hx=>(hinside x hx).2) hweakw

end Brezis
