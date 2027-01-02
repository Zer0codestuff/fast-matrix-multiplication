import DyadicRepairScale
import PseudoJet

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def spatialDiv (v : ι → V) (Z : ι → V → ℝ) (x : V) : ℝ :=
  ∑ j,fderiv ℝ (Z j) x (v j)

noncomputable def spatialCurl (v : ι → V) (Z : ι → V → ℝ) (i j : ι) (x : V) : ℝ :=
  fderiv ℝ (Z i) x (v j)-fderiv ℝ (Z j) x (v i)

theorem directional_deriv_C1 (ψ : V → ℝ) (hψ : ContDiff ℝ 2 ψ) (a : V) :
    ContDiff ℝ 1 (fun x=>fderiv ℝ ψ x a) := by
  exact (hψ.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem directional_mixed_symmetric (ψ : V → ℝ) (hψ : ContDiff ℝ 2 ψ) (x a b : V) :
    fderiv ℝ (fun y=>fderiv ℝ ψ y a) x b =
      fderiv ℝ (fun y=>fderiv ℝ ψ y b) x a := by
  let v : Fin 2 → V := ![a,b]
  have h := actualHessian_symmetric ψ v x (hψ.contDiffAt) (0:Fin 2) (1:Fin 2)
  exact h.symm

/-- Weak mixed directional derivative interchange for a compact C²
    test and a merely C1 field, by two genuine first-order IBP identities. -/
theorem integral_directional_swap (Z ψ : V → ℝ) (a b : V)
    (hZ : ContDiff ℝ 1 Z) (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ Z x a*fderiv ℝ ψ x b ∂μ)=
      ∫ x, fderiv ℝ Z x b*fderiv ℝ ψ x a ∂μ := by
  let A := fun x=>fderiv ℝ ψ x a
  let B := fun x=>fderiv ℝ ψ x b
  have h1 := ibp_C1_compact_first (μ:=μ) B Z a
    (directional_deriv_C1 ψ hψ b) hZ (hs.fderiv_apply ℝ b)
  have h2 := ibp_C1_compact_first (μ:=μ) A Z b
    (directional_deriv_C1 ψ hψ a) hZ (hs.fderiv_apply ℝ a)
  have hh : ∀ x, fderiv ℝ A x b=fderiv ℝ B x a :=
    fun x => directional_mixed_symmetric ψ hψ x a b
  simp_rw [hh] at h2
  change _ = _ at h1 h2
  calc
    _ = ∫ x, B x*fderiv ℝ Z x a ∂μ := by simp [B,mul_comm]
    _ = _ := h1
    _ = ∫ x,A x*fderiv ℝ Z x b ∂μ := h2.symm
    _ = _ := by simp [A,mul_comm]

/-- The actual weak div/curl Laplacian identity for an arbitrary C1 vector
    field and compact C² scalar test. No second derivatives of the vector
    field are required. This is precisely the identity tested against the
    compact radial repair potential. -/
theorem integral_divcurl_laplacian (v : OrthonormalBasis ι ℝ V) (Z : ι → V → ℝ)
    (ψ : V → ℝ) (i : ι) (hZ : ∀ j, ContDiff ℝ 1 (Z j))
    (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, Z i x*(Δ ψ) x ∂μ)=
    -(∫ x, spatialDiv v Z x*fderiv ℝ ψ x (v i)+
      ∑ j,spatialCurl v Z i j x*fderiv ℝ ψ x (v j) ∂μ) := by
  let D := fun j x=>fderiv ℝ ψ x (v j)
  let A := fun j x=>fderiv ℝ (Z i) x (v j)*D j x
  let B := fun j x=>fderiv ℝ (Z j) x (v j)*D i x
  let C := fun j x=>fderiv ℝ (Z j) x (v i)*D j x
  let H := fun j x=>Z i x*fderiv ℝ (D j) x (v j)
  have hD : ∀ j, ContDiff ℝ 1 (D j) := fun j=>directional_deriv_C1 ψ hψ (v j)
  have hsD : ∀ j, HasCompactSupport (D j) := fun j=>hs.fderiv_apply ℝ (v j)
  have hA : ∀ j, Integrable (A j) μ := fun j =>
    ((continuous_directional_deriv _ _ (hZ i)).mul (hD j).continuous).integrable_of_hasCompactSupport
      (hsD j).mul_left
  have hB : ∀ j, Integrable (B j) μ := fun j =>
    ((continuous_directional_deriv _ _ (hZ j)).mul (hD i).continuous).integrable_of_hasCompactSupport
      (hsD i).mul_left
  have hC : ∀ j, Integrable (C j) μ := fun j =>
    ((continuous_directional_deriv _ _ (hZ j)).mul (hD j).continuous).integrable_of_hasCompactSupport
      (hsD j).mul_left
  have hH : ∀ j, Integrable (H j) μ := fun j =>
    ((hZ i).continuous.mul (continuous_directional_deriv _ _ (hD j))).integrable_of_hasCompactSupport
      ((hsD j).fderiv_apply ℝ (v j)).mul_left
  have hswap : ∀ j,(∫ x,C j x ∂μ)=(∫ x,B j x ∂μ) := fun j =>
    integral_directional_swap (Z j) ψ (v i) (v j) (hZ j) hψ hs
  have hparts : ∀ j,(∫ x,H j x ∂μ)=-(∫ x,A j x ∂μ) := by
    intro j
    have hh := ibp_C1_compact_first (μ:=μ) (D j) (Z i) (v j) (hD j) (hZ i) (hsD j)
    change (∫ x,D j x*fderiv ℝ (Z i) x (v j) ∂μ)=
      -(∫ x,fderiv ℝ (D j) x (v j)*Z i x ∂μ) at hh
    have h1 : (∫ x,D j x*fderiv ℝ (Z i) x (v j) ∂μ)=∫ x,A j x ∂μ := by simp [A,mul_comm]
    have h2 : (∫ x,fderiv ℝ (D j) x (v j)*Z i x ∂μ)=∫ x,H j x ∂μ := by simp [H,mul_comm]
    rw [h1,h2] at hh
    linarith
  have hpoint1 : ∀ x,Z i x*(Δ ψ) x=∑ j,H j x := by
    intro x
    rw [← actualHessian_trace ψ v x hψ.contDiffAt]
    unfold Algebra.tr H actualHessian jacobianComponents gradientCoordinate
    rw [Finset.mul_sum]
  have hpoint2 : ∀ x,spatialDiv v Z x*fderiv ℝ ψ x (v i)+
      ∑ j,spatialCurl v Z i j x*fderiv ℝ ψ x (v j) =
      ∑ j,B j x+(∑ j,A j x-∑ j,C j x) := by
    intro x
    unfold spatialDiv spatialCurl A B C D
    simp [Finset.sum_mul,Finset.sum_sub_distrib,sub_mul]
  simp_rw [hpoint1,hpoint2]
  rw [integral_finsetSum _ (fun j _=>hH j)]
  have hIA : Integrable (fun x=>∑ j,A j x) μ := integrable_finsetSum _ (fun j _=>hA j)
  have hIB : Integrable (fun x=>∑ j,B j x) μ := integrable_finsetSum _ (fun j _=>hB j)
  have hIC : Integrable (fun x=>∑ j,C j x) μ := integrable_finsetSum _ (fun j _=>hC j)
  have he : (∫ x,(∑ j,B j x)+((∑ j,A j x)-∑ j,C j x) ∂μ)=
    (∫ x,∑ j,B j x ∂μ)+(∫ x,(∑ j,A j x)-∑ j,C j x ∂μ) := integral_add hIB (hIA.sub hIC)
  rw [he,integral_sub hIA hIC,integral_finsetSum _ (fun j _=>hB j),
    integral_finsetSum _ (fun j _=>hA j),integral_finsetSum _ (fun j _=>hC j)]
  simp_rw [hparts,hswap]
  rw [Finset.sum_neg_distrib]
  ring

/-- The exact identity tested against an actual translated dyadic compact
    repair potential. Its left side is precisely the difference of the
    normalized Gaussian-free spatial mollifications. -/
theorem dyadic_divcurl_repair (m : ℕ) (M R : ℝ) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) (v : OrthonormalBasis ι ℝ V)
    (Z : ι → V → ℝ) (hZ : ∀ j, ContDiff ℝ 1 (Z j)) (i : ι) (x : V) :
    let ψ := RadialKernel.baseRepairPotential (V:=V) m M
    let ψR := scalePotential (m+1) R ψ
    let test := fun y : V=>ψR (y-x)
    (∫ y, Z i y*(RadialKernel.scaledBump (m+1) M (R/2) ‖y-x‖ -
      RadialKernel.scaledBump (m+1) M R ‖y-x‖) ∂μ)=
    -(∫ y,spatialDiv v Z y*fderiv ℝ test y (v i)+
      ∑ j,spatialCurl v Z i j y*fderiv ℝ test y (v j) ∂μ) := by
  dsimp only
  let ψ := RadialKernel.baseRepairPotential (V:=V) m M
  let ψR := scalePotential (m+1) R ψ
  let test := fun y : V=>ψR (y-x)
  have hh := RadialKernel.dyadicRepairPotential_actual (V:=V) m M R hM hR hm
  have hψ : ContDiff ℝ 2 ψR := hh.1
  have htest : ContDiff ℝ 2 test := hψ.comp (contDiff_id.sub contDiff_const)
  have hs : HasCompactSupport test := by
    have he : test=ψR ∘ Homeomorph.addRight (-x) := by funext y; simp [test,sub_eq_add_neg]
    rw [he]
    exact hh.2.1.comp_homeomorph _
  have hΔ : ∀ y, (Δ test) y=RadialKernel.scaledBump (m+1) M (R/2) ‖y-x‖-
    RadialKernel.scaledBump (m+1) M R ‖y-x‖ := by
    intro y
    have he : test=fun y=>ψR (y+(-x)) := by funext y; simp [test,sub_eq_add_neg]
    rw [he]
    have h1 : (Δ (fun y=>ψR (y+(-x)))) y=(Δ ψR) (y+(-x)) :=
      InnerProductSpace.laplacian_comp_add_const
    rw [h1,show y+(-x)=y-x by abel]
    exact hh.2.2 _
  have h := integral_divcurl_laplacian (μ:=μ) v Z test i hZ htest hs
  simp_rw [hΔ] at h
  exact h

end Brezis
