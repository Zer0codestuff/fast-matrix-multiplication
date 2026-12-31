import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Base Definitions for Kreiss Resolvent Bounds

Genuine Mathlib definitions for the unit-disc Kreiss constant `K A`, the open right half-plane
resolvent condition `HalfPlane A M`, polynomial annihilation `Annihilated A m`, backward Euler
transfer `euler`, and the Banach adjoint `dualOp`.
-/

noncomputable section

namespace Nikolski

open Filter Topology Asymptotics Polynomial
open scoped ENNReal Ring

section Resolvent

abbrev Exterior := {z : ℂ // 1 < ‖z‖}

instance : Nonempty Exterior := ⟨⟨2, by norm_num⟩⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Weighted resolvent `(‖z‖ - 1) * ‖(z - A)⁻¹‖` on the exterior of the closed unit disk. -/
def weighted (A : B) (z : Exterior) : ℝ := (‖z.val‖ - 1) * ‖resolvent A z.val‖

/-- The Kreiss constant `K(A) = sup_{|z| > 1} (|z| - 1) ‖(z - A)⁻¹‖`. -/
def K (A : B) : ℝ := ⨆ z : Exterior, weighted A z

/-- Finiteness of the Kreiss constant together with regularity on `{z : ℂ | 1 < ‖z‖}`. -/
structure FiniteK (A : B) : Prop where
  regular : ∀ z : Exterior, z.val ∈ resolventSet ℂ A
  bounded : BddAbove (Set.range (weighted A))

theorem FiniteK.le {A : B} (h : FiniteK A) (z : Exterior) : weighted A z ≤ K A :=
  le_ciSup h.bounded z

theorem K_nonneg {A : B} (h : FiniteK A) : 0 ≤ K A :=
  let z := Classical.arbitrary Exterior
  le_trans (mul_nonneg (sub_nonneg.mpr z.property.le) (norm_nonneg _)) (h.le z)

theorem FiniteK.radius_le {A : B} (h : FiniteK A) : spectralRadius ℂ A ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  have hle : ‖z‖ ≤ 1 := le_of_not_gt fun hgt => spectrum.notMem_iff.mpr (h.regular ⟨z, hgt⟩) hz
  simpa using ENNReal.ofReal_le_ofReal hle

/-- Taking `z = r → ∞` along the positive real axis shows `‖(1 : B)‖ ≤ K A`. -/
theorem FiniteK.norm_one_le {A : B} (h : FiniteK A) : ‖(1 : B)‖ ≤ K A := by
  have hq (r : ℝ) (hr : 1 < r) :
      ‖(1 : B)‖ ≤ (r / (r - 1)) * K A + (‖A‖ / (r - 1)) * K A := by
    have hrm : 0 < r - 1 := by linarith
    have hr0 : 0 < r := by linarith
    have hnr : 1 < ‖(r : ℂ)‖ := by rwa [Complex.norm_of_nonneg hr0.le]
    let z : Exterior := ⟨(r : ℂ), hnr⟩
    have hu : (r : ℂ) ∈ resolventSet ℂ A := h.regular z
    have hi : resolvent A (r : ℂ) * (algebraMap ℂ B r - A) = 1 :=
      Ring.inverse_mul_cancel _ hu
    have he : (1 : B) = (r : ℂ) • resolvent A (r : ℂ) - resolvent A (r : ℂ) * A := by
      conv_lhs => rw [← hi]
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    have hres : ‖resolvent A (r : ℂ)‖ ≤ K A / (r - 1) := by
      rw [le_div_iff₀' hrm]
      have hz := h.le z
      simp only [weighted, z, Complex.norm_of_nonneg hr0.le] at hz
      exact hz
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
    · rw [norm_smul, Complex.norm_of_nonneg hr0.le]
      calc
        r * ‖resolvent A (r : ℂ)‖ ≤ r * (K A / (r - 1)) :=
          mul_le_mul_of_nonneg_left hres hr0.le
        _ = (r / (r - 1)) * K A := by ring
    · calc
        ‖resolvent A (r : ℂ)‖ * ‖A‖ ≤ (K A / (r - 1)) * ‖A‖ :=
          mul_le_mul_of_nonneg_right hres (norm_nonneg _)
        _ = (‖A‖ / (r - 1)) * K A := by ring
  have h1 : Tendsto (fun r : ℝ => r / (r - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun r : ℝ => (1 : ℝ) + 1 / (r - 1)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)).const_add 1
    rw [add_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with r hr
    have hne : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h2 : Tendsto (fun r : ℝ => ‖A‖ / (r - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun r : ℝ => (r / (r - 1)) * K A + (‖A‖ / (r - 1)) * K A)
      atTop (𝓝 (1 * K A + 0 * K A)) :=
    (h1.mul_const (K A)).add (h2.mul_const (K A))
  rw [one_mul, zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 1).mono hq)

theorem FiniteK.one_le_K [NormOneClass B] {A : B} (h : FiniteK A) : 1 ≤ K A := by
  simpa using h.norm_one_le

/-- First resolvent identity in the form `(z' - z) • (R(z) * R(z')) = R(z) - R(z')`. -/
theorem resolvent_mul_resolvent {A : B} {z z' : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz' : z' ∈ resolventSet ℂ A) :
    (z' - z) • (resolvent A z * resolvent A z') = resolvent A z - resolvent A z' := by
  have h1 : resolvent A z * (algebraMap ℂ B z - A) = 1 := Ring.inverse_mul_cancel _ hz
  have h2 : (algebraMap ℂ B z' - A) * resolvent A z' = 1 := Ring.mul_inverse_cancel _ hz'
  have hdiff : algebraMap ℂ B z' - algebraMap ℂ B z = (z' - z) • (1 : B) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
  calc
    (z' - z) • (resolvent A z * resolvent A z')
        = resolvent A z * (((z' - z) • (1 : B)) * resolvent A z') := by
          rw [smul_mul_assoc, mul_smul_comm, one_mul]
    _ = resolvent A z * (((algebraMap ℂ B z' - A) - (algebraMap ℂ B z - A)) * resolvent A z') := by
          rw [← hdiff]; congr 2; abel
    _ = resolvent A z * ((algebraMap ℂ B z' - A) * resolvent A z')
        - (resolvent A z * (algebraMap ℂ B z - A)) * resolvent A z' := by
          rw [sub_mul, mul_sub, mul_assoc]
    _ = resolvent A z - resolvent A z' := by rw [h1, h2, mul_one, one_mul]

/-- Commutativity of two resolvents of the same operator. -/
theorem resolvent_comm {A : B} {z z' : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz' : z' ∈ resolventSet ℂ A) :
    resolvent A z * resolvent A z' = resolvent A z' * resolvent A z := by
  by_cases h : z' = z
  · subst h; rfl
  have hne : z' - z ≠ 0 := sub_ne_zero.mpr h
  have h1 := resolvent_mul_resolvent hz hz'
  have h2 := resolvent_mul_resolvent hz' hz
  have h3 : (z' - z) • (resolvent A z' * resolvent A z) = resolvent A z - resolvent A z' := by
    have : z' - z = -(z - z') := by ring
    rw [this, neg_smul, h2, neg_sub]
  have heq : (z' - z) • (resolvent A z * resolvent A z') =
      (z' - z) • (resolvent A z' * resolvent A z) := h1.trans h3.symm
  have := congrArg (fun x => (z' - z)⁻¹ • x) heq
  simpa [smul_smul, inv_mul_cancel₀ hne] using this

end Resolvent

section Annihilation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- `A` is annihilated by a nonzero complex polynomial of degree at most `n`. -/
def Annihilated (A : B) (n : ℕ) : Prop :=
  ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval A p = 0

theorem finite_annihilated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) :
    Annihilated A (Module.finrank ℂ E) := by
  let f : (E →L[ℂ] E) →ₐ[ℂ] (E →ₗ[ℂ] E) :=
    { toFun := fun T => T.toLinearMap
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨A.toLinearMap.charpoly, A.toLinearMap.charpoly_monic.ne_zero,
    A.toLinearMap.charpoly_natDegree.le, ?_⟩
  have he : f (aeval A A.toLinearMap.charpoly) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

theorem Annihilated.minimal {A : B} {n : ℕ} (h : Annihilated A n) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval A p = 0 ∧
      ∀ z ∈ resolventSet ℂ A, p.eval z ≠ 0 := by
  classical
  have hex : ∃ d, Annihilated A d := ⟨n, h⟩
  obtain ⟨p, hp, hd, he⟩ := Nat.find_spec hex
  refine ⟨p, hp, hd.trans (Nat.find_min' hex h), he, ?_⟩
  intro z hz hzero
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from hzero)
  rw [hq] at hp hd he
  have hq0 := right_ne_zero_of_mul hp
  rw [natDegree_mul (X_sub_C_ne_zero z) hq0, natDegree_X_sub_C] at hd
  rw [map_mul, map_sub, aeval_X, aeval_C] at he
  have hu : IsUnit (A - algebraMap ℂ B z) := by
    rw [← neg_sub]
    exact IsUnit.neg hz
  have hh := Nat.find_min' hex
    (show Annihilated A q.natDegree from ⟨q, hq0, le_rfl, hu.mul_right_eq_zero.mp he⟩)
  omega

end Annihilation

section DualOp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Banach adjoint `A' : X* →L[ℂ] X*` defined by `(dualOp A y) x = y (A x)`. -/
def dualOp (A : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun := fun y => y.comp A
      map_add' := fun y₁ y₂ => by ext x; simp
      map_smul' := fun c y => by ext x; simp }
    ‖A‖
    (fun y => by
      change ‖y.comp A‖ ≤ ‖A‖ * ‖y‖
      rw [mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le y A)

@[simp] theorem dualOp_apply (A : X →L[ℂ] X) (y : StrongDual ℂ X) (x : X) :
    dualOp A y x = y (A x) := rfl

theorem norm_dualOp_le (A : X →L[ℂ] X) : ‖dualOp A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

@[simp] theorem dualOp_one : dualOp (1 : X →L[ℂ] X) = 1 := by
  ext y x; rfl

@[simp] theorem dualOp_zero : dualOp (0 : X →L[ℂ] X) = 0 := by
  ext y x; simp

@[simp] theorem dualOp_add (A B : X →L[ℂ] X) : dualOp (A + B) = dualOp A + dualOp B := by
  ext y x; simp

@[simp] theorem dualOp_sub (A B : X →L[ℂ] X) : dualOp (A - B) = dualOp A - dualOp B := by
  ext y x; simp

@[simp] theorem dualOp_smul (c : ℂ) (A : X →L[ℂ] X) : dualOp (c • A) = c • dualOp A := by
  ext y x; simp

@[simp] theorem dualOp_mul (A B : X →L[ℂ] X) : dualOp (A * B) = dualOp B * dualOp A := by
  ext y x; rfl

@[simp] theorem dualOp_pow (A : X →L[ℂ] X) (n : ℕ) : dualOp (A ^ n) = (dualOp A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', dualOp_mul, ih]

theorem dualOp_aeval (A : X →L[ℂ] X) (p : ℂ[X]) :
    dualOp (aeval A p) = aeval (dualOp A) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [aeval_add, aeval_add, dualOp_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      dualOp_smul, dualOp_pow]

theorem resolvent_dualOp {A : X →L[ℂ] X} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    z ∈ resolventSet ℂ (dualOp A) ∧ resolvent (dualOp A) z = dualOp (resolvent A z) := by
  have h1 : (z • (1 : X →L[ℂ] X) - A) * resolvent A z = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ring.mul_inverse_cancel _ hz
  have h2 : resolvent A z * (z • (1 : X →L[ℂ] X) - A) = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ring.inverse_mul_cancel _ hz
  have hd1 : dualOp (resolvent A z) * (z • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) - dualOp A) = 1 := by
    rw [← dualOp_one, ← dualOp_smul, ← dualOp_sub, ← dualOp_mul, h1, dualOp_one]
  have hd2 : (z • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) - dualOp A) * dualOp (resolvent A z) = 1 := by
    rw [← dualOp_one, ← dualOp_smul, ← dualOp_sub, ← dualOp_mul, h2, dualOp_one]
  have hmem : z ∈ resolventSet ℂ (dualOp A) := by
    change IsUnit (algebraMap ℂ (StrongDual ℂ X →L[ℂ] StrongDual ℂ X) z - dualOp A)
    rw [Algebra.algebraMap_eq_smul_one]
    exact isUnit_iff_exists.mpr ⟨dualOp (resolvent A z), hd2, hd1⟩
  refine ⟨hmem, (spectrum.resolvent_eq_iff_mul_left_eq_one hmem).mpr ?_⟩
  rwa [Algebra.algebraMap_eq_smul_one]

theorem FiniteK.dualOp {A : X →L[ℂ] X} (h : FiniteK A) :
    FiniteK (Nikolski.dualOp A) ∧ K (Nikolski.dualOp A) ≤ K A := by
  have hle (z : Exterior) : weighted (Nikolski.dualOp A) z ≤ K A := by
    obtain ⟨_, hreq⟩ := resolvent_dualOp (h.regular z)
    unfold weighted
    rw [hreq]
    exact (mul_le_mul_of_nonneg_left (norm_dualOp_le _) (sub_nonneg.mpr z.property.le)).trans (h.le z)
  exact ⟨⟨fun z => (resolvent_dualOp (h.regular z)).1,
    ⟨K A, Set.forall_mem_range.mpr hle⟩⟩, ciSup_le hle⟩

theorem Annihilated.dualOp {A : X →L[ℂ] X} {m : ℕ} (h : Annihilated A m) :
    Annihilated (Nikolski.dualOp A) m := by
  obtain ⟨p, hp, hd, he⟩ := h
  refine ⟨p, hp, hd, ?_⟩
  rw [← dualOp_aeval, he, dualOp_zero]

/-- Canonical evaluation map `X → StrongDual ℂ (StrongDual ℂ X)`, with norm `≤ ‖x‖`. -/
def evalDual (x : X) : StrongDual ℂ (StrongDual ℂ X) :=
  LinearMap.mkContinuous
    { toFun := fun y => y x
      map_add' := fun y₁ y₂ => rfl
      map_smul' := fun c y => rfl }
    ‖x‖
    (fun y => by
      change ‖y x‖ ≤ ‖x‖ * ‖y‖
      rw [mul_comm]
      exact y.le_opNorm x)

@[simp] theorem evalDual_apply (x : X) (y : StrongDual ℂ X) : evalDual x y = y x := rfl

theorem norm_evalDual_le (x : X) : ‖evalDual x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _

end DualOp

section HalfPlane

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The open right half-plane resolvent condition `Re(z) ‖(z - A)⁻¹‖ ≤ M`. -/
structure HalfPlane (A : B) (M : ℝ) : Prop where
  regular : ∀ z : ℂ, 0 < z.re → z ∈ resolventSet ℂ A
  bound : ∀ z : ℂ, 0 < z.re → z.re * ‖resolvent A z‖ ≤ M

theorem HalfPlane.norm_one_le {A : B} {M : ℝ} (h : HalfPlane A M) : ‖(1 : B)‖ ≤ M := by
  have hq (x : ℝ) (hx : 0 < x) : ‖(1 : B)‖ ≤ M + M * ‖A‖ / x := by
    have hr : 0 < ((x : ℂ)).re := by simpa using hx
    have hi : resolvent A (x : ℂ) * (algebraMap ℂ B x - A) = 1 :=
      Ring.inverse_mul_cancel _ (h.regular _ hr)
    have hb := h.bound _ hr
    rw [Complex.ofReal_re] at hb
    have he : (1 : B) = (x : ℂ) • resolvent A (x : ℂ) - resolvent A (x : ℂ) * A := by
      conv_lhs => rw [← hi]
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
    · rwa [norm_smul, Complex.norm_of_nonneg hx.le]
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hx).mpr hb) (norm_nonneg _)
  have ht : Tendsto (fun x : ℝ => M + M * ‖A‖ / x) atTop (𝓝 (M + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add _
  rw [add_zero] at ht
  exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono hq)

/-- Backward Euler step `(1 - h A)⁻¹ = h⁻¹ (h⁻¹ - A)⁻¹`. -/
def euler (A : B) (h : ℝ) : B := (h : ℂ)⁻¹ • resolvent A (h : ℂ)⁻¹

theorem HalfPlane.euler_inv {A : B} {M : ℝ} (hA : HalfPlane A M) {h : ℝ} (hh : 0 < h) :
    euler A h * (1 - (h : ℂ) • A) = 1 ∧ (1 - (h : ℂ) • A) * euler A h = 1 := by
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hu := hA.regular (h : ℂ)⁻¹ (by rw [← Complex.ofReal_inv, Complex.ofReal_re]; positivity)
  have he : (1 : B) - (h : ℂ) • A = (h : ℂ) • (algebraMap ℂ B (h : ℂ)⁻¹ - A) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ h0]
  rw [he, euler, smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ h0, mul_inv_cancel₀ h0,
    one_smul, one_smul]
  exact ⟨Ring.inverse_mul_cancel _ hu, Ring.mul_inverse_cancel _ hu⟩

/-- Transfer of the half-plane resolvent condition to every backward Euler step. -/
theorem HalfPlane.euler_kreiss {A : B} {M : ℝ} (hA : HalfPlane A M) {h : ℝ} (hh : 0 < h) :
    FiniteK (euler A h) ∧ K (euler A h) ≤ M := by
  have key (z : Exterior) : z.val ∈ resolventSet ℂ (euler A h) ∧ weighted (euler A h) z ≤ M := by
    obtain ⟨z, hz⟩ := z
    have hzp : 0 < ‖z‖ := zero_lt_one.trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
    have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    obtain ⟨T, hT⟩ : ∃ T : B, T = euler A h := ⟨_, rfl⟩
    rw [← hT]
    let ζ : ℂ := (1 - z⁻¹) * ((h⁻¹ : ℝ) : ℂ)
    have hre : (1 - ‖z‖⁻¹) * h⁻¹ ≤ ζ.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.one_re]
      gcongr
      exact (Complex.re_le_norm _).trans_eq (norm_inv z)
    have hpos : 0 < (1 - ‖z‖⁻¹) * h⁻¹ :=
      mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)) (by positivity)
    have hζ := hpos.trans_le hre
    have hu := hA.regular ζ hζ
    obtain ⟨U, hU⟩ : ∃ U : B, U = (h : ℂ)⁻¹ • resolvent A ζ := ⟨_, rfl⟩
    have hD : (1 : B) - (h : ℂ) • A - z⁻¹ • 1 = (h : ℂ) • (algebraMap ℂ B ζ - A) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        show (h : ℂ) * ζ = 1 - z⁻¹ by unfold ζ; push_cast; field_simp]
      module
    have hU1 : (1 - (h : ℂ) • A - z⁻¹ • 1) * U = 1 := by
      rw [hD, hU, smul_mul_smul_comm, mul_inv_cancel₀ h0, one_smul]
      exact Ring.mul_inverse_cancel _ hu
    have hU2 : U * (1 - (h : ℂ) • A - z⁻¹ • 1) = 1 := by
      rw [hD, hU, smul_mul_smul_comm, inv_mul_cancel₀ h0, one_smul]
      exact Ring.inverse_mul_cancel _ hu
    obtain ⟨hT1, hT2⟩ := hA.euler_inv hh
    rw [← hT] at hT1 hT2
    have e1 : U - z⁻¹ • (T * U) = T := by
      have hh' := congrArg (fun x => T * x) hU1
      rw [mul_one, ← mul_assoc, mul_sub, hT1, mul_smul_comm, mul_one,
        sub_mul, one_mul, smul_mul_assoc] at hh'
      exact hh'
    have e2 : U - z⁻¹ • (U * T) = T := by
      have hh' := congrArg (fun x => x * T) hU2
      rw [one_mul, mul_assoc, sub_mul, hT2, smul_mul_assoc, one_mul,
        mul_sub, mul_one, mul_smul_comm] at hh'
      exact hh'
    let R := z⁻¹ • (1 : B) + (z⁻¹) ^ 2 • U
    have hR1 : (algebraMap ℂ B z - T) * R = 1 := by
      unfold R
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have hh' := congrArg (fun x => z⁻¹ • x) e1
      simp only [smul_sub, smul_smul] at hh'
      have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hz2 : z * (z⁻¹ * z⁻¹) = z⁻¹ := by field_simp
      simp only [mul_comm _ z, hz1, hz2, one_smul, ← hh', pow_two]
      abel
    have hR2 : R * (algebraMap ℂ B z - T) = 1 := by
      unfold R
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have hh' := congrArg (fun x => z⁻¹ • x) e2
      simp only [smul_sub, smul_smul] at hh'
      have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hz2 : z * (z⁻¹ * z⁻¹) = z⁻¹ := by field_simp
      simp only [hz1, hz2, one_smul, ← hh', pow_two]
      abel
    have hmem : z ∈ resolventSet ℂ T := isUnit_iff_exists.mpr ⟨R, hR1, hR2⟩
    refine ⟨hmem, ?_⟩
    have hres : resolvent T z = R := (spectrum.resolvent_eq_iff_mul_left_eq_one hmem).mpr hR1
    change (‖z‖ - 1) * ‖resolvent T z‖ ≤ M
    rw [hres]
    have hM := hA.norm_one_le
    have hUn : (1 - ‖z‖⁻¹) * ‖U‖ ≤ M := by
      rw [hU, norm_smul, norm_inv, Complex.norm_of_nonneg hh.le, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hre (norm_nonneg _)).trans (hA.bound ζ hζ)
    have hRn : ‖R‖ ≤ ‖z‖⁻¹ * ‖(1 : B)‖ + ‖z‖⁻¹ ^ 2 * ‖U‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, norm_pow, norm_inv]
    have hw : 0 < ‖z‖⁻¹ := by positivity
    have hw1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
    have hzw : (‖z‖ - 1) * ‖z‖⁻¹ = 1 - ‖z‖⁻¹ := by field_simp
    calc
      _ ≤ (‖z‖ - 1) * (‖z‖⁻¹ * ‖(1 : B)‖ + ‖z‖⁻¹ ^ 2 * ‖U‖) :=
        mul_le_mul_of_nonneg_left hRn (by linarith)
      _ = (1 - ‖z‖⁻¹) * ‖(1 : B)‖ + ‖z‖⁻¹ * ((1 - ‖z‖⁻¹) * ‖U‖) := by rw [← hzw]; ring
      _ ≤ (1 - ‖z‖⁻¹) * M + ‖z‖⁻¹ * M := by gcongr
      _ = M := by ring
  exact ⟨⟨fun z => (key z).1, ⟨M, Set.forall_mem_range.mpr fun z => (key z).2⟩⟩,
    ciSup_le fun z => (key z).2⟩

/-- Polynomial annihilation transfers from `A` to every backward Euler step `euler A h`. -/
theorem HalfPlane.annihilated_euler {A : B} {M : ℝ} {m : ℕ}
    (hA : HalfPlane A M) (hann : Annihilated A m) {h : ℝ} (hh : 0 < h) :
    Annihilated (euler A h) m := by
  obtain ⟨p, hp0, hdeg, heval⟩ := hann
  let d := p.natDegree
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨hinv1, hinv2⟩ := hA.euler_inv hh
  let T := euler A h
  have hcomm : Commute A T := by
    have h1 : (1 - (h : ℂ) • A) * T = T * (1 - (h : ℂ) • A) := hinv2.trans hinv1.symm
    have h2 : T - (h : ℂ) • (A * T) = T - (h : ℂ) • (T * A) := by
      simpa [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] using h1
    have h3 : (h : ℂ) • (A * T) = (h : ℂ) • (T * A) := by
      have := congrArg (fun x => T - x) h2
      simpa using this
    have h4 : (h : ℂ)⁻¹ • ((h : ℂ) • (A * T)) = (h : ℂ)⁻¹ • ((h : ℂ) • (T * A)) :=
      congrArg (fun x => (h : ℂ)⁻¹ • x) h3
    rw [smul_smul, smul_smul, inv_mul_cancel₀ h0, one_smul, one_smul] at h4
    exact h4
  have hAT : (h : ℂ) • (A * T) = T - 1 := by
    have h1 : T - (h : ℂ) • (A * T) = 1 := by
      simpa [sub_mul, one_mul, smul_mul_assoc] using hinv2
    have := congrArg (fun x => x + (h : ℂ) • (A * T) - 1) h1
    simpa using this.symm
  let q : ℂ[X] := ∑ j ∈ Finset.range (d + 1),
    C (p.coeff j * (h : ℂ) ^ (d - j)) * (X - 1) ^ j * X ^ (d - j)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro hq0
    have hinf : ({w : ℂ | w ≠ 0}).Infinite := by
      have hset : ({w : ℂ | w ≠ 0}) = (Set.univ : Set ℂ) \ {0} := by ext w; simp
      rw [hset]
      exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hroots : ∀ w : ℂ, w ≠ 0 → p.eval ((w - 1) / ((h : ℂ) * w)) = 0 := by
      intro w hw
      have hqw : q.eval w = 0 := by rw [hq0, eval_zero]
      have hsum : q.eval w = ((h : ℂ) * w) ^ d * p.eval ((w - 1) / ((h : ℂ) * w)) := by
        rw [eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_self d), Finset.mul_sum]
        change evalRingHom w q = _
        simp only [q, map_sum, map_mul, map_pow, map_sub, map_one, coe_evalRingHom,
          eval_C, eval_X]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hhw : (h : ℂ) * w ≠ 0 := mul_ne_zero h0 hw
        rw [div_pow, ← mul_assoc, mul_comm (((h : ℂ) * w) ^ d) (p.coeff j), mul_assoc,
          mul_div_assoc', ← pow_sub_mul_pow ((h : ℂ) * w) hj', mul_pow]
        field_simp [hhw]
      rw [hsum] at hqw
      exact (mul_eq_zero.mp hqw).resolve_left (pow_ne_zero d (mul_ne_zero h0 hw))
    have hinj : Set.InjOn (fun w : ℂ => (w - 1) / ((h : ℂ) * w)) {w : ℂ | w ≠ 0} := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : (h : ℂ) * w₁ ≠ 0 := mul_ne_zero h0 hw₁
      have h2 : (h : ℂ) * w₂ ≠ 0 := mul_ne_zero h0 hw₂
      rw [div_eq_div_iff h1 h2] at heq
      have : (h : ℂ) * (w₁ - w₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)
    have himg : ((fun w : ℂ => (w - 1) / ((h : ℂ) * w)) '' {w : ℂ | w ≠ 0}).Infinite :=
      hinf.image hinj
    have hsub : (fun w : ℂ => (w - 1) / ((h : ℂ) * w)) '' {w : ℂ | w ≠ 0} ⊆
        (p.roots.toFinset : Set ℂ) := by
      rintro _ ⟨w, hw, rfl⟩
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr (hroots w hw)))
    exact himg ((p.roots.toFinset.finite_toSet).subset hsub)
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    dsimp only [Function.comp_apply]
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (C (p.coeff j * (h : ℂ) ^ (d - j)) * (X - 1 : ℂ[X]) ^ j * X ^ (d - j)).natDegree ≤
        (C (p.coeff j * (h : ℂ) ^ (d - j)) * (X - 1 : ℂ[X]) ^ j).natDegree +
          (X ^ (d - j) : ℂ[X]).natDegree :=
      natDegree_mul_le
    have h2 : (C (p.coeff j * (h : ℂ) ^ (d - j)) * (X - 1 : ℂ[X]) ^ j).natDegree ≤
        ((X - 1 : ℂ[X]) ^ j).natDegree :=
      natDegree_C_mul_le _ _
    have h3 : ((X - 1 : ℂ[X]) ^ j).natDegree ≤ j := by
      refine (natDegree_pow_le).trans ?_
      have hX1 : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
      rw [hX1, mul_one]
    have h4 : (X ^ (d - j) : ℂ[X]).natDegree ≤ d - j := by simp
    omega
  · have hsum : aeval T q = ((h : ℂ) • T) ^ d * aeval A p := by
      rw [aeval_eq_sum_range' (n := d + 1) (Nat.lt_succ_self d), Finset.mul_sum]
      simp only [q, map_sum, map_mul, aeval_C, map_pow, map_sub, aeval_X, map_one]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdj : (d - j) + j = d := Nat.sub_add_cancel hj'
      have hcommTA : Commute ((h : ℂ) • T) A := hcomm.symm.smul_left (h : ℂ)
      have hTA : ((h : ℂ) • T) * A = T - 1 := by
        rw [smul_mul_assoc, hcomm.symm.eq, hAT]
      have hTpow : ((h : ℂ) • T) ^ d * A ^ j =
          ((h : ℂ) ^ (d - j) • T ^ (d - j)) * (T - 1) ^ j := by
        rw [← hdj, pow_add, mul_assoc, ← hcommTA.mul_pow j, hTA, smul_pow, Nat.add_sub_cancel]
      have hcommT : Commute (T ^ (d - j)) ((T - 1) ^ j) :=
        ((Commute.refl T).sub_right (Commute.one_right T)).pow_left (d - j) |>.pow_right j
      have hTpow2 : ((h : ℂ) • T) ^ d * A ^ j =
          (h : ℂ) ^ (d - j) • ((T - 1) ^ j * T ^ (d - j)) := by
        rw [hTpow, smul_mul_assoc, hcommT.eq]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, hTpow2, smul_smul, smul_pow, one_pow, smul_mul_assoc, one_mul,
        smul_smul, smul_mul_assoc, mul_comm, one_mul, smul_mul_assoc]
    rw [hsum, heval, mul_zero]

omit [NormedAlgebra ℂ B] in
private theorem pow_sub_le [NormOneClass B] (a b : B) {c : ℝ} (hc : 1 ≤ c) (ha : ‖a‖ ≤ c)
    (hb : ‖b‖ ≤ c) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * c ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [he]
    have h1 : ‖a ^ n‖ ≤ c ^ n := (norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)
    have hc0 : 0 ≤ c := by linarith
    calc
      _ ≤ c ^ n * ‖a - b‖ + (n * c ^ n * ‖a - b‖) * c :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))))
      _ ≤ c ^ (n + 1) * ‖a - b‖ + (n * c ^ n * ‖a - b‖) * c := by
        gcongr
        · omega
      _ = _ := by push_cast; ring

theorem euler_limit [NormOneClass B] [CompleteSpace B] (X : B) :
    Tendsto (fun N : ℕ => (1 + ((N : ℂ))⁻¹ • X) ^ N) atTop (𝓝 (NormedSpace.exp X)) := by
  let a := fun N : ℕ => NormedSpace.exp (((N : ℂ))⁻¹ • X)
  let b := fun N : ℕ => 1 + ((N : ℂ))⁻¹ • X
  let e := fun N : ℕ => ‖a N - b N‖
  have hs : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ • X) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const X
  have ho : (fun N : ℕ => a N - b N) =o[atTop] (fun N : ℕ => ((N : ℂ))⁻¹ • X) := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := B)).isLittleO.comp_tendsto hs
    refine h.congr (fun N => ?_) (fun N => ?_)
    · simp [a, b, NormedSpace.exp_zero]; abel
    · simp
  have he : Tendsto (fun N : ℕ => (N : ℝ) * e N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp : 0 < ε / (‖X‖ + 1) := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((ho.def hp).and (eventually_gt_atTop 0))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N hN
    have h2' : (0 : ℝ) < N := by exact_mod_cast h2
    rw [norm_smul, norm_inv, Complex.norm_natCast] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h2'.le (norm_nonneg _))]
    calc
      _ ≤ (N : ℝ) * (ε / (‖X‖ + 1) * ((N : ℝ)⁻¹ * ‖X‖)) := mul_le_mul_of_nonneg_left h1 h2'.le
      _ = ε * (‖X‖ / (‖X‖ + 1)) := by field_simp
      _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * e N * Real.exp (‖X‖ + N * e N)) atTop (𝓝 0) := by
    simpa using he.mul ((Real.continuous_exp.tendsto _).comp (he.const_add ‖X‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let c := 1 + (N : ℝ)⁻¹ * ‖X‖ + e N
  have hx : 0 ≤ (N : ℝ)⁻¹ * ‖X‖ := by positivity
  have he0 : 0 ≤ e N := norm_nonneg _
  have hb : ‖b N‖ ≤ 1 + (N : ℝ)⁻¹ * ‖X‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one, norm_smul, norm_inv, Complex.norm_natCast]
  have ha : ‖a N‖ ≤ c := by
    have := norm_add_le (a N - b N) (b N)
    rw [sub_add_cancel] at this
    unfold c; change _ ≤ e N + _ at this; linarith
  have hh := pow_sub_le (a N) (b N) (c := c) (by unfold c; linarith) ha
    (hb.trans (by unfold c; linarith)) N
  have hexp : a N ^ N = NormedSpace.exp X := by
    let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
    unfold a
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hNc,
      one_smul]
  rw [← hexp, norm_sub_rev]
  refine hh.trans ?_
  have hcN : c ^ N ≤ Real.exp (‖X‖ + N * e N) := by
    have h1 : c ≤ Real.exp ((N : ℝ)⁻¹ * ‖X‖ + e N) := by
      have := Real.add_one_le_exp ((N : ℝ)⁻¹ * ‖X‖ + e N)
      unfold c; linarith
    refine (pow_le_pow_left₀ (by unfold c; linarith) h1 N).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  calc
    _ ≤ (N : ℝ) * Real.exp (‖X‖ + N * e N) * e N := by gcongr
    _ = _ := by ring

/-- Any uniform bound for high powers of all Euler steps passes to `NormedSpace.exp (t • A)`. -/
theorem HalfPlane.exp_le [NormOneClass B] [CompleteSpace B] {A : B} {M C : ℝ}
    (hA : HalfPlane A M) (N₀ : ℕ)
    (hC : ∀ h : ℝ, 0 < h → ∀ N : ℕ, N₀ ≤ N → ‖euler A h ^ N‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ C := by
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let X := (t : ℂ) • A
  have hl := ((euler_limit (-X)).mul_const (NormedSpace.exp X)).norm.const_mul C
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero, norm_one, mul_one] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN
  have hN1 : 0 < N := (le_max_left _ _).trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hh : 0 < t / N := by positivity
  obtain ⟨h1, h2⟩ := hA.euler_inv hh
  have hb : (1 : B) + ((N : ℂ))⁻¹ • (-X) = 1 - ((t / N : ℝ) : ℂ) • A := by
    unfold X
    rw [smul_neg, smul_smul, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  rw [hb]
  have hc : Commute (euler A (t / N)) (1 - ((t / N : ℝ) : ℂ) • A) := h1.trans h2.symm
  calc
    ‖NormedSpace.exp X‖ =
        ‖euler A (t / N) ^ N * ((1 - ((t / N : ℝ) : ℂ) • A) ^ N * NormedSpace.exp X)‖ := by
      rw [← mul_assoc, ← hc.mul_pow, h1, one_pow, one_mul]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hC _ hh N ((le_max_right _ _).trans hN)) (norm_nonneg _))

end HalfPlane

end Nikolski
