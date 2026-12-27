import Kreiss.SingleCircle
import Kreiss.ScalarCore
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Charpoly.Basic

noncomputable section
namespace Kreiss
open Polynomial
open scoped ENNReal Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

def Annihilated (A : B) (n : ℕ) := ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval A p = 0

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
  have hex : ∃ d, Annihilated A d := ⟨n,h⟩
  obtain ⟨p,hp,hd,he⟩ := Nat.find_spec hex
  refine ⟨p,hp,hd.trans (Nat.find_min' hex h),he,?_⟩
  intro z hz hzero
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from hzero)
  rw [hq] at hp hd he
  have hq0 := right_ne_zero_of_mul hp
  rw [natDegree_mul (X_sub_C_ne_zero z) hq0,natDegree_X_sub_C] at hd
  rw [map_mul,map_sub,aeval_X,aeval_C] at he
  have hu : IsUnit (A - algebraMap ℂ B z) := by
    rw [← neg_sub]
    exact IsUnit.neg hz
  have hh := Nat.find_min' hex
    (show Annihilated A q.natDegree from ⟨q,hq0,le_rfl,hu.mul_right_eq_zero.mp he⟩)
  omega

def gen (A : B) (w : ℂ) := (1 - w • A)⁻¹ʳ

private theorem gen_step (A : B) (φ : B →L[ℂ] ℂ) {w : ℂ} (hw : IsUnit (1 - w • A)) (x : B) :
    φ (gen A w * x) = φ x + w * φ (gen A w * (A * x)) := by
  have hh : gen A w * (1 - w • A) = 1 := Ring.inverse_mul_cancel _ hw
  have he := congrArg (fun y => φ (y*x)) hh
  simp only [mul_sub,mul_one,sub_mul,one_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
    map_sub,map_smul,smul_eq_mul] at he
  exact sub_eq_iff_eq_add.mp he

/-- Horner recurrence with the residual term retained until the last step. -/
theorem horner (A : B) (φ : B →L[ℂ] ℂ) (d : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ d) :
    ∃ P Q : ℂ[X], P.natDegree ≤ d-1 ∧ Q.natDegree ≤ d ∧ Q.eval 0 = p.coeff d ∧
      (∀ w : ℂ, w ≠ 0 → Q.eval w = w^d * p.eval w⁻¹) ∧
      ∀ w : ℂ, IsUnit (1-w • A) →
        Q.eval w * φ (gen A w) = P.eval w + w^d * φ (gen A w * aeval A p) := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hd]
    refine ⟨0,C (p.coeff 0),by simp,by simp,by simp,fun w _ => by simp,?_⟩
    intro w _
    simp [Algebra.algebraMap_eq_smul_one]
  | succ d ih =>
    obtain ⟨P,Q,hp,hq,h0,he,hg⟩ := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    refine ⟨P + C (φ (aeval A p.divX))*X^d, Q + C (p.coeff 0)*X^(d+1),
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_C_mul_X_pow_le _ _)),
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_C_mul_X_pow_le _ _)),
      by simp [h0,coeff_divX], ?_, ?_⟩
    · intro w hw
      have hh := congrArg (eval w⁻¹) (X_mul_divX_add p)
      simp only [eval_add,eval_mul,eval_X,eval_C] at hh
      rw [eval_add, he w hw, eval_mul,eval_C,eval_pow,eval_X,← hh,pow_succ]
      field_simp
    · intro w hw
      have hh := congrArg (aeval A) (X_mul_divX_add p)
      simp only [map_add,map_mul,aeval_X,aeval_C] at hh
      simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      rw [add_mul,hg w hw,gen_step A φ hw,← hh,Algebra.algebraMap_eq_smul_one,
        mul_add (gen A w),mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul,pow_succ]
      ring

theorem rational_gen [CompleteSpace B] {A : B} {n : ℕ} (h : Annihilated A n)
    (φ : B →L[ℂ] ℂ) {R : ℝ} (hr : 0 < R) (hs : spectralRadius ℂ A < ENNReal.ofReal R) :
    ∃ P Q : ℂ[X], P.natDegree ≤ n-1 ∧ Q.natDegree ≤ n ∧ Regular Q ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → rat P Q w = φ (gen (((R:ℂ)⁻¹) • A) w) := by
  obtain ⟨p,hp,hd,he,hz⟩ := h.minimal
  obtain ⟨P,Q,hP,hQ,h0,hq,hg⟩ := horner A φ _ p le_rfl
  let T := C (R:ℂ)⁻¹ * X
  have ht : T.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖T.eval w‖ₑ < (spectralRadius ℂ A)⁻¹ := by
    rw [← ofReal_norm]
    have he' : ‖T.eval w‖ ≤ R⁻¹ := by
      simp only [T,eval_mul,eval_C,eval_X,norm_mul,norm_inv,Complex.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (by positivity) hw
    refine (ENNReal.ofReal_le_ofReal he').trans_lt ?_
    rwa [ENNReal.ofReal_inv_of_pos hr, ENNReal.inv_lt_inv]
  have hreg : Regular (Q.comp T) := by
    intro w hw
    rw [eval_comp]
    by_cases hw0 : T.eval w = 0
    · rw [hw0,h0,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp
    rw [hq _ hw0]
    exact mul_ne_zero (pow_ne_zero _ hw0) (hz _ (spectrum.mem_resolventSet_of_spectralRadius_lt
      (by simpa [hw0] using ENNReal.inv_lt_inv' (hl w hw))))
  refine ⟨P.comp T,Q.comp T,?_,?_,hreg,?_⟩
  · rw [natDegree_comp]; exact (Nat.mul_le_mul_left _ ht |>.trans_eq (mul_one _)).trans (by omega)
  · rw [natDegree_comp]; exact (Nat.mul_le_mul_left _ ht |>.trans_eq (mul_one _)).trans (by omega)
  intro w hw
  have hh := hg _ (isUnit_one_sub_smul_of_lt_inv_spectralRadius (hl w hw))
  rw [he,mul_zero,map_zero,mul_zero,add_zero] at hh
  rw [rat,div_eq_iff (hreg w hw),eval_comp,eval_comp,← hh,mul_comm]
  simp only [gen,T,eval_mul,eval_C,eval_X,smul_smul]
  rw [mul_comm w]
end Kreiss
