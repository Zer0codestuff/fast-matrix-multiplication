import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! An explicit degree-four polynomial gauge is recovered from four
fixed projective reference directions. No fraction-field inverse of
the moving frame is needed: use its adjugate and the fixed inverse
of the reference frame. -/
noncomputable section
open scoped Matrix BigOperators
namespace M3Atoms
open Matrix
variable {K : Type*} [Field K]

def frameGauge {R : Type*} [CommRing R]
    (F : Matrix (Fin 3) (Fin 3) R) (f : Fin 3→R)
    (bInv : Fin 3→R) (Vinv : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  F*Matrix.diagonal (fun j=>(F.adjugate.mulVec f) j*bInv j)*Vinv

/-- Under any invertible projective transformation matching the
three basis references and the fourth general-position reference,
the explicit frame gauge equals a nonzero scalar times that map. -/
theorem frameGauge_eq_scalar
    (A V F : Matrix (Fin 3) (Fin 3) K) (f b sigma : Fin 3→K) (s : K)
    (hA : A.det≠0) (hV : V.det≠0) (hb : ∀ i,b i≠0)
    (hsigma : ∀ i,sigma i≠0) (hs : s≠0)
    (hF : F=A*V*Matrix.diagonal sigma)
    (hf : f=s•A.mulVec (V.mulVec b)) :
    ∃ c : K,c≠0 ∧ frameGauge F f (fun i=>(b i)⁻¹) V⁻¹=c•A := by
  have hFd : F.det≠0 := by
    rw [hF,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hA hV) (Finset.prod_ne_zero_iff.mpr fun i _=>hsigma i)
  let c := F.det*s
  have hc : c≠0 := mul_ne_zero hFd hs
  let d : Fin 3→K := fun j=>c*(b j/sigma j)
  have he : F.mulVec d=F.det•f := by
    rw [hF,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hf,smul_smul]
    have hD : (Matrix.diagonal sigma).mulVec d=c•b := by
      funext i
      rw [Matrix.mulVec_diagonal]
      change sigma i*(c*(b i/sigma i))=c*b i
      field_simp [hsigma i] <;> ring
    rw [hD,Matrix.mulVec_smul,Matrix.mulVec_smul]
    simp only [c,hF]
  have hAdj : F.adjugate.mulVec f=d := by
    apply Matrix.mulVec_injective_of_det_ne_zero hFd
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,he]
  have hDiag : Matrix.diagonal sigma*Matrix.diagonal (fun j=>d j*(b j)⁻¹)=c•(1 : Matrix (Fin 3) (Fin 3) K) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Pi.mul_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      change sigma i*(c*(b i/sigma i)*(b i)⁻¹)=c
      field_simp [hb i,hsigma i] <;> ring
    · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  use c,hc
  calc
    frameGauge F f (fun i=>(b i)⁻¹) V⁻¹ =
        (A*V)*(Matrix.diagonal sigma*Matrix.diagonal (fun j=>d j*(b j)⁻¹))*V⁻¹ := by
      unfold frameGauge
      rw [hAdj,hF]
      simp only [Matrix.mul_assoc]
    _ = c•A := by rw [hDiag,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),Matrix.mul_one]

set_option pp.fullNames true
#print axioms frameGauge_eq_scalar
end M3Atoms
