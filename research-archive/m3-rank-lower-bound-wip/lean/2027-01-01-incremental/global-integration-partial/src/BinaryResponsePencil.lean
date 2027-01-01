import PolynomialResponseMultiplicity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-! Three distinct singular sites in a linear 2×2 pencil force
the entire pencil to be singular, with the homogeneous coefficient
at infinity also zero. This is the exact Hankel rank-five
short-kernel response restriction. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Polynomial
variable {F:Type*} [Field F]

def binaryDetPolynomial (A B:Matrix (Fin 2) (Fin 2) F):F[X] :=
  C A.det+C (A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0)*X+C B.det*X^2

theorem binaryDetPolynomial_eval (A B:Matrix (Fin 2) (Fin 2) F) (t:F):
    (binaryDetPolynomial A B).eval t=(A+t • B).det := by
  simp [binaryDetPolynomial,Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem binaryDetPolynomial_degree (A B:Matrix (Fin 2) (Fin 2) F):
    (binaryDetPolynomial A B).natDegree≤2 := by
  unfold binaryDetPolynomial
  let c:=A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0
  have h0:(C A.det).natDegree≤2:=by simp
  have h1:(C c*X).natDegree≤2:= (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2:(C B.det*X^2).natDegree≤2:= (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h01:(C A.det+C c*X).natDegree≤2:=(natDegree_add_le_of_le h0 h1).trans (max_self _).le
  exact (natDegree_add_le_of_le h01 h2).trans (max_self _).le

theorem binaryDetPolynomial_three_roots (A B:Matrix (Fin 2) (Fin 2) F)
    (t:Fin 3→F) (ht:Function.Injective t) (h:∀ j,(A+t j • B).det=0):
    binaryDetPolynomial A B=0 := by
  by_contra hp
  have hh:=weighted_root_count (binaryDetPolynomial A B) hp t ht (fun _=>1)
    (fun _=>by decide) (fun j=>by
      rw [pow_one]
      apply dvd_iff_isRoot.mpr
      change (binaryDetPolynomial A B).eval (t j)=0
      rw [binaryDetPolynomial_eval,h])
  simp at hh
  have hd:=binaryDetPolynomial_degree A B
  omega

theorem binary_singular_pencil_all (A B:Matrix (Fin 2) (Fin 2) F)
    (t:Fin 3→F) (ht:Function.Injective t) (h:∀ j,(A+t j • B).det=0):
    ∀ x y:F,(x • A+y • B).det=0 := by
  have hp:=binaryDetPolynomial_three_roots A B t ht h
  have ha:A.det=0:=by
    have hh:=congrArg (fun p:F[X]=>p.coeff 0) hp
    simpa [binaryDetPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_C_mul_X_pow] using hh
  have hb:B.det=0:=by
    have hh:=congrArg (fun p:F[X]=>p.coeff 2) hp
    simpa [binaryDetPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_C_mul_X_pow] using hh
  intro x y
  by_cases hx:x=0
  · rw [hx,zero_smul,zero_add,Matrix.det_smul,hb,mul_zero]
  · have hh:=congrArg (Polynomial.eval (y/x)) hp
    rw [binaryDetPolynomial_eval,Polynomial.eval_zero] at hh
    have he:x • (A+(y/x) • B)=x • A+y • B:=by
      rw [smul_add,smul_smul,show x*(y/x)=y from by field_simp [hx]]
    rw [←he,Matrix.det_smul,hh,mul_zero]

set_option pp.fullNames true
#print axioms binaryDetPolynomial_eval
#print axioms binaryDetPolynomial_degree
#print axioms binaryDetPolynomial_three_roots
#print axioms binary_singular_pencil_all
end M3Integration
