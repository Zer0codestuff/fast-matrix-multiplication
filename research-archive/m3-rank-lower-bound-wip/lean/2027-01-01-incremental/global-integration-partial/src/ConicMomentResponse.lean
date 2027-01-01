import MomentNumerator
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
/-! The generating function identity for conic-direction groups,
written entirely with polynomial numerators. The kernel substitution
and response determinant argument need no fraction-field API. -/
open scoped BigOperators Matrix Polynomial
namespace M3Atoms
open Polynomial
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Initial moments let the quadratic conic parameter pass from
individual node values to the variable X in the numerator. -/
theorem conic_moment_numerator_identity (t : I→K) (w : Fin 3→I→K)
    (hm : ∀ j : Fin 3,∀ k : ℕ,k<j.val→∑ i,w j i*(t i)^k=0) :
    (∑ j : Fin 3,X^j.val*momentNumerator t (w j) 0)=
      momentNumerator t (fun i=>∑ j : Fin 3,w j i*(t i)^j.val) 0 := by
  have he : (∑ j : Fin 3,X^j.val*momentNumerator t (w j) 0)=∑ j : Fin 3,momentNumerator t (w j) j.val := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (momentNumerator_shift t (w j) j.val (hm j)).symm
  rw [he]
  unfold momentNumerator
  simp only [pow_zero,mul_one,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

/-- If the node-weight output is a linear combination of two fixed
response vectors, its polynomial numerator is the same combination
of the two scalar numerators. -/
theorem momentNumerator_two_linear (t x y : I→K) (a b : K) :
    momentNumerator t (fun i=>x i*a+y i*b) 0=
      C a*momentNumerator t x 0+C b*momentNumerator t y 0 := by
  unfold momentNumerator
  simp only [pow_zero,mul_one,map_add,map_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The native three-coordinate response identity after clearing all
common node denominators. -/
theorem conic_response_numerator_identity
    (t : I→K) (B : I→Matrix (Fin 2) (Fin 3) K)
    (T : Matrix (Fin 3) (Fin 3) K) (x y : I→K) (a b : Fin 2→K)
    (hm : ∀ r k,∀ l : ℕ,l<2→∑ i,B i r k*(t i)^l=0)
    (hresp : ∀ i r,∑ k : Fin 3,(B i*T) r k*(t i)^k.val=x i*a r+y i*b r) :
    let R : Matrix (Fin 2) (Fin 3) K[X] := fun r k=>momentNumerator t (fun i=>B i r k) 0
    ∀ r,(R*T.map C).mulVec (![1,X,X^2] : Fin 3→K[X]) r =
      momentNumerator t x 0*C (a r)+momentNumerator t y 0*C (b r) := by
  intro R r
  let w : Fin 3→I→K := fun k i=>(B i*T) r k
  have hw (k : Fin 3) (l : ℕ) (hl : l<k.val) : ∑ i,w k i*(t i)^l=0 := by
    have hl2 : l<2 := by omega
    change (∑ i,(B i*T) r k*(t i)^l)=0
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s hs
    calc
      _ = T s k*(∑ i,B i r s*(t i)^l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hm r s l hl2,mul_zero]
  have hRT (k : Fin 3) : (R*T.map C) r k=momentNumerator t (w k) 0 := by
    change (∑ s,momentNumerator t (fun i=>B i r s) 0*C (T s k))=_
    unfold momentNumerator
    simp only [pow_zero,mul_one,Finset.sum_mul,w,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro s hs
    ring
  change (∑ k,(R*T.map C) r k*(![1,X,X^2] : Fin 3→K[X]) k)=_
  simp_rw [hRT]
  have he (k : Fin 3) : (![1,X,X^2] : Fin 3→K[X]) k=X^k.val := by fin_cases k <;> simp
  simp_rw [he,mul_comm (momentNumerator t (w _) 0)]
  rw [conic_moment_numerator_identity t w hw]
  have hval : (fun i=>∑ k : Fin 3,w k i*(t i)^k.val)=fun i=>x i*a r+y i*b r := funext fun i=>hresp i r
  rw [hval,momentNumerator_two_linear]
  ring

/-- Kernel substitution for a polynomial linear combination of fixed
test matrices. A nonzero pair of scalar numerators forces the
response determinant on that kernel curve to vanish identically. -/
theorem polynomial_kernel_response_det_zero
    {L : Type*} [Fintype L]
    (R : Matrix (Fin 2) (Fin 3) K[X])
    (v : L→Fin 3→K[X]) (F G : L→Fin 2→K[X])
    (u : L→K[X]) (x y : K[X])
    (hxy : x≠0∨y≠0)
    (hresp : ∀ l,R.mulVec (v l)=x • F l+y • G l)
    (hker : (∑ l,u l • v l)=0) :
    (∑ l,u l*F l 0)*(∑ l,u l*G l 1)-
      (∑ l,u l*F l 1)*(∑ l,u l*G l 0)=0 := by
  have hz : (∑ l,u l • (x • F l+y • G l))=0 := by
    have hh := congrArg (Matrix.mulVecLin R) hker
    simp only [map_sum,map_smul,map_zero,Matrix.mulVecLin_apply] at hh
    simpa only [hresp] using hh
  have hr (k : Fin 2) : x*(∑ l,u l*F l k)+y*(∑ l,u l*G l k)=0 := by
    have hh := congrFun hz k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.zero_apply] at hh
    calc
      _ = ∑ l,u l*(x*F l k+y*G l k) := by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = 0 := hh
  let d := (∑ l,u l*F l 0)*(∑ l,u l*G l 1)-(∑ l,u l*F l 1)*(∑ l,u l*G l 0)
  have hx : x*d=0 := by
    calc
      _=(∑ l,u l*G l 1)*(x*(∑ l,u l*F l 0)+y*(∑ l,u l*G l 0))-
        (∑ l,u l*G l 0)*(x*(∑ l,u l*F l 1)+y*(∑ l,u l*G l 1)):=by dsimp [d];ring
      _=0:=by rw [hr 0,hr 1,mul_zero,mul_zero,sub_zero]
  have hy : y*d=0 := by
    calc
      _=(∑ l,u l*F l 0)*(x*(∑ l,u l*F l 1)+y*(∑ l,u l*G l 1))-
        (∑ l,u l*F l 1)*(x*(∑ l,u l*F l 0)+y*(∑ l,u l*G l 0)):=by dsimp [d];ring
      _=0:=by rw [hr 1,hr 0,mul_zero,mul_zero,sub_zero]
  rcases hxy with h|h
  · exact (mul_eq_zero.mp hx).resolve_left h
  · exact (mul_eq_zero.mp hy).resolve_left h

#print axioms conic_moment_numerator_identity
#print axioms momentNumerator_two_linear
#print axioms conic_response_numerator_identity
#print axioms polynomial_kernel_response_det_zero
end M3Atoms
