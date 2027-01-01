import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Normalized five-dimensional rank-one locus: elementary offdiagonal
pencil cycle identity, unique completion, and explicit quadratic curve.
No algebraic-geometric degree or separability assertion. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]

abbrev MatThree (K:Type*) := Matrix (Fin 3) (Fin 3) K

def offPencil (x y:Fin 3→K) (l m:K) : MatThree K :=
  fun i j=>l+m*x i*y j

def cycleDifference (M:MatThree K) : K :=
  M 0 1*M 1 2*M 2 0-M 0 2*M 2 1*M 1 0

def cycleLinearCoefficient (x y:Fin 3→K) : K :=
  x 0*y 1+x 1*y 2+x 2*y 0-x 0*y 2-x 2*y 1-x 1*y 0

def cycleQuadraticCoefficient (x y:Fin 3→K) : K :=
  x 0*y 1*x 1*y 2+x 0*y 1*x 2*y 0+x 1*y 2*x 2*y 0-
    x 0*y 2*x 2*y 1-x 0*y 2*x 1*y 0-x 2*y 1*x 1*y 0

theorem cycle_pencil_factor (x y:Fin 3→K) (l m:K) :
    cycleDifference (offPencil x y l m)=
      l*m*(l*cycleLinearCoefficient x y+m*cycleQuadraticCoefficient x y) := by
  unfold cycleDifference offPencil cycleLinearCoefficient cycleQuadraticCoefficient
  ring

theorem cycle_rankone (a b:Fin 3→K) : cycleDifference (Matrix.vecMulVec a b)=0 := by
  simp only [cycleDifference,Matrix.vecMulVec_apply]
  ring

theorem rankone_completion_unique (a b c d:Fin 3→K)
    (hn:∀ i j,i≠j→a i*b j≠0)
    (he:∀ i j,i≠j→a i*b j=c i*d j) :
    Matrix.vecMulVec a b=Matrix.vecMulVec c d := by
  ext i j
  change a i*b j=c i*d j
  by_cases hij:i=j
  · subst j
    let j:Fin 3 := i+1
    let k:Fin 3 := i+2
    have hij:i≠j := by fin_cases i <;> decide
    have hki:k≠i := by fin_cases i <;> decide
    have hkj:k≠j := by fin_cases i <;> decide
    apply mul_right_cancel₀ (hn k j hkj)
    calc
      _=(a i*b j)*(a k*b i) := by ring
      _=(c i*d j)*(c k*d i) := by rw [he i j hij,he k i hki]
      _=(c i*d i)*(c k*d j) := by ring
      _=(c i*d i)*(a k*b j) := by rw [←he k j hkj]
  · exact he i j hij

def completionLeft (M:MatThree K) : Fin 3→K :=
  ![M 0 1*M 0 2,M 0 1*M 1 2,M 0 2*M 2 1]

def completionRight (M:MatThree K) : Fin 3→K :=
  ![M 1 0*M 0 2,M 0 1*M 1 2,M 0 2*M 1 2]

def completionScale (M:MatThree K) : K := M 0 1*M 0 2*M 1 2

theorem completion_offDiagonal (M:MatThree K) (h:cycleDifference M=0) :
    ∀ i j:Fin 3,i≠j →
      completionLeft M i*completionRight M j=completionScale M*M i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change (M 0 1*M 0 2)*(M 0 1*M 1 2)=M 0 1*M 0 2*M 1 2*M 0 1
    ring
  · change (M 0 1*M 0 2)*(M 0 2*M 1 2)=M 0 1*M 0 2*M 1 2*M 0 2
    ring
  · change (M 0 1*M 1 2)*(M 1 0*M 0 2)=M 0 1*M 0 2*M 1 2*M 1 0
    ring
  · exact False.elim (hij rfl)
  · change (M 0 1*M 1 2)*(M 0 2*M 1 2)=M 0 1*M 0 2*M 1 2*M 1 2
    ring
  · change (M 0 2*M 2 1)*(M 1 0*M 0 2)=M 0 1*M 0 2*M 1 2*M 2 0
    simp only [cycleDifference,sub_eq_zero] at h
    calc
      _ = M 0 2*(M 0 2*M 2 1*M 1 0) := by ring
      _ = M 0 2*(M 0 1*M 1 2*M 2 0) := by rw [←h]
      _ = _ := by ring
  · change (M 0 2*M 2 1)*(M 0 1*M 1 2)=M 0 1*M 0 2*M 1 2*M 2 1
    ring
  · exact False.elim (hij rfl)

theorem completion_offDiagonal_nonzero (M:MatThree K)
    (hn:∀ i j:Fin 3,i≠j→M i j≠0)
    (h:cycleDifference M=0) (i j:Fin 3) (hij:i≠j) :
    completionLeft M i*completionRight M j≠0 := by
  rw [completion_offDiagonal M h i j hij]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn 0 1 (by decide))
    (hn 0 2 (by decide))) (hn 1 2 (by decide))) (hn i j hij)

/-- If two different nonzero finite pencil parameters are rank-one
offdiagonal completions, the cycle polynomial is identically zero. -/
theorem two_nonzero_roots_forces_cycle_zero (x y:Fin 3→K)
    (t u:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (h1:cycleDifference (offPencil x y 1 t)=0)
    (h2:cycleDifference (offPencil x y 1 u)=0) :
    ∀ l m:K,cycleDifference (offPencil x y l m)=0 := by
  rw [cycle_pencil_factor] at h1 h2
  simp only [one_mul] at h1 h2
  have h1' := (mul_eq_zero.mp h1).resolve_left ht
  have h2' := (mul_eq_zero.mp h2).resolve_left hu
  let A:=cycleLinearCoefficient x y
  let B:=cycleQuadraticCoefficient x y
  change A+t*B=0 at h1'
  change A+u*B=0 at h2'
  have hd:(t-u)*B=0 := by
    calc
      (t-u)*B=(A+t*B)-(A+u*B) := by ring
      _=0 := by rw [h1',h2',sub_self]
  have hB:B=0 := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr htu)
  have hA:A=0 := by simpa [hB] using h1'
  intro l m
  rw [cycle_pencil_factor]
  change l*m*(l*A+m*B)=0
  simp [hA,hB]

#print axioms cycle_pencil_factor
#print axioms cycle_rankone
#print axioms rankone_completion_unique
#print axioms completion_offDiagonal
#print axioms completion_offDiagonal_nonzero
#print axioms two_nonzero_roots_forces_cycle_zero
end M3Integration
