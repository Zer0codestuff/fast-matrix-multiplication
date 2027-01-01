import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
/-! An explicit binary projectivity acts linearly on the quadratic
Veronese conic. The formula uses no division by two and is valid in
all characteristics. This transports fixed curve parameters into the
left conic gauge. -/
open scoped Matrix
namespace M3Atoms
open Matrix
variable {K : Type*} [Field K]

def affineVeronese (t : K) : Fin 3→K := ![1,t,t^2]
def quadraticGaugeChange (a b c e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a^2,2*a*b,b^2; a*c,a*e+b*c,b*e; c^2,2*c*e,e^2]

theorem quadraticGaugeChange_det (a b c e : K) :
    (quadraticGaugeChange a b c e).det=(a*e-b*c)^3 := by
  rw [Matrix.det_fin_three]
  simp [quadraticGaugeChange]
  ring

theorem quadraticGaugeChange_mulVec (a b c e t : K) (h : a+b*t≠0) :
    (quadraticGaugeChange a b c e).mulVec (affineVeronese t)=
      (a+b*t)^2•affineVeronese ((c+e*t)/(a+b*t)) := by
  ext i
  fin_cases i <;> simp [quadraticGaugeChange,affineVeronese,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  all_goals have h':t*b+a≠0:=by simpa [add_comm,mul_comm] using h
  all_goals field_simp [h,h'] <;> ring_nf <;> field_simp [h'] <;> ring

/-- Absorb any change of the parameter line into the invertible left
physical matrix, preserving all nonzero evaluation multipliers. -/
theorem affineVeronese_reparameterize
    {I : Type*} (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det≠0)
    (t t' z : I→K) (a b c e : K) (hdet : a*e-b*c≠0)
    (ht : ∀ i,(a+b*t i)≠0 ∧ t' i=(c+e*t i)/(a+b*t i))
    (hz : ∀ i,z i≠0) (u : I→Fin 3→K)
    (hu : ∀ i,u i=z i•A.mulVec (affineVeronese (t' i))) :
    ∃ B : Matrix (Fin 3) (Fin 3) K,∃ w : I→K,
      B.det≠0∧(∀ i,w i≠0)∧
      ∀ i,u i=w i•B.mulVec (affineVeronese (t i)) := by
  let M := quadraticGaugeChange a b c e
  let B := A*M
  let w : I→K := fun i=>z i/(a+b*t i)^2
  have hB : B.det≠0 := by
    change (A*M).det≠0
    rw [Matrix.det_mul,quadraticGaugeChange_det]
    exact mul_ne_zero hA (pow_ne_zero _ hdet)
  refine ⟨B,w,hB,(fun i=>div_ne_zero (hz i) (pow_ne_zero _ (ht i).1)),?_⟩
  intro i
  rw [hu i,(ht i).2]
  change z i•A.mulVec (affineVeronese ((c+e*t i)/(a+b*t i)))=
    (z i/(a+b*t i)^2)•(A*M).mulVec (affineVeronese (t i))
  rw [←Matrix.mulVec_mulVec,quadraticGaugeChange_mulVec a b c e (t i) (ht i).1,Matrix.mulVec_smul,smul_smul]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (ht i).1)]

set_option pp.fullNames true
#print axioms quadraticGaugeChange_det
#print axioms quadraticGaugeChange_mulVec
#print axioms affineVeronese_reparameterize
end M3Atoms
