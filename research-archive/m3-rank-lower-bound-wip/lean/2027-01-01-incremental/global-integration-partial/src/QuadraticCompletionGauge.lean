import OffDiagonalConic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Explicit binary-quadratic parameterization arising from the normalized
off-diagonal cycle pencil. The full-rank condition can be certified by any
three independent sampled completion vectors. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]

def binaryQuadratic (l m:K) : Fin 3→K := ![l^2,l*m,m^2]

def leftQuadraticCoeffs (x y:Fin 3→K) : MatThree K :=
  ![![1,x 0*y 1+x 0*y 2,x 0*y 1*x 0*y 2],
    ![1,x 0*y 1+x 1*y 2,x 0*y 1*x 1*y 2],
    ![1,x 0*y 2+x 2*y 1,x 0*y 2*x 2*y 1]]

def rightQuadraticCoeffs (x y:Fin 3→K) : MatThree K :=
  ![![1,x 1*y 0+x 0*y 2,x 1*y 0*x 0*y 2],
    ![1,x 0*y 1+x 1*y 2,x 0*y 1*x 1*y 2],
    ![1,x 0*y 2+x 1*y 2,x 0*y 2*x 1*y 2]]

theorem leftQuadratic_mulVec (x y:Fin 3→K) (l m:K) :
    (leftQuadraticCoeffs x y).mulVec (binaryQuadratic l m)=
      completionLeft (offPencil x y l m) := by
  funext i
  fin_cases i <;> simp [leftQuadraticCoeffs,binaryQuadratic,completionLeft,offPencil,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem rightQuadratic_mulVec (x y:Fin 3→K) (l m:K) :
    (rightQuadraticCoeffs x y).mulVec (binaryQuadratic l m)=
      completionRight (offPencil x y l m) := by
  funext i
  fin_cases i <;> simp [rightQuadraticCoeffs,binaryQuadratic,completionRight,offPencil,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem linearEquiv_of_three_independent_images
    (f:(Fin 3→K)→ₗ[K](Fin 3→K))
    (z:Fin 3→Fin 3→K)
    (h:LinearIndependent K (fun j=>f (z j))) :
    ∃ L:(Fin 3→K)≃ₗ[K](Fin 3→K),L.toLinearMap=f := by
  classical
  have hle:Submodule.span K (Set.range fun j=>f (z j))≤f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨z j,rfl⟩
  have hr:=Submodule.finrank_mono hle
  rw [finrank_span_eq_card h,Fintype.card_fin] at hr
  have hfull : f.range=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact le_antisymm (by simpa using Submodule.finrank_le f.range) hr
  have hsurj:=LinearMap.range_eq_top.mp hfull
  have hker : f.ker=⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hh:=LinearMap.finrank_range_add_finrank_ker f
    rw [hfull,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker,hsurj⟩,rfl⟩

theorem completionLeft_quadraticGauge (x y l m:Fin 3→K)
    (h:LinearIndependent K (fun j=>completionLeft (offPencil x y (l j) (m j)))) :
    ∃ L:(Fin 3→K)≃ₗ[K](Fin 3→K),
      ∀ s t:K,L (binaryQuadratic s t)=completionLeft (offPencil x y s t) := by
  let f: (Fin 3→K)→ₗ[K](Fin 3→K):=Matrix.toLin' (leftQuadraticCoeffs x y)
  have hf : ∀ j:Fin 3,f (binaryQuadratic (l j) (m j))=
      completionLeft (offPencil x y (l j) (m j)) := fun j=>leftQuadratic_mulVec _ _ _ _
  have h' : LinearIndependent K (fun j=>f (binaryQuadratic (l j) (m j))) := by
    convert h using 1
    funext j
    exact hf j
  obtain ⟨L,hL⟩:=linearEquiv_of_three_independent_images f _ h'
  refine ⟨L,?_⟩
  intro s t
  change L.toLinearMap (binaryQuadratic s t)=_
  rw [hL]
  exact leftQuadratic_mulVec _ _ _ _

theorem completionRight_quadraticGauge (x y l m:Fin 3→K)
    (h:LinearIndependent K (fun j=>completionRight (offPencil x y (l j) (m j)))) :
    ∃ R:(Fin 3→K)≃ₗ[K](Fin 3→K),
      ∀ s t:K,R (binaryQuadratic s t)=completionRight (offPencil x y s t) := by
  let f: (Fin 3→K)→ₗ[K](Fin 3→K):=Matrix.toLin' (rightQuadraticCoeffs x y)
  have hf : ∀ j:Fin 3,f (binaryQuadratic (l j) (m j))=
      completionRight (offPencil x y (l j) (m j)) := fun j=>rightQuadratic_mulVec _ _ _ _
  have h' : LinearIndependent K (fun j=>f (binaryQuadratic (l j) (m j))) := by
    convert h using 1
    funext j
    exact hf j
  obtain ⟨R,hR⟩:=linearEquiv_of_three_independent_images f _ h'
  refine ⟨R,?_⟩
  intro s t
  change R.toLinearMap (binaryQuadratic s t)=_
  rw [hR]
  exact rightQuadratic_mulVec _ _ _ _

#print axioms leftQuadratic_mulVec
#print axioms rightQuadratic_mulVec
#print axioms linearEquiv_of_three_independent_images
#print axioms completionLeft_quadraticGauge
#print axioms completionRight_quadraticGauge
end M3Integration
