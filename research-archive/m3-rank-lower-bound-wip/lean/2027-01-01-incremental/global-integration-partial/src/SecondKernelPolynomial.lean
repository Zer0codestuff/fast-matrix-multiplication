import PolynomialKernelOpen
import SecondConductorPhysical
import OffDiagonalConic

/-! Literal polynomial equations for the second conductor before
normalization. A solution consists of the word and its three native
representatives. All coefficients are at most linear in the source;
there is no rational or separability assumption in this encoding. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor MvPolynomial
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev ResponseUnknown (I:Type*) := I ⊕ (Fin 3×Fin 3×Fin 3)
abbrev ResponseEquation (I:Type*) := (I×Fin 3) ⊕ (Fin 3×Fin 3)

def secondWord (x:ResponseUnknown I→K) (i:I) := x (Sum.inl i)

def secondBank (x:ResponseUnknown I→K) (p:Fin 3) : MatThree K :=
  Matrix.of fun s q=>x (Sum.inr (p,s,q))

def physicalMaskPolynomial (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (i:I) (p:Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ q:Fin 3,C (T.U i p q)*MvPolynomial.X q

def secondKernelPoly (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    ResponseEquation I→ResponseUnknown I→MvPolynomial (Fin 3) K
  | Sum.inl (i,p),Sum.inl j=>if i=j then -physicalMaskPolynomial T i p else 0
  | Sum.inl (i,p),Sum.inr (k,s,q)=>if p=k then C (T.V i q s) else 0
  | Sum.inr _,Sum.inl _=>0
  | Sum.inr (p,s),Sum.inr (k,t,q)=>if p=k∧s=t then MvPolynomial.X q else 0

theorem physicalMaskPolynomial_eval
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (i:I) (p:Fin 3) :
    MvPolynomial.eval eta (physicalMaskPolynomial T i p)=(T.U i).mulVec eta p := by
  simp [physicalMaskPolynomial,Matrix.mulVec,dotProduct]

theorem secondKernelPoly_eval_left
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) (i:I) (p:Fin 3) :
    (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inl (i,p))=
      T.beta (secondBank x p) i - (T.U i).mulVec eta p*secondWord x i := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  have hleft:(∑ j:I,specializedMatrix (secondKernelPoly T) eta (Sum.inl (i,p)) (Sum.inl j)*x (Sum.inl j))=
      -((T.U i).mulVec eta p*secondWord x i) := by
    simp [specializedMatrix,specializedColumns,secondKernelPoly,physicalMaskPolynomial_eval,secondWord,apply_ite,ite_mul]
  have hright:(∑ y:Fin 3×Fin 3×Fin 3,specializedMatrix (secondKernelPoly T) eta (Sum.inl (i,p)) (Sum.inr y)*x (Sum.inr y))=
      T.beta (secondBank x p) i := by
    simp [specializedMatrix,specializedColumns,secondKernelPoly,Fintype.sum_prod_type,apply_ite,ite_mul,
      MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,secondBank,mul_comm]
  rw [hleft,hright,neg_add_eq_sub]
  rfl

theorem secondKernelPoly_eval_right
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) (p s:Fin 3) :
    (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inr (p,s))=
      (secondBank x p).mulVec eta s := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,specializedMatrix,specializedColumns,
    secondKernelPoly,Fintype.sum_prod_type,apply_ite,ite_mul,secondBank,ite_and,mul_comm]

theorem secondKernelPoly_eval_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) :
    x∈(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker ↔
      (∀ p i,T.beta (secondBank x p) i=(T.U i).mulVec eta p*secondWord x i) ∧
      (∀ p,(secondBank x p).mulVec eta=0) := by
  constructor
  · intro hx
    have hh:=LinearMap.mem_ker.mp hx
    refine ⟨fun p i=>?_,fun p=>?_⟩
    · have h:=congrFun hh (Sum.inl (i,p))
      change (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inl (i,p))=0 at h
      rw [secondKernelPoly_eval_left] at h
      exact sub_eq_zero.mp h
    · funext s
      have h:=congrFun hh (Sum.inr (p,s))
      change (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inr (p,s))=0 at h
      rw [secondKernelPoly_eval_right] at h
      exact h
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext a
    cases a with
    | inl a =>
        change (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inl a)=0
        rw [secondKernelPoly_eval_left,hx.1,sub_self]
    | inr a =>
        change (specializedMatrix (secondKernelPoly T) eta).mulVec x (Sum.inr a)=0
        rw [secondKernelPoly_eval_right,hx.2]
        rfl

set_option pp.fullNames true
#print axioms physicalMaskPolynomial_eval
#print axioms secondKernelPoly_eval_left
#print axioms secondKernelPoly_eval_right
#print axioms secondKernelPoly_eval_iff
end M3Integration
