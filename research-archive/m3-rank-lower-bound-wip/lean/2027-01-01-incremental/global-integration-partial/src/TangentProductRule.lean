import TangentWeightedDyads
import RationalTangentDerivation

/-! Product-rule bridge from a directional scalar derivative to
the literal tangent relation, working in characteristic two as
well. No derivative of the inverse gauge is needed. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]

structure ScalarProductRule (D:K→K) : Prop where
  zero : D 0=0
  add : ∀ x y,D (x+y)=D x+D y
  mul : ∀ x y,D (x*y)=D x*y+x*D y

theorem scalarProductRule_sum {D:K→K} (h:ScalarProductRule D) {I:Type*}
    (S:Finset I) (a:I→K) : D (∑ i∈S,a i)=∑ i∈S,D (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [h.zero]
  | insert p S hp ih=>rw [Finset.sum_insert hp,h.add,Finset.sum_insert hp,ih]

def derivativeVec (D:K→K) (v:Fin 3→K):Fin 3→K:=fun p=>D (v p)
def derivativeMat (D:K→K) (M:MatThree K):MatThree K:=fun p q=>D (M p q)

theorem derivative_mulVec {D:K→K} (h:ScalarProductRule D) (A:MatThree K) (v:Fin 3→K) :
    derivativeVec D (A.mulVec v)=(derivativeMat D A).mulVec v+A.mulVec (derivativeVec D v) := by
  funext p
  simp only [derivativeVec,derivativeMat,Matrix.mulVec,dotProduct,Pi.add_apply,scalarProductRule_sum h, h.mul,Finset.sum_add_distrib]

theorem derivative_smulVec {D:K→K} (h:ScalarProductRule D) (a:K) (v:Fin 3→K) :
    derivativeVec D (a • v)=D a • v+a • derivativeVec D v := by
  funext p
  exact h.mul a (v p)

theorem derivative_dotProduct {D:K→K} (h:ScalarProductRule D) (x y:Fin 3→K) :
    D (dotProduct x y)=dotProduct (derivativeVec D x) y+dotProduct x (derivativeVec D y) := by
  simp only [dotProduct,derivativeVec,scalarProductRule_sum h,h.mul,Finset.sum_add_distrib]

theorem tangent_relation_from_productRule {D:K→K} (h:ScalarProductRule D)
    {I:Type*} (U V:I→MatThree K)
    (hU:∀ i,derivativeMat D (U i)=0) (hV:∀ i,derivativeMat D (V i)=0)
    (P Pinv:MatThree K) (hP:Pinv*P=1)
    (eta theta f:Fin 3→K) (heta:derivativeVec D eta=theta)
    (lambda:I→K)
    (hRelation:∀ i,(U i).mulVec eta=P.mulVec (lambda i • ((V i).transpose.mulVec f))) :
    let b:I→Fin 3→K:=fun i=>(V i).transpose.mulVec f
    let s:I→Fin 3→K:=fun i=>(V i).transpose.mulVec (derivativeVec D f)
    let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((U i).mulVec theta)
    let Kmat:=Pinv*derivativeMat D P
    ∀ i,r i=D (lambda i) • b i+lambda i • s i+Kmat.mulVec (lambda i • b i) := by
  let b:I→Fin 3→K:=fun i=>(V i).transpose.mulVec f
  let s:I→Fin 3→K:=fun i=>(V i).transpose.mulVec (derivativeVec D f)
  let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((U i).mulVec theta)
  let Kmat:=Pinv*derivativeMat D P
  change ∀ i,r i=D (lambda i) • b i+lambda i • s i+Kmat.mulVec (lambda i • b i)
  intro i
  have hb:derivativeVec D (b i)=s i := by
    change derivativeVec D ((V i).transpose.mulVec f)=(V i).transpose.mulVec (derivativeVec D f)
    rw [derivative_mulVec h]
    have hh:derivativeMat D (V i).transpose=0 := by
      change (derivativeMat D (V i)).transpose=0
      rw [hV,Matrix.transpose_zero]
    rw [hh,Matrix.zero_mulVec,zero_add]
  have hh:=congrArg (derivativeVec D) (hRelation i)
  change derivativeVec D ((U i).mulVec eta)=derivativeVec D (P.mulVec (lambda i • b i)) at hh
  rw [derivative_mulVec h,hU,Matrix.zero_mulVec,zero_add,heta,derivative_mulVec h,
      derivative_smulVec h,hb] at hh
  have he:=congrArg (Pinv.mulVec) hh
  change r i=Pinv.mulVec ((derivativeMat D P).mulVec (lambda i • b i)+
    P.mulVec (D (lambda i) • b i+lambda i • s i)) at he
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hP,Matrix.one_mulVec] at he
  change r i=Kmat.mulVec (lambda i • b i)+(D (lambda i) • b i+lambda i • s i) at he
  rw [he,add_comm]

theorem directionalD_productRule (K:Type*) [Field K] (v:Fin 3→RationalSource K) :
    ScalarProductRule (directionalD K v) := by
  refine ⟨?_,directionalD_add K v,?_⟩
  · have h:=directionalD_add K v 0 0
    rw [zero_add] at h
    exact add_left_cancel (show directionalD K v 0+directionalD K v 0=directionalD K v 0+0 from h.symm.trans (add_zero _).symm)
  · intro x y
    rw [directionalD_mul,add_comm]

set_option pp.fullNames true
#print axioms derivative_mulVec
#print axioms derivative_smulVec
#print axioms derivative_dotProduct
#print axioms tangent_relation_from_productRule
#print axioms directionalD_productRule
end M3Integration
