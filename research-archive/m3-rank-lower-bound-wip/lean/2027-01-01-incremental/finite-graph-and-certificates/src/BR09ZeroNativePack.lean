import BZeroModelPack
import BR09ZeroSlicePack
import BZeroFlattenGeneralPack
import BZeroFlattenSpecialPack
import BR09LiteralHoldCorePack
import BR09CanonicalRotatePack


/- SOURCE R09ZeroNativeModel.lean -/
namespace M3Graph.R09Loc
open M3R09Linear M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [M3R09Linear.LinearCertificate]

def rawResidualBank {x:Fin 3→K} (D:LiteralChart x) (t:Fin 3):Bank9 K:=fun i a=>D.bank t (unknownLabel i) (3+a.val)
def basisResidualBank {x:Fin 3→K} (D:LiteralChart x) (t:Fin 3):Bank9 K:=fun i a=>basisAction (x t) a (rawResidualBank D t i)

theorem basisAction_sum {I:Type*} [Fintype I] (p:K) (a:Fin 6) (F:I→Fin 6→K):
    basisAction p a (fun j=>∑i,F i j)=∑i,basisAction p a (F i):=by
  unfold basisAction
  split
  · simp [Finset.mul_sum,Finset.sum_sub_distrib]
  · rfl

theorem basisAction_mul_left (p:K) (a:Fin 6) (u:Fin 6→K) (k:K):basisAction p a (fun j=>k*u j)=k*basisAction p a u:=by
  unfold basisAction;split <;>ring

theorem basisAction_mul_right (p:K) (a:Fin 6) (u:Fin 6→K) (k:K):basisAction p a (fun j=>u j*k)=basisAction p a u*k:=by
  unfold basisAction;split <;>ring

theorem zeroTransformed_cp (p q r:K) (U V W:Bank9 K)
    (h:∀a b c:Fin 6,evalTensor ![p,q,r,0,0,0] canonicalBase a b c=∑i:Fin 9,U i a*V i b*W i c)
    (a b c:Fin 6):zeroTransformed ![p,q,r,0,0,0] a b c=
      ∑i:Fin 9,basisAction p a (U i)*basisAction q b (V i)*basisAction r c (W i):=by
  unfold zeroTransformed
  change basisAction p a (fun i=>basisAction q b (fun j=>basisAction r c (fun k=>evalTensor ![p,q,r,0,0,0] canonicalBase i j k)))=_
  simp_rw [h,basisAction_sum,basisAction_mul_left,basisAction_mul_right]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [basisAction_mul_left,basisAction_mul_right]

theorem zero_cp_slice_model (p q r:K) (U V W:Bank9 K)
    (h:∀a b c:Fin 6,evalTensor ![p,q,r,0,0,0] canonicalBase a b c=∑i:Fin 9,U i a*V i b*W i c):
    SliceModel (fun i a=>basisAction p a (U i)) (fun i a=>basisAction q a (V i)) (fun i a=>basisAction r a (W i)) (zeroSliceLM p q r):=by
  constructor
  intro x b c
  change zeroMatrix p q r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) b c=_
  rw [←zeroMatrix_linear p q r x b c]
  have he (a:Fin 6):zeroMatrix p q r (e6 a 0) (e6 a 1) (e6 a 2) (e6 a 3) (e6 a 4) (e6 a 5) b c=
      ∑i:Fin 9,basisAction p a (U i)*basisAction q b (V i)*basisAction r c (W i):=
    (zeroTransformed_eq_coeff (![p,q,r,0,0,0]:Fin 6→K) a b c).symm.trans (zeroTransformed_cp p q r U V W h a b c)
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑a:Fin 6,x a*(basisAction p a (U i)*basisAction q b (V i)*basisAction r c (W i)))=
    (∑a:Fin 6,basisAction p a (U i)*x a)*basisAction q b (V i)*basisAction r c (W i)
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha;ring

theorem zero_literal_models (p q r:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (D:LiteralChart (![p,q,r]:Fin 3→K))
    (hU:actualZ D 47=0) (hV:actualZ D 192=0) (hW:actualZ D 202=0):
    ∀t:Fin 3,SliceModel (basisResidualBank D t) (basisResidualBank D (t+1)) (basisResidualBank D (t+2))
      (zeroSliceLM ((![p,q,r]:Fin 3→K) t) ((![p,q,r]:Fin 3→K) (t+1)) ((![p,q,r]:Fin 3→K) (t+2))):=by
  have h:=literalHold_residual p q r 0 0 0 hp hq hr D hU hV hW
  have h0:∀a b c:Fin 6,evalTensor ![p,q,r,0,0,0] canonicalBase a b c=∑i:Fin 9,rawResidualBank D 0 i a*rawResidualBank D 1 i b*rawResidualBank D 2 i c:=by
    intro a b c
    exact (congrFun (congrFun (congrFun h a) b) c).symm
  have hcycle1:=canonical_rotate_eval (![p,q,r,0,0,0]:Fin 6→K)
  have hcycle2:=canonical_rotate_eval (![q,r,p,0,0,0]:Fin 6→K)
  have he1:(fun i=>evalP (![p,q,r,0,0,0]:Fin 6→K) (cycleVars i))=(![q,r,p,0,0,0]:Fin 6→K):=by funext i;fin_cases i <;>simp [cycleVars]
  have he2:(fun i=>evalP (![q,r,p,0,0,0]:Fin 6→K) (cycleVars i))=(![r,p,q,0,0,0]:Fin 6→K):=by funext i;fin_cases i <;>simp [cycleVars]
  rw [he1] at hcycle1;rw [he2] at hcycle2
  have h1:∀a b c:Fin 6,evalTensor ![q,r,p,0,0,0] canonicalBase a b c=∑i:Fin 9,rawResidualBank D 1 i a*rawResidualBank D 2 i b*rawResidualBank D 0 i c:=by
    intro a b c
    rw [←hcycle1]
    simpa [mul_assoc,mul_comm,mul_left_comm] using h0 c a b
  have h2:∀a b c:Fin 6,evalTensor ![r,p,q,0,0,0] canonicalBase a b c=∑i:Fin 9,rawResidualBank D 2 i a*rawResidualBank D 0 i b*rawResidualBank D 1 i c:=by
    intro a b c
    rw [←hcycle2]
    simpa [mul_assoc,mul_comm,mul_left_comm] using h1 c a b
  intro t
  fin_cases t
  · exact zero_cp_slice_model p q r _ _ _ h0
  · exact zero_cp_slice_model q r p _ _ _ h1
  · exact zero_cp_slice_model r p q _ _ _ h2
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zero_literal_models
