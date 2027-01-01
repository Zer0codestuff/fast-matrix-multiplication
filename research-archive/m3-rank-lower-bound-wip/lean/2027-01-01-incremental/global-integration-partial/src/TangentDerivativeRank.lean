import TangentProductRule
import TangentPhysicalGauge

/-! Nondominant tangent derivative rank obstruction. Differentiate
the inactive vanishing identity for a basis of the moving alternating
kernel. Its derivatives remain in the constant 3D alternating bank,
whose inactive evaluation map has rank at most one. This avoids
classifying any moving singular matrix space. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K J:Type*} [Field K] [Fintype J]

theorem derivative_neg {D:K→K} (h:ScalarProductRule D) (x:K) :
    D (-x)=-(D x) := by
  have hh:=h.add x (-x)
  rw [add_neg_cancel,h.zero] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

theorem derivative_mat_mul {D:K→K} (h:ScalarProductRule D) (A B:MatThree K) :
    derivativeMat D (A*B)=derivativeMat D A*B+A*derivativeMat D B := by
  ext p q
  simp only [derivativeMat,Matrix.mul_apply,Matrix.add_apply,scalarProductRule_sum h,h.mul,Finset.sum_add_distrib]

theorem derivative_mat_transpose {D:K→K} (A:MatThree K) :
    derivativeMat D A.transpose=(derivativeMat D A).transpose := rfl

theorem derivative_alternating {D:K→K} (h:ScalarProductRule D)
    (A:MatThree K) (hA:A∈alternatingThreeBank) :
    derivativeMat D A∈alternatingThreeBank := by
  obtain ⟨x,rfl⟩:=hA
  refine ⟨derivativeVec D x,?_⟩
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alternatingThreeLin,derivativeVec,derivativeMat,h.zero,derivative_neg h]

def inactiveEvalLin (eta:Fin 3→K) (U:J→MatThree K) (c:J→Fin 3→K) :
    MatThree K→ₗ[K](J→K) where
  toFun T i:=dotProduct (c i) (T.mulVec ((U i).mulVec eta))
  map_add' T Q:=by funext i; simp [Matrix.add_mul,Matrix.add_mulVec,dotProduct_add]
  map_smul' a T:=by funext i; simp [Matrix.smul_mulVec,dotProduct_smul]

theorem inactive_weight_derivative
    {D:K→K} (h:ScalarProductRule D)
    (eta kappa:Fin 3→K) (hEta:derivativeVec D eta=kappa)
    (U:J→MatThree K) (c:J→Fin 3→K)
    (hU:∀ i,derivativeMat D (U i)=0) (hc:∀ i,derivativeVec D (c i)=0)
    (P Pinv A:MatThree K) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (hz:inactiveEvalLin eta U c (A.transpose*Pinv)=0) :
    let T:=A.transpose*Pinv
    inactiveEvalLin kappa U c T-inactiveEvalLin eta U c (T*derivativeMat D P*Pinv)=
      -(inactiveEvalLin eta U c ((derivativeMat D A).transpose*Pinv)) := by
  let T:=A.transpose*Pinv
  have hTP:T*P=A.transpose:=by
    change A.transpose*Pinv*P=A.transpose
    rw [Matrix.mul_assoc,hP,Matrix.mul_one]
  have hDT:derivativeMat D T=((derivativeMat D A).transpose-T*derivativeMat D P)*Pinv := by
    have hh:=congrArg (derivativeMat D) hTP
    rw [derivative_mat_mul h,derivative_mat_transpose] at hh
    have he:derivativeMat D T*P=(derivativeMat D A).transpose-T*derivativeMat D P:=
      eq_sub_of_add_eq hh
    have he':=congrArg (fun M:MatThree K=>M*Pinv) he
    rw [Matrix.mul_assoc,hP',Matrix.mul_one] at he'
    exact he'
  have hDiff:inactiveEvalLin eta U c (derivativeMat D T)+inactiveEvalLin kappa U c T=0:=by
    funext i
    have hh:=congrArg D (congrFun hz i)
    change D (dotProduct (c i) (T.mulVec ((U i).mulVec eta)))=D 0 at hh
    rw [derivative_dotProduct h,hc,zero_dotProduct,zero_add,h.zero,derivative_mulVec h,
      derivative_mulVec h,hU,Matrix.zero_mulVec,zero_add,hEta,dotProduct_add] at hh
    exact hh
  rw [hDT,Matrix.sub_mul,map_sub] at hDiff
  change inactiveEvalLin kappa U c T-inactiveEvalLin eta U c (T*derivativeMat D P*Pinv)=_
  calc
    inactiveEvalLin kappa U c T-inactiveEvalLin eta U c (T*derivativeMat D P*Pinv) =
      -(inactiveEvalLin eta U c ((derivativeMat D A).transpose*Pinv))+
        (inactiveEvalLin eta U c ((derivativeMat D A).transpose*Pinv)-
          inactiveEvalLin eta U c (T*derivativeMat D P*Pinv)+inactiveEvalLin kappa U c T) := by abel
    _=_:=by rw [hDiff,add_zero]

def inactiveAltEvalLin (eta:Fin 3→K) (U:J→MatThree K) (c:J→Fin 3→K)
    (Pinv:MatThree K) : alternatingThreeBank (K:=K)→ₗ[K](J→K) :=
  (inactiveEvalLin eta U c).comp ((tangentNormalToPhysical Pinv).domRestrict alternatingThreeBank)

theorem inactive_moving_alt_rank_contradiction
    {D:K→K} (h:ScalarProductRule D)
    (eta kappa:Fin 3→K) (hEta:derivativeVec D eta=kappa)
    (U:J→MatThree K) (c:J→Fin 3→K) (W:J→MatThree K)
    (hU:∀ i,derivativeMat D (U i)=0) (hc:∀ i,derivativeVec D (c i)=0)
    (P Pinv:MatThree K) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (L:Submodule K (alternatingThreeBank (K:=K))) (hL:2≤Module.finrank K L)
    (hZero:L≤(inactiveAltEvalLin eta U c Pinv).ker)
    (hRec:∀ A:L,
      let T:=A.val.val.transpose*Pinv
      T=∑ i,(inactiveEvalLin kappa U c T i-
        inactiveEvalLin eta U c (T*derivativeMat D P*Pinv) i) • W i) : False := by
  let f:=inactiveAltEvalLin eta U c Pinv
  have hfr:Module.finrank K f.range≤1:=by
    have hh:=f.finrank_range_add_finrank_ker
    have hk:Module.finrank K L≤Module.finrank K f.ker:=Submodule.finrank_mono hZero
    have hd:Module.finrank K (alternatingThreeBank (K:=K))=3:=alternatingThreeBank_finrank
    omega
  let g:(J→K)→ₗ[K]MatThree K:=M3Native.bankMap W
  let R:=f.range.map g
  have hr:Module.finrank K R≤1:=(Submodule.finrank_map_le _ _).trans hfr
  let q:L→ₗ[K]MatThree K:=((tangentNormalToPhysical Pinv).comp (alternatingThreeBank (K:=K)).subtype).comp L.subtype
  have hqi:Function.Injective q:=by
    intro A B he
    apply Subtype.ext
    apply Subtype.ext
    have hh:=congrArg (fun X:MatThree K=>X*P) he
    change A.val.val.transpose*Pinv*P=B.val.val.transpose*Pinv*P at hh
    rw [Matrix.mul_assoc,hP,Matrix.mul_one,Matrix.mul_assoc,hP,Matrix.mul_one] at hh
    exact Matrix.transpose_injective hh
  have hle:q.range≤R:=by
    rintro X ⟨A,rfl⟩
    let T:=A.val.val.transpose*Pinv
    have hz:inactiveEvalLin eta U c T=0:=LinearMap.mem_ker.mp (hZero A.property)
    have hD:=inactive_weight_derivative h eta kappa hEta U c hU hc P Pinv A.val.val hP hP' hz
    let DAlt : alternatingThreeBank (K:=K):=⟨derivativeMat D A.val.val,derivative_alternating h _ A.val.property⟩
    have hRecA:=hRec A
    change T=g (inactiveEvalLin kappa U c T-inactiveEvalLin eta U c (T*derivativeMat D P*Pinv)) at hRecA
    change _=-(f DAlt) at hD
    have hm:-(f DAlt)∈f.range:=⟨-DAlt,by rw [map_neg]⟩
    refine ⟨-(f DAlt),hm,?_⟩
    rw [←hD,←hRecA]
    rfl
  have hh:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hqi] at hh
  omega

set_option pp.fullNames true
#print axioms derivative_mat_mul
#print axioms derivative_alternating
#print axioms inactive_weight_derivative
#print axioms inactive_moving_alt_rank_contradiction
end M3Integration
