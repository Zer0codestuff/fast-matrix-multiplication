import TangentNondominantReconstruction
import TangentDerivativeRank

/-! Exact physical inactive weight synthesis. This is the native
bridge from mixed weighted dyads to the moving alternating kernel
derivative obstruction. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem traceProbe_ext {X Y:MatThree K}
    (h:∀ C:MatThree K,tracePairLin C X=tracePairLin C Y) : X=Y := by
  ext s p
  have hh:=h (Matrix.vecMulVec (Pi.single p (1:K)) (Pi.single s 1))
  change (∑ p':Fin 3,∑ s':Fin 3,
    Matrix.vecMulVec (Pi.single p (1:K)) (Pi.single s 1) p' s'*X s' p')=
    ∑ p':Fin 3,∑ s':Fin 3,Matrix.vecMulVec (Pi.single p (1:K)) (Pi.single s 1) p' s'*Y s' p' at hh
  simpa [Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite] using hh

theorem nondom_physical_weight_synthesis
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta kappa f g:Fin 3→K)
    (P Pinv DP:MatThree K) (hP:Pinv*P=1) (hP':P*Pinv=1)
    (Z:Finset I) (d:↥Z→Fin 3→K)
    (hV:∀ i:↥Z,T.V i.val=Matrix.vecMulVec kappa (d i))
    (hf:dotProduct f kappa=0) (hg:dotProduct g kappa≠0)
    (alpha:K) (lambda delta:I→K) (hlambda:∀ i,lambda i≠0)
    (hrel:∀ i∉Z,Pinv.mulVec ((T.U i).mulVec eta)=lambda i • ((T.V i).transpose.mulVec f))
    (hder:∀ i∉Z,Pinv.mulVec ((T.U i).mulVec kappa)=
      delta i • ((T.V i).transpose.mulVec f)+
      (Pinv*DP).mulVec (Pinv.mulVec ((T.U i).mulVec eta))+
      alpha • Pinv.mulVec ((T.U i).mulVec eta))
    (A Q:MatThree K)
    (hEq:∀ i,frobToDual A (Matrix.vecMulVec (Pinv.mulVec ((T.U i).mulVec eta))
        ((T.V i).transpose.mulVec g))=
      frobToDual Q (Matrix.vecMulVec (Pinv.mulVec ((T.U i).mulVec eta))
        ((T.V i).transpose.mulVec f)))
    (hT:T.BrentExact) (hfEta:dotProduct f eta=0) (hgEta:dotProduct g eta=0) :
    let U:↥Z→MatThree K:=fun i=>T.U i.val
    let Tphys:=A.transpose*Pinv
    inactiveEvalLin eta U d Tphys=0 ∧
      Tphys=∑ i:↥Z,(inactiveEvalLin kappa U d Tphys i-
        inactiveEvalLin eta U d (Tphys*DP*Pinv) i) • T.W i.val := by
  let a:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec eta)
  let b:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec f
  let c:I→Fin 3→K:=fun i=>(T.V i).transpose.mulVec g
  let r:I→Fin 3→K:=fun i=>Pinv.mulVec ((T.U i).mulVec kappa)
  let U:↥Z→MatThree K:=fun i=>T.U i.val
  let Tphys:=A.transpose*Pinv
  let Kmat:=Pinv*DP
  let x:I→Fin 3→K:=fun i=>r i-Kmat.mulVec (a i)-alpha • a i
  let gamma:MatThree K→I→K:=fun C=>T.gamma (P*C)
  let k:=dotProduct g kappa
  have hb0:∀ i∈Z,b i=0:=by
    intro i hi
    have hh:=hV ⟨i,hi⟩
    change (T.V i).transpose.mulVec f=0
    rw [hh]
    have he:(Matrix.vecMulVec kappa (d ⟨i,hi⟩)).transpose=Matrix.vecMulVec (d ⟨i,hi⟩) kappa:=by
      ext p q;simp [Matrix.vecMulVec_apply,mul_comm]
    rw [he,Matrix.vecMulVec_mulVec,dotProduct_comm kappa f,hf,MulOpposite.op_zero,zero_smul]
  have hc(i:↥Z):c i.val=k • d i:=by
    change (T.V i.val).transpose.mulVec g=_
    rw [hV i]
    have he:(Matrix.vecMulVec kappa (d i)).transpose=Matrix.vecMulVec (d i) kappa:=by
      ext p q;simp [Matrix.vecMulVec_apply,mul_comm]
    rw [he,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm kappa g]
  have hfk:dotProduct f kappa=0:=hf
  have hM:inactiveEvalLin eta U d Tphys=0:=by
    funext i
    have hh:=hEq i.val
    change frobToDual A (Matrix.vecMulVec (a i.val) (c i.val))=
      frobToDual Q (Matrix.vecMulVec (a i.val) (b i.val)) at hh
    rw [hb0 i.val i.property,Matrix.vecMulVec_zero,map_zero,hc,Matrix.vecMulVec_smul,map_smul,frob_outer_mulVec] at hh
    have hz:dotProduct (d i) (A.transpose.mulVec (a i.val))=0:=(smul_eq_zero.mp hh).resolve_left hg
    change dotProduct (d i) (Tphys.mulVec ((U i).mulVec eta))=0
    rw [←Matrix.mulVec_mulVec]
    exact hz
  have hx:∀ i∉Z,x i=delta i • b i := by
    intro i hi
    change r i-Kmat.mulVec (a i)-alpha • a i=_
    have hh:r i=delta i • b i+Kmat.mulVec (a i)+alpha • a i:=hder i hi
    rw [hh]
    abel
  have hAdj:=weightedDyad_nondom_adjust gamma a r b c Kmat alpha k
    (fun C=>by simpa [a,b,gamma,hfEta] using native_gauged_weighted_dyad T hT P Pinv hP C eta f)
    (fun C=>by simpa [r,b,gamma,hfk] using native_gauged_weighted_dyad T hT P Pinv hP C kappa f)
    (fun C=>by simpa [a,c,gamma,hgEta] using native_gauged_weighted_dyad T hT P Pinv hP C eta g)
    (fun C=>native_gauged_weighted_dyad T hT P Pinv hP C kappa g)
  have hrec:=nondom_mixed_reconstruction gamma a x b c lambda delta hlambda Z hb0 hrel hx k hg hAdj.1 hAdj.2 A Q hEq
  let w:↥Z→K:=fun i=>inactiveEvalLin kappa U d Tphys i-inactiveEvalLin eta U d (Tphys*DP*Pinv) i
  have hTerm(i:↥Z):frobToDual A (Matrix.vecMulVec (x i.val) (c i.val))=k*w i:=by
    rw [hc,Matrix.vecMulVec_smul,map_smul,frob_outer_mulVec]
    change k*dotProduct (d i) (A.transpose.mulVec (x i.val))=k*w i
    congr 1
    change dotProduct (d i) (A.transpose.mulVec (r i.val-Kmat.mulVec (a i.val)-alpha • a i.val))=_
    rw [Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_sub,dotProduct_smul]
    have hzero:dotProduct (d i) (A.transpose.mulVec (a i.val))=0:=by
      have hh:=congrFun hM i
      change dotProduct (d i) (Tphys.mulVec ((T.U i.val).mulVec eta))=0 at hh
      rw [←Matrix.mulVec_mulVec] at hh
      exact hh
    rw [hzero,smul_zero,sub_zero]
    change dotProduct (d i) (A.transpose.mulVec (Pinv.mulVec ((T.U i.val).mulVec kappa)))-
      dotProduct (d i) (A.transpose.mulVec ((Pinv*DP).mulVec (Pinv.mulVec ((T.U i.val).mulVec eta))))=_
    simp [w,inactiveEvalLin,Tphys,U,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  refine ⟨hM,?_⟩
  apply traceProbe_ext
  intro C
  have hh:=hrec (Pinv*C)
  have he:P*(Pinv*C)=C:=by rw [←Matrix.mul_assoc,hP',Matrix.one_mul]
  change k*frobToDual A (Pinv*C)=∑ i∈Z,T.gamma (P*(Pinv*C)) i*
    frobToDual A (Matrix.vecMulVec (x i) (c i)) at hh
  rw [he,Finset.sum_subtype Z (fun _=>Iff.rfl) (fun i:I=>T.gamma C i*
    frobToDual A (Matrix.vecMulVec (x i) (c i)))] at hh
  change k*frobToDual A (Pinv*C)=∑ i:↥Z,T.gamma C i.val*
    frobToDual A (Matrix.vecMulVec (x i.val) (c i.val)) at hh
  rw [show (∑ i:↥Z,T.gamma C i.val*frobToDual A (Matrix.vecMulVec (x i.val) (c i.val)))=
      k*∑ i:↥Z,T.gamma C i.val*w i from by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTerm]
    ring] at hh
  have hcancel:=mul_left_cancel₀ hg hh
  change tracePairLin C (tangentNormalToPhysical Pinv A)=tracePairLin C (∑ i:↥Z,w i • T.W i.val)
  rw [tangent_normal_pairing]
  rw [map_sum]
  simp_rw [map_smul]
  rw [hcancel]
  apply Finset.sum_congr rfl
  intro i _
  change T.gamma C i.val*w i=w i*T.gamma C i.val
  ring

set_option pp.fullNames true
#print axioms traceProbe_ext
#print axioms nondom_physical_weight_synthesis
end M3Integration
