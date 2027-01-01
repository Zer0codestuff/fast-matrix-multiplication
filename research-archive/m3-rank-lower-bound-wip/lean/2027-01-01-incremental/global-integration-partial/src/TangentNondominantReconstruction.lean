import TangentTransverseSquare
import TangentNativeSandwich

/-! Nondominant mixed moment reconstruction after subtracting the
gauge derivative and the harmless Df=alpha f scalar part. The
inactive correction is isolated on a literal finite set. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem weightedDyad_sub_first
    (g w:I→K) (a a' b:I→Fin 3→K) :
    weightedDyad g w (fun i=>a i-a' i) b=weightedDyad g w a b-weightedDyad g w a' b := by
  ext p q
  simp only [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Pi.sub_apply,Matrix.sub_apply,smul_eq_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_smul_first
    (g w:I→K) (a b:I→Fin 3→K) (c:K) :
    weightedDyad g w (fun i=>c • a i) b=c • weightedDyad g w a b := by
  ext p q
  simp only [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_nondom_adjust
    (gamma:MatThree K→I→K) (p r b c:I→Fin 3→K) (Kmat:MatThree K) (alpha k:K)
    (hpb:∀ C,weightedDyad (gamma C) 1 p b=0)
    (hrb:∀ C,weightedDyad (gamma C) 1 r b=0)
    (hpc:∀ C,weightedDyad (gamma C) 1 p c=0)
    (hrc:∀ C,weightedDyad (gamma C) 1 r c=k • C) :
    let x:I→Fin 3→K:=fun i=>r i-Kmat.mulVec (p i)-alpha • p i
    (∀ C,weightedDyad (gamma C) 1 x b=0)∧
    (∀ C,weightedDyad (gamma C) 1 x c=k • C) := by
  refine ⟨?_,?_⟩
  · intro C
    rw [weightedDyad_sub_first,weightedDyad_sub_first,weightedDyad_left_mul,
      weightedDyad_smul_first,hpb,hrb,Matrix.mul_zero,smul_zero,sub_zero,sub_zero]
  · intro C
    rw [weightedDyad_sub_first,weightedDyad_sub_first,weightedDyad_left_mul,
      weightedDyad_smul_first,hpc,hrc,Matrix.mul_zero,smul_zero,sub_zero,sub_zero]

theorem nondom_mixed_reconstruction
    (gamma:MatThree K→I→K) (p x b c:I→Fin 3→K)
    (lambda delta:I→K) (hlambda:∀ i,lambda i≠0)
    (Z:Finset I) (hb0:∀ i∈Z,b i=0)
    (hp:∀ i∉Z,p i=lambda i • b i)
    (hx:∀ i∉Z,x i=delta i • b i)
    (k:K) (hk:k≠0)
    (hxb:∀ C,weightedDyad (gamma C) 1 x b=0)
    (hxc:∀ C,weightedDyad (gamma C) 1 x c=k • C)
    (A Q:MatThree K)
    (hEq:∀ i,frobToDual A (Matrix.vecMulVec (p i) (c i))=
      frobToDual Q (Matrix.vecMulVec (p i) (b i))) :
    ∀ C,k*frobToDual A C=
      ∑ i∈Z,gamma C i*frobToDual A (Matrix.vecMulVec (x i) (c i)) := by
  have hsq(C:MatThree K):weightedDyad (gamma C) delta b b=0:=by
    rw [←weightedDyad_scale_first]
    have he:weightedDyad (gamma C) 1 x b=
      weightedDyad (gamma C) 1 (fun i=>delta i • b i) b:=
      weightedDyad_rightzero_congr _ _ _ _ (fun i hi=>hx i (fun hz=>hi (hb0 i hz)))
    rw [←he,hxb]
  have hA(C:MatThree K):
      ∑ i,gamma C i*delta i*frobToDual A (Matrix.vecMulVec (b i) (c i))=0:=by
    have hh:=congrArg (frobToDual Q) (hsq C)
    rw [weightedDyad_frob,map_zero] at hh
    calc
      _=∑ i,gamma C i*delta i*frobToDual Q (Matrix.vecMulVec (b i) (b i)):=by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi:i∈Z
        · simp [hb0 i hi,Matrix.zero_vecMulVec]
        · have hz:=hEq i
          rw [hp i hi,Matrix.smul_vecMulVec,Matrix.smul_vecMulVec,map_smul,map_smul] at hz
          have he:=mul_left_cancel₀ (hlambda i) (show lambda i*frobToDual A (Matrix.vecMulVec (b i) (c i))=lambda i*frobToDual Q (Matrix.vecMulVec (b i) (b i)) from hz)
          rw [he]
      _=0:=hh
  intro C
  have hsum:=congrArg (frobToDual A) (hxc C)
  rw [weightedDyad_frob,map_smul] at hsum
  change (∑ i,gamma C i*1*frobToDual A (Matrix.vecMulVec (x i) (c i)))=
    k*frobToDual A C at hsum
  simp only [mul_one] at hsum
  have he:∑ i,gamma C i*frobToDual A (Matrix.vecMulVec (x i) (c i)) =
      (∑ i,gamma C i*delta i*frobToDual A (Matrix.vecMulVec (b i) (c i)))+
      ∑ i∈Z,gamma C i*frobToDual A (Matrix.vecMulVec (x i) (c i)):=by
    rw [←Finset.sum_add_sum_compl Z]
    have hzero:∑ i∈Z,gamma C i*delta i*frobToDual A (Matrix.vecMulVec (b i) (c i))=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hb0 i hi,Matrix.zero_vecMulVec]
    have hsplit:= (Finset.sum_add_sum_compl Z (fun i=>gamma C i*delta i*frobToDual A (Matrix.vecMulVec (b i) (c i)))).symm
    rw [hsplit,hzero,zero_add]
    rw [add_comm (∑ i∈Z, gamma C i*frobToDual A (Matrix.vecMulVec (x i) (c i)))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hx i (Finset.mem_compl.mp hi),Matrix.smul_vecMulVec,map_smul]
    simp [smul_eq_mul,mul_assoc]
  rw [he,hA,zero_add] at hsum
  exact hsum.symm

set_option pp.fullNames true
#print axioms weightedDyad_sub_first
#print axioms weightedDyad_smul_first
#print axioms weightedDyad_nondom_adjust
#print axioms nondom_mixed_reconstruction
end M3Integration
