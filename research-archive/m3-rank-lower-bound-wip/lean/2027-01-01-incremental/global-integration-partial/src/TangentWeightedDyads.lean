import AllFieldFrobBasics

/-! Exact finite-sum algebra for the dominant common-row tangent
obstruction. The derivative construction is separate: the lemmas
here use only the displayed first-order product rule and native
zero sandwiches. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I]

def weightedDyad (g w:I→K) (a b:I→Fin 3→K) : MatThree K :=
  ∑ i,(g i*w i) • Matrix.vecMulVec (a i) (b i)

theorem weightedDyad_transpose (g w:I→K) (a b:I→Fin 3→K) :
    (weightedDyad g w a b).transpose=weightedDyad g w b a := by
  ext p q
  simp [weightedDyad,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_expand_tangent
    (g lambda delta:I→K) (b c s r:I→Fin 3→K) (Kmat:MatThree K)
    (hr:∀ i,r i=delta i • b i+lambda i • s i+Kmat.mulVec (lambda i • b i)) :
    weightedDyad g 1 r c=weightedDyad g delta b c+
      weightedDyad g lambda s c+Kmat*weightedDyad g lambda b c := by
  ext p q
  have hK:(Kmat*weightedDyad g lambda b c) p q=
      ∑ i,(g i*lambda i)*(Kmat.mulVec (b i) p*c i q) := by
    simp only [Matrix.mul_apply,weightedDyad,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Matrix.add_apply,Matrix.add_apply,hK]
  simp only [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,Pi.one_apply,mul_one,hr,Pi.add_apply,Pi.smul_apply,
    Matrix.mulVec_smul]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_linear_combo
    (g lambda:I→K) (b c s:I→Fin 3→K) (alpha beta:K)
    (hs:∀ i,s i=alpha • b i+beta • c i) :
    weightedDyad g lambda s c=alpha • weightedDyad g lambda b c+beta • weightedDyad g lambda c c := by
  ext p q
  simp only [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Matrix.add_apply,smul_eq_mul,hs,Pi.add_apply,Pi.smul_apply,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedDyad_square_derivative_zero
    (g lambda delta:I→K) (b s r:I→Fin 3→K) (Kmat:MatThree K)
    (hr:∀ i,r i=delta i • b i+lambda i • s i+Kmat.mulVec (lambda i • b i))
    (hbb:weightedDyad g lambda b b=0)
    (hbs:weightedDyad g lambda b s=0)
    (hrb:weightedDyad g 1 r b=0) :
    weightedDyad g delta b b=0 := by
  have hs:weightedDyad g lambda s b=0:=by
    rw [←weightedDyad_transpose,hbs,Matrix.transpose_zero]
  have hh:=weightedDyad_expand_tangent g lambda delta b b s r Kmat hr
  rw [hrb,hbb,hs,Matrix.mul_zero,add_zero,add_zero] at hh
  exact hh.symm

def alternatingThreeLin : (Fin 3→K)→ₗ[K]MatThree K where
  toFun x:=!![0,x 0,x 1;-x 0,0,x 2;-x 1,-x 2,0]
  map_add' x y:=by ext p q;fin_cases p <;> fin_cases q <;> simp [add_comm]
  map_smul' c x:=by ext p q;fin_cases p <;> fin_cases q <;> simp

theorem alternatingThreeLin_injective : Function.Injective (alternatingThreeLin (K:=K)) := by
  intro x y he
  funext p
  fin_cases p
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 0) 2
  · exact congrFun (congrFun he 1) 2

def alternatingThreeBank : Submodule K (MatThree K) := (alternatingThreeLin (K:=K)).range

theorem alternatingThreeBank_finrank : Module.finrank K (alternatingThreeBank (K:=K))=3 := by
  rw [alternatingThreeBank,LinearMap.finrank_range_of_inj alternatingThreeLin_injective,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem alternatingThree_square_zero (T:MatThree K) (hT:T∈alternatingThreeBank) (v:Fin 3→K) :
    frobToDual T (Matrix.vecMulVec v v)=0 := by
  obtain ⟨x,rfl⟩:=hT
  rw [frobToDual_apply_all]
  simp [alternatingThreeLin,Matrix.vecMulVec_apply,Fin.sum_univ_three]
  ring

theorem weightedDyad_frob (T:MatThree K) (g w:I→K) (a b:I→Fin 3→K) :
    frobToDual T (weightedDyad g w a b)=
      ∑ i,(g i*w i)*frobToDual T (Matrix.vecMulVec (a i) (b i)) := by
  rw [weightedDyad,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem alternating_tangent_response_separation
    (gamma:MatThree K→I→K) (lambda delta:I→K) (hlambda:∀ i,lambda i≠0)
    (b c s r:I→Fin 3→K) (Kmat:MatThree K) (alpha beta k:K) (hk:k≠0)
    (hr:∀ i,r i=delta i • b i+lambda i • s i+Kmat.mulVec (lambda i • b i))
    (hs:∀ i,s i=alpha • b i+beta • c i)
    (hbb:∀ C,weightedDyad (gamma C) lambda b b=0)
    (hbs:∀ C,weightedDyad (gamma C) lambda b s=0)
    (hbc:∀ C,weightedDyad (gamma C) lambda b c=0)
    (hrb:∀ C,weightedDyad (gamma C) 1 r b=0)
    (hrc:∀ C,weightedDyad (gamma C) 1 r c=k • C)
    (T Q:MatThree K) (hT:T∈alternatingThreeBank)
    (he:∀ i,lambda i*frobToDual T (Matrix.vecMulVec (b i) (c i))=
      lambda i*frobToDual Q (Matrix.vecMulVec (b i) (b i))) : T=0 := by
  have hZero(C:MatThree K):weightedDyad (gamma C) delta b b=0:=
    weightedDyad_square_derivative_zero (gamma C) lambda delta b s r Kmat hr (hbb C) (hbs C) (hrb C)
  have hc(C:MatThree K):frobToDual T C=0 := by
    have hh:=weightedDyad_expand_tangent (gamma C) lambda delta b c s r Kmat hr
    rw [hrc,hbc,Matrix.mul_zero,add_zero,weightedDyad_linear_combo (gamma C) lambda b c s alpha beta hs,
      hbc,smul_zero,zero_add] at hh
    have h:=congrArg (frobToDual T) hh
    rw [map_smul,map_add,map_smul,weightedDyad_frob,weightedDyad_frob] at h
    have hz:∑ i,gamma C i*lambda i*frobToDual T (Matrix.vecMulVec (c i) (c i))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [alternatingThree_square_zero T hT (c i),mul_zero]
    rw [hz,smul_zero,add_zero] at h
    have hchange:(∑ i,gamma C i*delta i*frobToDual T (Matrix.vecMulVec (b i) (c i)))=
        ∑ i,gamma C i*delta i*frobToDual Q (Matrix.vecMulVec (b i) (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_cancel₀ (hlambda i) (he i)]
    rw [hchange,←weightedDyad_frob,hZero,map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hk
  ext i j
  have hh:=hc (Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1))
  simpa [frobToDual_apply_all,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite] using hh

set_option pp.fullNames true
#print axioms weightedDyad_transpose
#print axioms weightedDyad_expand_tangent
#print axioms weightedDyad_linear_combo
#print axioms weightedDyad_square_derivative_zero
#print axioms alternatingThreeBank_finrank
#print axioms alternatingThree_square_zero
#print axioms alternating_tangent_response_separation
end M3Integration
