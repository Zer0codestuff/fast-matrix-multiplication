import NativeFiveStrict
import AllFieldFrobBasics
import ConductorMoments

/-! Any exact restricted output-test tape can be completed to a full
Brent tape by residual coordinate pairs whose output tests vanish
identically on the restricted space. This transfers native f5≥14
without claiming that arbitrary projections preserve full exactness. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

abbrev CompletionLabel := Fin 3×Fin 3×Fin 3×Fin 3

def OutputRestrictedExact (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (E:Submodule F (MatThree F)):Prop :=
  ∀ C∈E,∀p q r s:Fin 3,
    (∑i,T.gamma C i*T.U i p q*T.V i r s)=if q=r then C p s else 0

def completionUnit (p q:Fin 3):MatThree F:=
  fun a b=>if a=p∧b=q then 1 else 0

def outputResidualW (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (j:CompletionLabel):MatThree F:=
  (if j.2.1=j.2.2.1 then completionUnit j.2.2.2 j.1 else 0)-
    ∑i,(T.U i j.1 j.2.1*T.V i j.2.2.1 j.2.2.2) • T.W i

def outputCompletedTape (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) :
    MatrixTape F (Fin 3) (Fin 3) (Fin 3) (I⊕CompletionLabel) where
  U:=Sum.elim T.U (fun j=>completionUnit j.1 j.2.1)
  V:=Sum.elim T.V (fun j=>completionUnit j.2.2.1 j.2.2.2)
  W:=Sum.elim T.W (outputResidualW T)

theorem outputCompletion_exact (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I):
    (outputCompletedTape T).BrentExact := by
  intro p q r s a b
  rw [Fintype.sum_sum_type]
  change (∑i,T.U i p q*T.V i r s*T.W i a b)+
    (∑j:CompletionLabel,completionUnit (F:=F) j.1 j.2.1 p q*
      completionUnit (F:=F) j.2.2.1 j.2.2.2 r s*outputResidualW T j a b)=_
  have hExtra:(∑j:CompletionLabel,completionUnit (F:=F) j.1 j.2.1 p q*
      completionUnit (F:=F) j.2.2.1 j.2.2.2 r s*outputResidualW T j a b)=
    outputResidualW T (p,q,r,s) a b:=by
    simp [Fintype.sum_prod_type,completionUnit,ite_and,ite_mul,mul_ite,
      Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
  rw [hExtra]
  unfold outputResidualW
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hUnit:(if q=r then completionUnit (F:=F) s p else (0:MatThree F)) a b=
      if p=b∧q=r∧s=a then 1 else 0:=by
    by_cases hq:q=r <;> simp [hq,completionUnit,eq_comm,and_comm]
  rw [hUnit]
  ring

theorem outputResidual_gamma_zero
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (E:Submodule F (MatThree F))
    (h:OutputRestrictedExact T E) (C:MatThree F) (hC:C∈E) (j:CompletionLabel):
    (outputCompletedTape T).gamma C (Sum.inr j)=0 := by
  change tracePairLin C (outputResidualW T j)=0
  rcases j with ⟨p,q,r,s⟩
  unfold outputResidualW
  rw [map_sub,map_sum]
  have hUnit:tracePairLin C (if q=r then completionUnit (F:=F) s p else 0)=
    if q=r then C p s else 0:=by
    by_cases hq:q=r
    · simp [hq,tracePairLin,completionUnit,ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
    · simp [hq]
  rw [hUnit]
  apply sub_eq_zero.mpr
  have hh:=h C hC p q r s
  rw [←hh]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  change T.gamma C i*T.U i p q*T.V i r s=T.U i p q*T.V i r s*T.gamma C i
  ring

theorem restricted_output_five14 [IsAlgClosed F]
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (E:Submodule F (MatThree F))
    (h:OutputRestrictedExact T E) (h5:Module.finrank F E=5):
    14≤Fintype.card I := by
  let G:Finset (I⊕CompletionLabel):=(Finset.univ:Finset I).map Function.Embedding.inl
  have hG:supported (outputCompletedTape T) G E:=by
    intro C hC i hi
    cases i with
    | inl i=>exact False.elim (hi (by simp [G]))
    | inr j=>exact outputResidual_gamma_zero T E h C hC j
  have hh:=native_five14 (outputCompletion_exact T) (by decide:Fintype.card (Fin 3)=3) G E hG h5
  simpa [G] using hh

set_option pp.fullNames true
#print axioms outputCompletion_exact
#print axioms outputResidual_gamma_zero
#print axioms restricted_output_five14
end M3Integration
