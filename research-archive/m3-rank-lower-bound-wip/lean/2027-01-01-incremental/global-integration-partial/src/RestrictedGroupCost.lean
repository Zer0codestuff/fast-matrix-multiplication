import HeldPairCompression
import RestrictedOutputScalarExtension

/-! The sum of exact group compression costs is at least fourteen
for a native five-dimensional output-test restriction. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I J:Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def activeGroup (g:I→J) (w:I→F) (j:J):Finset I:=
  Finset.univ.filter (fun i=>g i=j∧w i≠0)

theorem restricted_group_cost_bound
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (E:Submodule F (MatThree F))
    (h:OutputRestrictedExact T E) (h5:Module.finrank F E=5)
    (g:I→J) (w:I→F) (W:J→MatThree F)
    (hG:∀ C∈E,∀i,T.gamma C i=w i*tracePairLin C (W (g i))):
    14≤∑j:J,heldPairCost T.U T.V (activeGroup g w j) := by
  let cost(j:J):Nat:=heldPairCost T.U T.V (activeGroup g w j)
  have he(j:J):∃ U' V':Fin (cost j)→MatThree F,
      ∀ p q r s:Fin 3,
        (∑i∈activeGroup g w j,w i*T.U i p q*T.V i r s)=∑l,U' l p q*V' l r s :=
    weighted_pair_compress_min T.U T.V (activeGroup g w j) w
  choose U V hUV using he
  let T':MatrixTape F (Fin 3) (Fin 3) (Fin 3) (Σj:J,Fin (cost j)):=
    ⟨fun i=>U i.1 i.2,fun i=>V i.1 i.2,fun i=>W i.1⟩
  have hT':OutputRestrictedExact T' E:=by
    intro C hC p q r s
    rw [←h C hC p q r s]
    change (∑i:Σj:J,Fin (cost j),tracePairLin C (W i.1)*U i.1 i.2 p q*V i.1 i.2 r s)=_
    rw [Fintype.sum_sigma]
    have hsum(j:J):(∑l:Fin (cost j),tracePairLin C (W j)*U j l p q*V j l r s)=
        tracePairLin C (W j)*(∑i∈activeGroup g w j,w i*T.U i p q*T.V i r s):=by
      rw [hUV j,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    simp_rw [hsum]
    let f:I→F:=fun i=>T.gamma C i*T.U i p q*T.V i r s
    have hf(j:J):tracePairLin C (W j)*(∑i∈activeGroup g w j,w i*T.U i p q*T.V i r s)=
      ∑i∈Finset.univ.filter (fun i=>g i=j),f i:=by
      rw [Finset.mul_sum]
      rw [show activeGroup g w j=(Finset.univ.filter (fun i=>g i=j)).filter (fun i=>w i≠0) by ext i;simp [activeGroup,and_assoc]]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      have hig: g i=j:=(Finset.mem_filter.mp hi).2
      by_cases hw:w i=0
      · simp [hw,f,hG C hC]
      · simp only [hw,ne_eq,not_false_eq_true,if_true,f,hG C hC,hig]
        ring
    simp_rw [hf]
    exact Finset.sum_fiberwise Finset.univ g f
  simpa [T',cost,Fintype.card_sigma] using restricted_output_five14_field T' E hT' h5

set_option pp.fullNames true
#print axioms restricted_group_cost_bound
end M3Integration
