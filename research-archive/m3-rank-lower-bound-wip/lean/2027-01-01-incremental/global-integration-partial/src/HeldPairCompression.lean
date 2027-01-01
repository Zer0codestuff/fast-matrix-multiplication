import RestrictedOutputCompletion

/-! Exact linear compression of a held-pair bank, by a basis of
either literal factor span. No proportionality of the opposite
bank, minimality, or tensor-rank additivity is assumed. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def heldLiteralSpan (V:I→MatThree F) (G:Finset I):Submodule F (MatThree F):=
  Submodule.span F (Set.range fun i:G=>V i.val)

theorem weighted_pair_compress_right
    (U V:I→MatThree F) (G:Finset I) (w:I→F) :
    ∃ U' V':Fin (Module.finrank F (heldLiteralSpan V G))→MatThree F,
      ∀ p q r s:Fin 3,
        (∑i∈G,w i*U i p q*V i r s)=∑j,U' j p q*V' j r s := by
  let L:=heldLiteralSpan V G
  let b:=Module.finBasis F L
  let v:G→L:=fun i=>⟨V i.val,Submodule.subset_span ⟨i,rfl⟩⟩
  let U':Fin (Module.finrank F L)→MatThree F:=
    fun j=>∑ i:G,(w i.val*(b.repr (v i)) j) • U i.val
  let V':Fin (Module.finrank F L)→MatThree F:=fun j=>(b j).val
  refine ⟨U',V',?_⟩
  intro p q r s
  have he(i:G):V i.val r s=∑j,(b.repr (v i)) j*V' j r s:=by
    have hh:∑j:Fin (Module.finrank F L),(b.repr (v i)) j • V' j=V i.val:=by
      have hh:=congrArg (fun y:L=>y.val) (b.sum_repr (v i))
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
    have hh':=(congrFun (congrFun hh r) s).symm
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh'
  have hsum:(∑i∈G,w i*U i p q*V i r s)=∑i:G,w i.val*U i.val p q*V i.val r s:=by
    rw [←Finset.sum_attach]
    rfl
  rw [hsum]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [U',V',Matrix.sum_apply,Matrix.smul_apply,Finset.sum_mul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem weighted_pair_compress_left
    (U V:I→MatThree F) (G:Finset I) (w:I→F) :
    ∃ U' V':Fin (Module.finrank F (heldLiteralSpan U G))→MatThree F,
      ∀ p q r s:Fin 3,
        (∑i∈G,w i*U i p q*V i r s)=∑j,U' j p q*V' j r s := by
  obtain ⟨V',U',h⟩:=weighted_pair_compress_right V U G w
  exact ⟨U',V',fun p q r s=>by simpa [mul_comm,mul_left_comm,mul_assoc] using h r s p q⟩

def heldPairCost (U V:I→MatThree F) (G:Finset I):Nat:=
  min (Module.finrank F (heldLiteralSpan U G)) (Module.finrank F (heldLiteralSpan V G))

theorem weighted_pair_compress_min
    (U V:I→MatThree F) (G:Finset I) (w:I→F) :
    ∃ U' V':Fin (heldPairCost U V G)→MatThree F,
      ∀ p q r s:Fin 3,
        (∑i∈G,w i*U i p q*V i r s)=∑j,U' j p q*V' j r s := by
  unfold heldPairCost
  by_cases h:Module.finrank F (heldLiteralSpan U G)≤Module.finrank F (heldLiteralSpan V G)
  · rw [min_eq_left h]
    exact weighted_pair_compress_left U V G w
  · rw [min_eq_right (by omega)]
    exact weighted_pair_compress_right U V G w

set_option pp.fullNames true
#print axioms weighted_pair_compress_right
#print axioms weighted_pair_compress_left
#print axioms weighted_pair_compress_min
end M3Integration
