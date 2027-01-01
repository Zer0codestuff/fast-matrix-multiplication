import RestrictedOutputCompletion
import ConductorScalarExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The exact five-test lower bound holds over the rational source
field as well: complete first, retain the five independent tests,
then extend the full tape to its algebraic closure. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem restricted_output_five14_field
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (E:Submodule F (MatThree F))
    (h:OutputRestrictedExact T E) (h5:Module.finrank F E=5):
    14≤Fintype.card I := by
  let L:=AlgebraicClosure F
  let e:F→+*L:=algebraMap F L
  let b:=Module.finBasisOfFinrankEq F E h5
  let C:Fin 5→MatThree F:=fun j=>(b j).val
  have hCI:LinearIndependent F C:=b.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  let C':Fin 5→MatThree L:=fun j=>(C j).map e
  have hCI':LinearIndependent L C':=physical_test_linearIndependent_map e C hCI
  let E':Submodule L (MatThree L):=Submodule.span L (Set.range C')
  have hE':Module.finrank L E'=5:=by
    change Module.finrank L (Submodule.span L (Set.range C'))=5
    rw [finrank_span_eq_card hCI',Fintype.card_fin]
  let T':= (outputCompletedTape T).map e
  let G:Finset (I⊕CompletionLabel):=(Finset.univ:Finset I).map Function.Embedding.inl
  have hG:supported T' G E':=by
    intro D hD i hi
    let f:MatThree L→ₗ[L]L:= (LinearMap.proj i).comp T'.gammaLin
    have hsub:E'≤f.ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change T'.gamma (C' j) i=0
      cases i with
      | inl i=>exact False.elim (hi (by simp [G]))
      | inr i=>
        change ((outputCompletedTape T).map e).gamma ((C j).map e) (Sum.inr i)=0
        rw [gamma_map,outputResidual_gamma_zero T E h _ (b j).property,map_zero]
    exact LinearMap.mem_ker.mp (hsub hD)
  have hh:=native_five14 ((outputCompletion_exact T).map e) (by decide:Fintype.card (Fin 3)=3) G E' hG hE'
  simpa [G] using hh

set_option pp.fullNames true
#print axioms restricted_output_five14_field
end M3Integration
