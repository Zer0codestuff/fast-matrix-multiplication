import ScalarExtensionSpanRank
import HinvGroupCostRigidity

/-! Reflection of all literal held-pair and projected-group
dimensions from the algebraic closure of the rational source
field to the rational source field itself. This is the exact
interface needed for the rank-three common-row exception. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F L I P Q:Type*} [Field F] [Field L] [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def matrixFlatEquiv : Matrix P Q F≃ₗ[F](P×Q→F) where
  toFun M:=fun j=>M j.1 j.2
  invFun v:=fun p q=>v (p,q)
  left_inv M:=rfl
  right_inv v:=by funext j;cases j;rfl
  map_add' X Y:=rfl
  map_smul' c X:=rfl

theorem scalar_extension_matrix_span_finrank (e:F→+*L) (v:I→Matrix P Q F):
    Module.finrank L (Submodule.span L (Set.range fun i=>(v i).map e))=
      Module.finrank F (Submodule.span F (Set.range v)) := by
  let fF:=matrixFlatEquiv (P:=P) (Q:=Q) (F:=F)
  let fL:=matrixFlatEquiv (P:=P) (Q:=Q) (F:=L)
  rw [←fF.finrank_map_eq (Submodule.span F (Set.range v)),
    ←fL.finrank_map_eq (Submodule.span L (Set.range fun i=>(v i).map e)),
    Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]
  exact scalar_extension_span_finrank e (fF ∘ v)

theorem heldLiteralSpan_scalar_extension (e:F→+*L)
    (v:I→MatThree F) (G:Finset I):
    Module.finrank L (heldLiteralSpan (fun i=>(v i).map e) G)=
      Module.finrank F (heldLiteralSpan v G) :=
  scalar_extension_matrix_span_finrank e (fun i:G=>v i.val)

theorem projectedBank_scalar_extension (e:F→+*L)
    (probe:Fin 2→Fin 3→F) (M:MatThree F):
    projectedVBank (fun i j=>e (probe i j)) (M.map e)=(projectedVBank probe M).map e:=by
  change (Matrix.of probe).map e*M.map e=((Matrix.of probe)*M).map e
  rw [Matrix.map_mul]

theorem projectedGroup_scalar_extension (e:F→+*L)
    (probe:Fin 2→Fin 3→F) (v:I→MatThree F) (G:Finset I):
    Module.finrank L
      ((heldLiteralSpan (fun i=>(v i).map e) G).map (projectedVBank (fun i j=>e (probe i j))))=
      Module.finrank F ((heldLiteralSpan v G).map (projectedVBank probe)) := by
  rw [heldLiteralSpan,heldLiteralSpan,Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]
  have hEq: (projectedVBank (fun i j=>e (probe i j))) ∘ (fun i:G=>(v i.val).map e)=
      fun i:G=>(projectedVBank probe (v i.val)).map e:=funext (fun i=>projectedBank_scalar_extension e probe (v i.val))
  rw [hEq]
  exact scalar_extension_matrix_span_finrank e (fun i:G=>projectedVBank probe (v i.val))

set_option pp.fullNames true
#print axioms scalar_extension_matrix_span_finrank
#print axioms heldLiteralSpan_scalar_extension
#print axioms projectedGroup_scalar_extension
end M3Integration
