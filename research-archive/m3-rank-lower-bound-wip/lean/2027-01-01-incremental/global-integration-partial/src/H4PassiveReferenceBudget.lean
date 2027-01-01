import ArbitraryGaugeHighSpan
import CapacityIntegration
import LiteralThreeCapacityTerminal

/-! All literal high labels at fixed passive references lie in one
three-dimensional literal coefficient space. The actual sharp
ordinary span3 cap≤5 thus counts labels, not just distinct nodes. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Foundation M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem high_fixed_reference_label_count
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)) (d:Nat)
    (hP:∀i j,(P i j).IsHomogeneous d) (hd:d≤1) (hDet:P.det≠0)
    (G:Finset I) (v:I→Fin 3→K)
    (hHigh:∀i∈G,∀a b:Fin 3→K,T.U i≠Matrix.vecMulVec a b)
    (hv:∀i∈G,v i≠0)
    (hcross:∀i∈G,∀r s,symbolicMatrixEvalPoly (T.U i) r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
      (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*symbolicMatrixEvalPoly (T.U i) s):
    G.card≤5 := by
  let S:=Submodule.span K (Set.range (arbitraryGaugeLiteralColumn P))
  have hS:Module.finrank K S≤3:=by
    change Module.finrank K (Submodule.span K (Set.range (arbitraryGaugeLiteralColumn P)))≤3
    simpa [Set.finrank] using finrank_range_le_card (R:=K) (arbitraryGaugeLiteralColumn P)
  have hle:labelSpan (K:=K) T.U G≤S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact arbitrary_reference_high_literal_span P d hP hd hDet (T.U i.val) (hHigh i i.property) (v i.val)
      (hv i i.property) (hcross i i.property)
  exact M3Native.literalThreeCapacity_U h hi G ((Submodule.finrank_mono hle).trans hS)

set_option pp.fullNames true
#print axioms high_fixed_reference_label_count
end M3Integration
