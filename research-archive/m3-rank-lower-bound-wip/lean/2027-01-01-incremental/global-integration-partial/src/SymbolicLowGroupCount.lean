import SymbolicLowGroupDefinition

/-! Any remaining zero-station chart is genuinely moving, has
at most four low directions and at least eight active directions.
This is the exact starting data for the remaining high-fibre proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_low_card_of_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (hfive:∀(j:Fin 5→Fin S.n),Function.Injective j→∀i:Fin 5→I,
      (∀k,S.g (i k)=j k∧S.w (i k)≠0∧literalLowU T (i k))→False):
    (symbolicLowGroups S).card≤4 := by
  apply finite_card_le_four
  intro j hj hjmem
  have hex(k:Fin 5):∃ i:I,S.g i=j k∧S.w i≠0∧literalLowU T i:=
    (symbolicLowGroups_spec S _).mp (hjmem k)
  choose i hi' using hex
  exact hfive j hj i hi'

set_option pp.fullNames true
#print axioms symbolic_low_card_of_five
end M3Integration
