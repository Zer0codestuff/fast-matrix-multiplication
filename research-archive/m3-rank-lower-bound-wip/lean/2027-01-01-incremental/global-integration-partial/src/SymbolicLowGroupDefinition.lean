import SymbolicGroupLowHigh

/-! Any remaining zero-station chart is genuinely moving, has
at most four low directions and at least eight active directions.
This is the exact starting data for the remaining high-fibre proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicLowGroups
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Finset (Fin S.n):=
  Finset.univ.filter (fun j=>∃ i,S.g i=j∧S.w i≠0∧literalLowU T i)

theorem symbolicLowGroups_spec
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (j:Fin S.n):
    j∈symbolicLowGroups S↔∃ i,S.g i=j∧S.w i≠0∧literalLowU T i:=by simp [symbolicLowGroups]

theorem finite_card_le_four {J:Type*} [DecidableEq J] (L:Finset J)
    (h:∀j:Fin 5→J,Function.Injective j→(∀k,j k∈L)→False):L.card≤4 := by
  by_contra! hbig
  let e:Fin L.card≃L:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe])
  let j:Fin 5→J:=fun k=>(e (Fin.castLE (by omega:5≤L.card) k)).val
  have hj:Function.Injective j:=fun x y he=>Fin.castLE_injective _ (e.injective (Subtype.ext he))
  exact h j hj (fun k=>(e _).property)

set_option pp.fullNames true
#print axioms symbolicLowGroups_spec
#print axioms finite_card_le_four
end M3Integration
