import SymbolicHighGroupCount
import SymbolicZeroStationLowGroups
import RationalSevenGroupExclusion

/-! Any remaining zero-station chart is genuinely moving, has
at most four low directions and at least eight active directions.
This is the exact starting data for the remaining high-fibre proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]


structure RationalMovingZeroStation (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (P:FixedGenericProfile T) (hd:P.d=3) where
  S:RationalZeroStationData T
  hn:8≤S.n
  sigma:I→SourceField K
  hactive:∀ i,S.w i≠0↔symbolicZeroStationWord P hd i≠0
  hsigma:∀ i,S.w i≠0→sigma i≠0
  hEval:∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
    sigma i • S.A (affineQuad (S.t (S.g i)))
  low:Finset (Fin S.n)
  hlow:low.card≤4
  lowSpec:∀ j,j∈low↔∃ i,S.g i=j∧S.w i≠0∧literalLowU T i
  highSpec:∀ j∉low,∃ U:MatThree (SourceField K),∀ i,S.g i=j→S.w i≠0→(symbolicTape T).U i=sigma i • U

theorem symbolic_zeroStation_moving_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5) :
    Nonempty (RationalMovingZeroStation T P hd) := by
  obtain ⟨S,hdyad⟩:=symbolic_zeroStation_native_data P hm hi hnone hd he
  obtain ⟨hactive,sigma,hsigma,hA⟩:=rational_chart_active_iff hm hi P hd S hdyad
  let L:=symbolicLowGroups S
  have hLc:(symbolicLowGroups S).card≤4:=symbolic_low_card_of_five S
    (five_symbolic_low_nodes_impossible P hm hi hnone hd he S hactive sigma hsigma hA)
  have hHigh:=symbolic_high_group_spec S sigma hsigma hA
  have hn:=symbolic_moving_ge_eight hm.1 S sigma hA hLc hHigh
  exact ⟨⟨S,hn,sigma,hactive,hsigma,hA,L,hLc,symbolicLowGroups_spec S,hHigh⟩⟩

set_option pp.fullNames true
#print axioms symbolic_zeroStation_moving_data
end M3Integration
