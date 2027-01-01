import HinvMappedNonsingularFrame
import HinvMappedCostThree

/-! The two-dimensional actual projected response bank is excluded
by the cost-at-most-two theorem, or the exact common-row cost-three
branch. Separating this dispatch keeps the source closure elaboration
bounded, without changing mathematical hypotheses. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mapped_hinv_large_frame_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S)
    (h:T.BrentExact) (hi:Fintype.card I=21)
    (hV:∀i,T.V i≠0)
    (hB:LinearIndependent (SourceClosure K) D.b):False := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  have hQ:=mapped_hinv_frame_nonsingular S D h hB
  let t:Fin S.S.n→L:=fun j=>e (S.S.t j)
  have ht:Function.Injective t:=e.injective.comp S.S.ht
  let cost:=symbolicGroupCost S.S
  have hcost:14≤∑j,cost j:=symbolic_group_cost_total h S.S
  by_cases hcap:∀j,cost j≤2
  · exact hinv_cost_at_most_two_terminal D.chart D.b hB D.hGuard hQ
      t ht (mappedGroupResponse D) (mappedGroupResponse_le_frame D)
      (mappedGroupResponse_nonzero S D hV) (mappedGroupResponse_node_zero S D)
      cost hcost hcap (mappedGroupResponse_small_cost S D hV)
  push Not at hcap
  obtain ⟨j,hj⟩:=hcap
  have hj':3≤cost j:=Nat.succ_le_of_lt hj
  exact mapped_hinv_cost_three_impossible S D h hi hV hQ j hj'

set_option pp.fullNames true
#print axioms mapped_hinv_large_frame_impossible
end M3Integration
