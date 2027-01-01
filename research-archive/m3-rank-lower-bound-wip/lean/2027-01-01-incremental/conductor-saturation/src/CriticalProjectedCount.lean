import CriticalProjectedOne
/-! Count support after projecting a nonzero physical row. The null
projection lives in a literal physical plane of capacity eight,
while each surviving critical node has capacity three. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem projectedRankThree_pencil_impossible (S:CriticalSecondData T eta)
    (h:T.BrentExact) (hI:Fintype.card I=21) (c:Fin 3→K) (hc:c≠0)
    (hcap:EvalPointCapacity T eta) (hact:18≤S.active.card)
    (hP:S.relationPencil≤pairBankSpan (projectedRowPair T eta S.z0 S.z1 c))
    (hD:Module.finrank K (pairBankSpan (projectedRowPair T eta S.z0 S.z1 c))≤3) :
    False := by
  have hn:=S.projected_nodes_three c hP hD
  have hcount:=S.projectedActive_card_le_three_times_nodes c hcap
  have hlow:=S.projectedActive_lower_bound h hI c hc
  omega

#print axioms projectedRankThree_pencil_impossible
end CriticalSecondData
end M3Foundation
