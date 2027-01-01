import CriticalPencilRankOne
import PhysicalRowPlaneCap
/-! Count support after projecting a nonzero physical row. The null
projection lives in a literal physical plane of capacity eight,
while each surviving critical node has capacity three. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Atoms M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem projectedActive_lower_bound (S:CriticalSecondData T eta) (h:T.BrentExact)
    (hI:Fintype.card I=21) (c:Fin 3→K) (hc:c≠0) :
    S.active.card≤(S.projectedActive c).card+8 := by
  classical
  let G:=S.active.filter (fun i=>Matrix.vecMul c (T.W i)=0)
  have hh:G.card≤8:=h.W_row_ann_card_le_eight hI c hc G (fun i hi=>(Finset.mem_filter.mp hi).2)
  have he:=Finset.card_filter_add_card_filter_not (s:=S.active) (fun i=>Matrix.vecMul c (T.W i)=0)
  change G.card+(S.projectedActive c).card=S.active.card at he
  omega

theorem projectedActive_card_le_three_times_nodes (S:CriticalSecondData T eta)
    (c:Fin 3→K) (hcap:EvalPointCapacity T eta):
    (S.projectedActive c).card≤3*((S.projectedActive c).image S.t).card := by
  classical
  let G:=S.projectedActive c
  calc
    _=∑ b∈G.image S.t,(G.filter (fun i=>S.t i=b)).card:=Finset.card_eq_sum_card_image S.t G
    _≤∑ b∈G.image S.t,3:=by
      apply Finset.sum_le_sum
      intro b hb
      apply S.node_group_capacity hcap _ b
      intro i hi
      have hG:i∈G:=(Finset.mem_filter.mp hi).1
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2,(Finset.mem_filter.mp hi).2⟩
    _=3*(G.image S.t).card:=by simp [mul_comm]

#print axioms projectedActive_lower_bound
#print axioms projectedActive_card_le_three_times_nodes
end CriticalSecondData
end M3Foundation
