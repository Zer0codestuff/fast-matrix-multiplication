import HinvMappedCommonRowFrame
import HinvAbstractResponseGroups

/-! Invertible short Hankel branch of the genuinely moving
zero-station d3/e5 chart. The effective pair compression,
rank-two response geometry and common-row exception are all
derived from the literal tape. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mapped_hinv_cost_three_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S)
    (h:T.BrentExact) (hi:Fintype.card I=21)
    (hV:∀i,T.V i≠0)
    (hQ:∃y:Fin 4→SourceClosure K,(chartResponseFrame D.chart D.b y).det≠0)
    (j:Fin S.S.n) (hj:3≤symbolicGroupCost S.S j):False := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  let R:=Submodule.span L (Set.range D.b)
  have hn8:8≤S.S.n:=S.hn
  let t:Fin S.S.n→L:=fun j=>e (S.S.t j)
  have ht:Function.Injective t:=e.injective.comp S.S.ht
  have hL(j:Fin S.S.n):mappedGroupResponse D j≤R:=mappedGroupResponse_le_frame D j
  have hL0(j:Fin S.S.n):mappedGroupResponse D j≠⊥:=mappedGroupResponse_nonzero S D hV j
  have hz:=mappedGroupResponse_node_zero S D
  let cost:=symbolicGroupCost S.S
  change 3≤cost j at hj
  have hr:Module.finrank L R≤2:=by
    change Module.finrank L (Submodule.span L (Set.range D.b))≤2
    simpa [Set.finrank] using finrank_range_le_card (R:=L) D.b
  have hFull:mappedGroupResponse D j=R:=by
    apply Submodule.eq_of_le_of_finrank_le (hL j)
    have hdim:2≤Module.finrank L (mappedGroupResponse D j):=by
      by_contra! h
      have h':Module.finrank (SourceClosure K) (mappedGroupResponse D j)≤1:=Nat.le_of_lt_succ h
      have hh:=mappedGroupResponse_small_cost S D hV j h'
      change cost j≤1 at hh
      omega
    change Module.finrank L R≤Module.finrank L (mappedGroupResponse D j)
    omega
  obtain ⟨r,hr,hrow⟩:=mappedGroupResponse_cost_three_common_row S D h hi.le j (by omega:3≤symbolicGroupCost S.S j)
  obtain ⟨l,A,hl,hA,hFact⟩:=mapped_common_row_frame S D j r hrow hFull hQ
  have hRoot(j:Fin S.S.n):(chartResponseFrame D.chart D.b (fun i=>eval ![1,t j] (D.chart.k i))).det=0:=by
    obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (hL0 j)
    exact chart_response_det_zero_of_nonzero_group_column D.chart D.b _ v hv0 (hL j hv) (hz j v hv)
  exact hinv_common_row_response_terminal D.chart D.b D.hGuard l hl A hA hFact t ht
    (by rw [Fintype.card_fin];omega) hRoot

set_option pp.fullNames true
#print axioms mapped_hinv_cost_three_impossible
end M3Integration
