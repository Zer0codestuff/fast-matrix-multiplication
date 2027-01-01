import HinvMappedGroupGeometry
import GroupNativeQuarticCost

/-! The exact native quartic coefficient bank and its effective
compression cost are combined with mapped response groups. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicGroupCost {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (j:Fin S.n):Nat:=
  heldPairCost (symbolicTape T).U (symbolicTape T).V (activeGroup S.g S.w j)

theorem symbolic_group_cost_total {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (S:RationalZeroStationData T):
    14≤∑ j:Fin S.n,symbolicGroupCost S j:=
  native_quartic_group_cost (symbolicTape T) (symbolicTape_exact h) S.C S.hCI S.g S.w S.t S.hC

theorem mappedGroupResponse_node_zero {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (j:Fin S.S.n):
    ∀ v∈mappedGroupResponse D j,
    responseAtNormal D.chart.N D.chart.B
      (D.chart.B.equivFun.symm (fun p=>eval ![1,sourceClosureEmbedding K (S.S.t j)] (D.chart.k p))) v=0 := by
  let y:Fin 4→SourceClosure K:=fun p=>eval ![1,sourceClosureEmbedding K (S.S.t j)] (D.chart.k p)
  let f:=responseAtNormal D.chart.N D.chart.B (D.chart.B.equivFun.symm y)
  have hker:mappedGroupResponse D j≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    let eta:=extendedSymbolicSource K
    let T':=extendedSymbolicTape T
    let p:=fun a b=>sourceClosureEmbedding K (D.probe a b)
    have hgi:S.S.g i.val=j:=((activeGroup_mem S.S.g S.S.w j i.val).mp i.property).1
    have hwi:S.S.w i.val≠0:=((activeGroup_mem S.S.g S.S.w j i.val).mp i.property).2
    have hh:=extendedNode_U_eval S i.val hwi
    rw [hgi] at hh
    have hx:(![1,sourceClosureEmbedding K (S.S.t j)]:Fin 2→SourceClosure K)≠0:=by
      intro hz
      have hh:=congrFun hz 0
      simp at hh
    have hK:=D.chart.hK _ hx
    have hVer:(fun k=>eval ![1,sourceClosureEmbedding K (S.S.t j)] (binaryVeronese k))=
        veroneseHom 1 (sourceClosureEmbedding K (S.S.t j)) 2:=binaryVeronese_eval_hom _
    have hZero:(D.chart.M y).mulVec (veroneseHom 1 (sourceClosureEmbedding K (S.S.t j)) 2)=0:=by
      rw [←hVer]
      exact hK.2
    change responseAtNormal D.chart.N D.chart.B (D.chart.B.equivFun.symm y)
      (chartResponseColumn T' eta D.chart p i.val)=0
    rw [chart_response_at_coordinates,←Matrix.mulVec_mulVec,hh,Matrix.mulVec_smul,
      ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,extendedNode_gauge D j,hZero,
      Matrix.mulVec_zero,smul_zero,map_zero]
  intro v hv
  exact LinearMap.mem_ker.mp (hker hv)

theorem mappedGroupResponse_small_cost
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (hV:∀i,T.V i≠0) (j:Fin S.S.n)
    (hRank:Module.finrank (SourceClosure K) (mappedGroupResponse D j)≤1):
    symbolicGroupCost S.S j≤1 := by
  rw [mappedGroupResponse_rank S D j] at hRank
  obtain ⟨i,hg,hw⟩:=S.S.hact j
  exact symbolic_group_proj_rank_one_cost T D.probe D.hProbe D.hAnn hV _
    ⟨i,by simp [activeGroup,hg,hw]⟩ hRank

theorem mappedGroupResponse_cost_three_common_row
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S) (h:T.BrentExact) (hi:Fintype.card I≤21) (j:Fin S.S.n)
    (hc:3≤symbolicGroupCost S.S j):
    ∃ r:Fin 3→K,r≠0∧∀i∈activeGroup S.S.g S.S.w j,∃ v:Fin 3→K,T.V i=Matrix.vecMulVec v r := by
  let G:=activeGroup S.S.g S.S.w j
  have hLow:j∈S.low:=by
    by_contra hn
    obtain ⟨U,hU⟩:=S.highSpec j hn
    have hOne:Module.finrank (SourceField K) (heldLiteralSpan (symbolicTape T).U G)≤1:=by
      apply heldLiteralSpan_le_one _ G U
      intro i hi
      exact Submodule.mem_span_singleton.mpr ⟨S.sigma i,(hU i
        ((activeGroup_mem S.S.g S.S.w j i).mp hi).1 ((activeGroup_mem S.S.g S.S.w j i).mp hi).2).symm⟩
    have hh:=hc.trans (min_le_left _ _)
    change 3≤Module.finrank (SourceField K) (heldLiteralSpan (symbolicTape T).U G) at hh
    omega
  have hLength:=symbolic_low_group_card P hd S h hi j hLow
  have hR:Module.finrank (SourceClosure K) (Submodule.span (SourceClosure K) (Set.range D.b))≤2:=by
    simpa [Set.finrank] using finrank_range_le_card (R:=SourceClosure K) D.b
  have hRank:Module.finrank (SourceClosure K) (mappedGroupResponse D j)≤2:=
    (Submodule.finrank_mono (mappedGroupResponse_le_frame D j)).trans hR
  rw [mappedGroupResponse_rank S D j] at hRank
  exact symbolic_group_cost_three_common_row T G hLength D.probe D.hProbe D.hAnn hRank hc

set_option pp.fullNames true
#print axioms symbolic_group_cost_total
#print axioms mappedGroupResponse_node_zero
#print axioms mappedGroupResponse_small_cost
#print axioms mappedGroupResponse_cost_three_common_row
end M3Integration
