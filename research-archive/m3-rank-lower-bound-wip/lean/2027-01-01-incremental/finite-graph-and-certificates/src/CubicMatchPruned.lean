import GraphForcedTransfer
import CubicNoMatch
namespace M3Graph
theorem cube_forced_graph (g:Graph) (hb:g.bounded ns333=true)
    (hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true):g.forcedEdge ns333=true:=
  graph_forced_ofSignal ns333 g hb hf

def cubicFastBlock (A:List Nat) (Bs:List (List Nat)) : List Graph:=
  if pairMatch 3 3 (transposeRowMask A 3) then
    (Bs.filter fun B=>pairMatch 3 3 (rowEdgeMask B 3)).flatMap fun B=>
      ((rowMaskLists 3 A B).map (fun M=>highGraph A B 3 (rowEdgeMask M B.length))).filter
        (fun g=>pairMatch 3 3 g.ab && degreesOK ns333 g && g.forcedEdge ns333)
  else []

theorem cubic_fast_mem_block (A:List Nat) (g:Graph) (hg:g∈cubicAtA A) (hb:g.bounded ns333=true)
    (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true) (hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true)
    (blocks:List (List (List Nat))) (he:hitRows3=blocks.flatten):∃Bs∈blocks,g∈cubicFastBlock A Bs:=by
  have hmatch:=cube_match_masks g hb hm
  have hforce:=cube_forced_graph g hb hf
  obtain ⟨hraw,hgood⟩:=List.mem_filter.mp hg
  have hd:degreesOK ns333 g=true:=(Bool.and_eq_true_iff.mp hgood).1
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hraw
  obtain ⟨M,hM,rfl⟩:=List.mem_map.mp hM
  rw [he] at hB
  obtain ⟨Bs,hBs,hBB⟩:=List.mem_flatten.mp hB
  refine ⟨Bs,hBs,?_⟩
  unfold cubicFastBlock
  have hca : pairMatch 3 3 (transposeRowMask A 3)=true := hmatch.2.2
  rw [if_pos hca]
  apply List.mem_flatMap.mpr
  refine ⟨B,List.mem_filter.mpr ⟨hBB,hmatch.2.1⟩,?_⟩
  exact List.mem_filter.mpr ⟨hM,by simp [hmatch.1,hd,hforce]⟩
end M3Graph
#print axioms M3Graph.cube_match_masks
#print axioms M3Graph.cube_no_match_A
#print axioms M3Graph.cubic_fast_mem_block
