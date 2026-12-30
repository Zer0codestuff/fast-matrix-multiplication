import CubePriorityData
import CubicMatchPruned
import HighStabilizer
namespace M3Graph

theorem cube_graph_rows_normalized (g:Graph) (hh:CubeRowReady g):∃h∈g.orbit ns333,rowMasksFromGraph ns333 h 0 2∈canonRows3:=by
  let A:=rowMasksFromGraph ns333 g 0 2
  have hAs:A.mergeSort (·≤·)∈hitRows3:=sort_hits3 A (by simp [A,rowMasks_length,Counts.size,ns333]) hh.A_hits hh.A_rows
  obtain ⟨p,hp,hpc⟩:=cubeCanon_normalize _ hAs
  obtain ⟨h,ho,hA,hB⟩:=relabel_sorted_rows ns333 g p hp
  refine ⟨h,ho,?_⟩
  rw [hA,←permRows_perm_invariant p (List.mergeSort_perm A _)]
  exact hpc

theorem cube_graph_stab (g:Graph) (hh:CubeRowReady g) (A B:List Nat)
    (hA:rowMasksFromGraph ns333 g 0 2=A) (hB:rowMasksFromGraph ns333 g 1 2=B)
    (reps stab:List (List Nat)) (hc:stabCheck 3 A hitRows3 reps stab=true)
    (hBs:B.mergeSort (·≤·)∈hitRows3):∃h∈g.orbit ns333,
      rowMasksFromGraph ns333 h 0 2=A ∧ h∈cubicAtA A ∧ h∈cubicWeakBlock A reps:=by
  obtain ⟨p,hp,hAp,hBp⟩:=stabChoice 3 A hitRows3 reps stab hc (B.mergeSort (·≤·)) hBs
  obtain ⟨h,ho,hA',hB'⟩:=relabel_sorted_rows ns333 g p hp
  let Ah:=rowMasksFromGraph ns333 h 0 2
  let Bh:=rowMasksFromGraph ns333 h 1 2
  let Mh:=rowMasksFromGraph ns333 h 0 1
  have hAe:Ah=A:=by rw [show Ah=permRows p (rowMasksFromGraph ns333 g 0 2) from hA',hA,hAp]
  have hBm:Bh∈reps:=by rw [show Bh=permRows p (rowMasksFromGraph ns333 g 1 2) from hB',hB,←permRows_perm_invariant p (List.mergeSort_perm B _)];exact hBp
  obtain ⟨hBhits,hBrows,hdegree,hshape,hrow⟩:=hh.orbit_rows h ho
  have hBsorted:Bh.Pairwise (·≤·):=by
    rw [show Bh=permRows p (rowMasksFromGraph ns333 g 1 2) from hB']
    exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  have hbL:Bh.length=3:=by simp [Bh,rowMasks_length,Counts.size,ns333]
  have haL:Ah.length=3:=by simp [Ah,rowMasks_length,Counts.size,ns333]
  have hmL:Mh.length=3:=by simp [Mh,rowMasks_length,Counts.size,ns333]
  have hBc:Bh∈hitRows3:=hitRows3_complete _ hbL hBhits hBsorted hBrows
  have hMc:Mh∈rowMaskLists 3 Ah Bh:=by
    apply rowMaskLists_complete _ _ _ _ (hmL.trans haL.symm)
    intro i hi
    have hi':i<3:=by simpa [haL] using hi
    have him:i<Mh.length:=by omega
    rw [←rowAt_eq_getElem Ah i hi,←rowAt_eq_getElem Mh i him]
    refine ⟨?_,hrow i hi'⟩
    rw [hbL]
    exact rowMasks_bound ns333 h 0 1 i (by simpa [Counts.size,ns333] using hi')
  have hrec:highGraph Ah Bh 3 (rowEdgeMask Mh Bh.length)=h:=by
    rw [hbL]
    exact reconstruct_from_rowMasks ns333 h (Graph.orbit_bounded ns333 g h ho)
  have hmem:h∈(rowMaskLists 3 A Bh).map (fun M=>highGraph A Bh 3 (rowEdgeMask M Bh.length)):=by
    rw [←hAe]
    exact List.mem_map.mpr ⟨Mh,hMc,hrec⟩
  refine ⟨h,ho,hAe,?_,?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨Bh,hBc,hmem⟩,by simp [hdegree,hshape]⟩
  · exact List.mem_flatMap.mpr ⟨Bh,hBm,List.mem_filter.mpr ⟨hmem,hdegree⟩⟩

theorem cubic_fast_of_weak_block (A:List Nat) (Bs:List (List Nat)) (g:Graph)
    (hg:g∈cubicWeakBlock A Bs) (hb:g.bounded ns333=true)
    (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true):g∈cubicFastBlock A Bs:=by
  have hmatch:=cube_match_masks g hb hm
  have hforce:=cube_forced_graph g hb hf
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hg
  obtain ⟨hM,hd⟩:=List.mem_filter.mp hM
  obtain ⟨M,hM,rfl⟩:=List.mem_map.mp hM
  unfold cubicFastBlock
  have hca : pairMatch 3 3 (transposeRowMask A 3)=true := hmatch.2.2
  rw [if_pos hca]
  apply List.mem_flatMap.mpr
  refine ⟨B,List.mem_filter.mpr ⟨hB,hmatch.2.1⟩,?_⟩
  exact List.mem_filter.mpr ⟨hM,by simp [hmatch.1,hd,hforce]⟩

def cubePriorityBlock (A:List Nat) (Bs:List (List Nat)):List Graph:=(cubicFastBlock A Bs).filter (cubePreferred A)

theorem cubePriority_mem_blocks (A:List Nat) (Bs:List (List Nat)) (blocks:List (List (List Nat)))
    (he:Bs=blocks.flatten) (g:Graph) (hg:g∈cubePriorityBlock A Bs):∃B∈blocks,g∈cubePriorityBlock A B:=by
  obtain ⟨hraw,hpref⟩:=List.mem_filter.mp hg
  unfold cubicFastBlock at hraw
  split at hraw
  · rename_i hA
    obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hraw
    obtain ⟨hB,hmatch⟩:=List.mem_filter.mp hB
    rw [he] at hB
    obtain ⟨Bt,hBt,hB'⟩:=List.mem_flatten.mp hB
    refine ⟨Bt,hBt,List.mem_filter.mpr ⟨?_,hpref⟩⟩
    unfold cubicFastBlock
    rw [if_pos hA]
    exact List.mem_flatMap.mpr ⟨B,List.mem_filter.mpr ⟨hB',hmatch⟩,hM⟩
  · simp at hraw
end M3Graph
#print axioms M3Graph.cube_graph_stab
#print axioms M3Graph.cubic_fast_of_weak_block
#print axioms M3Graph.cubePriority_mem_blocks
