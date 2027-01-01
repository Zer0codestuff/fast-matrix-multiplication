import ForcedHighCert
import NormalizedCoverage
import PrimitiveSort
namespace M3Graph

def stabCheck (c:Nat) (A:List Nat) (BList reps stab:List (List Nat)):Bool:=
  (stab.all fun p=>(perms c).contains p && permRowsFast p A==A) &&
  (BList.all fun B=>stab.any fun p=>reps.contains (permRowsFast p B))

theorem stabChoice (c:Nat) (A:List Nat) (BList reps stab:List (List Nat)) (hc:stabCheck c A BList reps stab=true)
    (B:List Nat) (hB:B∈BList):∃p,p.Perm (List.range c)∧permRows p A=A∧permRows p B∈reps:=by
  unfold stabCheck at hc
  obtain ⟨h0,h1⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨p,hp,hB'⟩:=List.any_eq_true.mp (List.all_eq_true.mp h1 B hB)
  obtain ⟨hp0,hA⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h0 p hp)
  exact ⟨p,perms_sound c (List.contains_iff_mem.mp hp0),by rw [permRows_eq_fast];exact beq_iff_eq.mp hA,by rw [permRows_eq_fast];exact List.contains_iff_mem.mp hB'⟩

/-- First normalize A, retaining the actual two row banks, rather than only the
membership in the larger candidate list. -/
theorem high_graph_rows_normalized (s:Counts) (g:Graph) (hh:HighRowReady s g)
    (hc:hitCanonCheck s.a s.c=true):∃h∈g.orbit s,
      rowMasksFromGraph s h 0 2∈canonHitRows s.a s.c ∧ rowMasksFromGraph s h 1 2∈hitRows s.b s.c:=by
  let A:=rowMasksFromGraph s g 0 2
  have hAs : A.mergeSort (·≤·)∈hitRows s.a s.c :=
    sort_hits _ _ A (by simp [A,rowMasks_length,Counts.size]) hh.A_hits hh.A_rows
  obtain ⟨p,hp,hpc⟩:=hitCanon_normalize s.a s.c _ hAs hc
  obtain ⟨h,ho,hA,hB⟩:=relabel_sorted_rows s g p hp
  let Ah:=rowMasksFromGraph s h 0 2
  let Bh:=rowMasksFromGraph s h 1 2
  have hAc:Ah∈canonHitRows s.a s.c:=by
    rw [show Ah=permRows p A from hA,←permRows_perm_invariant p (List.mergeSort_perm A _)]
    exact hpc
  obtain ⟨hBhits,hBrows,_,_,_⟩:=hh.orbit_rows h ho
  have hBsorted:Bh.Pairwise (·≤·):=by
    rw [show Bh=permRows p (rowMasksFromGraph s g 1 2) from hB]
    exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  have hbL:Bh.length=s.b:=by simp [Bh,rowMasks_length,Counts.size]
  exact ⟨h,ho,hAc,hitRows_complete _ _ _ hbL hBhits hBsorted hBrows⟩

/-- Second normalization by an A-row stabilizer. The supplied finite check
covers every possible B row list, and no graph exclusion is assumed. -/
theorem high_graph_stab_block (s:Counts) (g:Graph) (hh:HighRowReady s g)
    (A B:List Nat) (hA:rowMasksFromGraph s g 0 2=A) (hB:rowMasksFromGraph s g 1 2=B)
    (BList reps stab:List (List Nat)) (hc:stabCheck s.c A BList reps stab=true) (hBm:B∈BList):
    ∃h∈g.orbit s,h∈highWeakBlock s A reps:=by
  obtain ⟨p,hp,hAp,hBp⟩:=stabChoice s.c A BList reps stab hc B hBm
  obtain ⟨h,ho,hA',hB'⟩:=relabel_sorted_rows s g p hp
  let Ah:=rowMasksFromGraph s h 0 2
  let Bh:=rowMasksFromGraph s h 1 2
  let Mh:=rowMasksFromGraph s h 0 1
  have hAe:Ah=A:=by rw [show Ah=permRows p (rowMasksFromGraph s g 0 2) from hA',hA,hAp]
  have hBm':Bh∈reps:=by rw [show Bh=permRows p (rowMasksFromGraph s g 1 2) from hB',hB];exact hBp
  obtain ⟨_,_,hdegree,_,hrow⟩:=hh.orbit_rows h ho
  have hbL:Bh.length=s.b:=by simp [Bh,rowMasks_length,Counts.size]
  have haL:Ah.length=s.a:=by simp [Ah,rowMasks_length,Counts.size]
  have hmL:Mh.length=s.a:=by simp [Mh,rowMasks_length,Counts.size]
  have hMc:Mh∈rowMaskLists s.c Ah Bh:=by
    apply rowMaskLists_complete _ _ _ _ (hmL.trans haL.symm)
    intro i hi
    have hi':i<s.a:=by simpa [haL] using hi
    have him:i<Mh.length:=by omega
    rw [←rowAt_eq_getElem Ah i hi,←rowAt_eq_getElem Mh i him]
    refine ⟨?_,hrow i hi'⟩
    rw [hbL]
    exact rowMasks_bound s h 0 1 i (by simpa [Counts.size] using hi')
  have hrec:highGraph Ah Bh s.c (rowEdgeMask Mh Bh.length)=h:=by
    rw [hbL]
    exact reconstruct_from_rowMasks s h (Graph.orbit_bounded s g h ho)
  refine ⟨h,ho,List.mem_flatMap.mpr ⟨Bh,hBm',?_⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨Mh,?_,?_⟩,hdegree⟩
  · rwa [←hAe]
  · rwa [←hAe]
theorem highForced_mem_blocks (s:Counts) (A:List Nat) (reps:List (List Nat))
    (blocks:List (List (List Nat))) (he:reps=blocks.flatten) (g:Graph)
    (hg:g∈highForcedWeakBlock s A reps):∃Bs∈blocks,g∈highForcedWeakBlock s A Bs:=by
  obtain ⟨hm,hf⟩:=List.mem_filter.mp hg
  obtain ⟨B,hB,hM⟩:=List.mem_flatMap.mp hm
  rw [he] at hB
  obtain ⟨Bs,hBs,hBB⟩:=List.mem_flatten.mp hB
  exact ⟨Bs,hBs,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨B,hBB,hM⟩,hf⟩⟩

end M3Graph
#print axioms M3Graph.stabChoice
#print axioms M3Graph.high_graph_rows_normalized
#print axioms M3Graph.high_graph_stab_block
