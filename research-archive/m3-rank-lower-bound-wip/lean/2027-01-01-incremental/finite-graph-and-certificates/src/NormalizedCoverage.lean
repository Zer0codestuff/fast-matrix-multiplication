import NormalizeRows
import CubicCanonList
namespace M3Graph

theorem permRows_perm_invariant (p : List Nat) {A B : List Nat}
    (h : A.Perm B) : permRows p A=permRows p B := by
  unfold permRows
  let f:=fun m=>permMask m p
  exact List.Perm.eq_of_pairwise'
    (List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _)
    (List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _)
    (((List.mergeSort_perm _ _).trans (h.map f)).trans (List.mergeSort_perm _ _).symm)

/-- Incidence row premises here are exactly the local witness/axis bounds:
no graph enumeration or geometric exclusion is assumed. -/
structure HighRowReady (s : Counts) (g : Graph) : Prop where
  A_hits : ∀ x∈rowMasksFromGraph s g 0 2,x∈hitMasks s.c
  A_rows : rowsOK s.c (rowMasksFromGraph s g 0 2)=true
  orbit_rows : ∀ h∈g.orbit s,
    (∀ x∈rowMasksFromGraph s h 1 2,x∈hitMasks s.c) ∧
    rowsOK s.c (rowMasksFromGraph s h 1 2)=true ∧
    degreesOK s h=true ∧ (h.labels s).isSome=true ∧
    ∀ i<s.a, rowChoiceOK s.c (rowAt (rowMasksFromGraph s h 0 2) i)
      (rowMasksFromGraph s h 1 2) (rowAt (rowMasksFromGraph s h 0 1) i)=true

theorem high_graph_normalized (s : Counts) (g : Graph)
    (hh : HighRowReady s g) (hc : hitCanonCheck s.a s.c=true) :
    ∃ h∈g.orbit s,h∈highCanonicalPruned s := by
  let A:=rowMasksFromGraph s g 0 2
  have hAs : A.mergeSort (·≤·)∈hitRows s.a s.c :=
    sort_hits _ _ A (by simp [A,rowMasks_length,Counts.size]) hh.A_hits hh.A_rows
  obtain ⟨p,hp,hpc⟩ := hitCanon_normalize s.a s.c _ hAs hc
  obtain ⟨h,ho,hA,hB⟩:=relabel_sorted_rows s g p hp
  refine ⟨h,ho,?_⟩
  let Ah:=rowMasksFromGraph s h 0 2
  let Bh:=rowMasksFromGraph s h 1 2
  let Mh:=rowMasksFromGraph s h 0 1
  have hAc : Ah∈canonHitRows s.a s.c := by
    rw [show Ah=permRows p A from hA,←permRows_perm_invariant p (List.mergeSort_perm A _)]
    exact hpc
  obtain ⟨hBhits,hBrows,hdegree,hshape,hrow⟩:=hh.orbit_rows h ho
  have hBsorted:Bh.Pairwise (·≤·) := by
    rw [show Bh=permRows p (rowMasksFromGraph s g 1 2) from hB]
    exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  have hbL:Bh.length=s.b := by simp [Bh,rowMasks_length,Counts.size]
  have haL:Ah.length=s.a := by simp [Ah,rowMasks_length,Counts.size]
  have hmL:Mh.length=s.a := by simp [Mh,rowMasks_length,Counts.size]
  have hBc : Bh∈hitRows s.b s.c := hitRows_complete _ _ _ hbL hBhits hBsorted hBrows
  have hMc : Mh∈rowMaskLists s.c Ah Bh := by
    apply rowMaskLists_complete _ _ _ _ (hmL.trans haL.symm)
    intro i hi
    have hi':i<s.a := by simpa [haL] using hi
    have him:i<Mh.length := by omega
    rw [←rowAt_eq_getElem Ah i hi,←rowAt_eq_getElem Mh i him]
    refine ⟨?_,hrow i hi'⟩
    rw [hbL]
    exact rowMasks_bound s h 0 1 i (by simpa [Counts.size] using hi')
  have hrec:highGraph Ah Bh s.c (rowEdgeMask Mh Bh.length)=h := by
    rw [hbL]
    exact reconstruct_from_rowMasks s h (Graph.orbit_bounded s g h ho)
  rw [←hrec]
  apply highPruned_complete _ _ _ _ hAc hBc hMc
  · rw [hrec]
    exact hdegree
  · rw [hrec]
    exact hshape

theorem rows3OK_perm {L L':List Nat} (hp:L.Perm L') :
    rows3OK L=rows3OK L' := by
  unfold rows3OK
  congr 1
  funext j
  rw [(hp.filter (fun m=>!(m.testBit j))).length_eq]

theorem sort_hits3 (L : List Nat) (hl:L.length=3)
    (hm:∀ x∈L,x∈hitMasks 3) (hc:rows3OK L=true) :
    L.mergeSort (·≤·)∈hitRows3 := by
  have hp:=List.mergeSort_perm L (fun a b:Nat=>decide (a≤b))
  apply hitRows3_complete
  · exact hp.length_eq.trans hl
  · intro x hx
    exact hm x (hp.mem_iff.mp hx)
  · exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  · exact (rows3OK_perm hp).trans hc

structure CubeRowReady (g : Graph) : Prop where
  A_hits : ∀ x∈rowMasksFromGraph ns333 g 0 2,x∈hitMasks 3
  A_rows : rows3OK (rowMasksFromGraph ns333 g 0 2)=true
  orbit_rows : ∀ h∈g.orbit ns333,
    (∀ x∈rowMasksFromGraph ns333 h 1 2,x∈hitMasks 3) ∧
    rows3OK (rowMasksFromGraph ns333 h 1 2)=true ∧
    degreesOK ns333 h=true ∧ (h.labels ns333).isSome=true ∧
    ∀ i<3, rowChoiceOK 3 (rowAt (rowMasksFromGraph ns333 h 0 2) i)
      (rowMasksFromGraph ns333 h 1 2) (rowAt (rowMasksFromGraph ns333 h 0 1) i)=true

theorem cube_graph_normalized (g : Graph) (hh:CubeRowReady g) :
    ∃ h∈g.orbit ns333,h∈cubicCanonical := by
  let A:=rowMasksFromGraph ns333 g 0 2
  have hAs : A.mergeSort (·≤·)∈hitRows3 :=
    sort_hits3 A (by simp [A,rowMasks_length,Counts.size,ns333]) hh.A_hits hh.A_rows
  obtain ⟨p,hp,hpc⟩:=cubeCanon_normalize _ hAs
  obtain ⟨h,ho,hA,hB⟩:=relabel_sorted_rows ns333 g p hp
  refine ⟨h,ho,?_⟩
  let Ah:=rowMasksFromGraph ns333 h 0 2
  let Bh:=rowMasksFromGraph ns333 h 1 2
  let Mh:=rowMasksFromGraph ns333 h 0 1
  have hAc:Ah∈canonRows3 := by
    rw [show Ah=permRows p A from hA,←permRows_perm_invariant p (List.mergeSort_perm A _)]
    exact hpc
  obtain ⟨hBhits,hBrows,hdegree,hshape,hrow⟩:=hh.orbit_rows h ho
  have hBsorted:Bh.Pairwise (·≤·) := by
    rw [show Bh=permRows p (rowMasksFromGraph ns333 g 1 2) from hB]
    exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  have hbL:Bh.length=3 := by simp [Bh,rowMasks_length,Counts.size,ns333]
  have haL:Ah.length=3 := by simp [Ah,rowMasks_length,Counts.size,ns333]
  have hmL:Mh.length=3 := by simp [Mh,rowMasks_length,Counts.size,ns333]
  have hBc:Bh∈hitRows3 := hitRows3_complete _ hbL hBhits hBsorted hBrows
  have hMc:Mh∈rowMaskLists 3 Ah Bh := by
    apply rowMaskLists_complete _ _ _ _ (hmL.trans haL.symm)
    intro i hi
    have hi':i<3 := by simpa [haL] using hi
    have him:i<Mh.length := by omega
    rw [←rowAt_eq_getElem Ah i hi,←rowAt_eq_getElem Mh i him]
    refine ⟨?_,hrow i hi'⟩
    rw [hbL]
    exact rowMasks_bound ns333 h 0 1 i (by simpa [Counts.size,ns333] using hi')
  have hrec:highGraph Ah Bh 3 (rowEdgeMask Mh Bh.length)=h := by
    rw [hbL]
    exact reconstruct_from_rowMasks ns333 h (Graph.orbit_bounded ns333 g h ho)
  rw [←hrec]
  apply cubicPruned_complete Ah Bh Mh hAc hBc hMc
  · rw [hrec]
    exact hdegree
  · rw [hrec]
    exact hshape

end M3Graph
