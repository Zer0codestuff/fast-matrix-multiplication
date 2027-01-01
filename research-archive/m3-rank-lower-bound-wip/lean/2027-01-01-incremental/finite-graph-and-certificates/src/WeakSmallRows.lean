import FamilyOrbit
import CubeBroad
namespace M3Graph

/-- Weak normalized rows retain all column-degree constraints, without any
repeated-row restriction. This applies to every low count, including 333. -/
def weakRowsOK (c:Nat) (L:List Nat):Bool :=
  (List.range c).all fun j=>decide ((L.filter (fun m=>!(m.testBit j))).length≤2)
def weakHitRows (n c:Nat):List (List Nat):=(sortedRows (hitMasks c) n 0).filter (weakRowsOK c)
def weakCanonRows (n c:Nat):List (List Nat):=(weakHitRows n c).filter fun A=>
  (perms c).all fun p=>decide (rowsKey c A≤rowsKey c (permRows p A))
def weakSmallAtA (s:Counts) (A:List Nat):List Graph:=
  ((weakHitRows s.b s.c).flatMap fun B=>(rowMaskLists s.c A B).map (fun M=>highGraph A B s.c (rowEdgeMask M B.length))).filter (degreesOK s)
def weakSmallCanonical (s:Counts):List Graph:=(weakCanonRows s.a s.c).flatMap (weakSmallAtA s)
def weakCanonCheck (n c:Nat):Bool := (weakHitRows n c).all fun A=>
  (perms c).any fun p=>(weakCanonRows n c).contains (permRows p A)

theorem weakHitRows_complete (n c:Nat) (L:List Nat) (hl:L.length=n)
    (hm:∀x∈L,x∈hitMasks c) (hs:L.Pairwise (·≤·)) (hc:weakRowsOK c L=true):L∈weakHitRows n c:=
  List.mem_filter.mpr ⟨mem_sortedRows _ _ _ _ hl hm hs (fun x _=>Nat.zero_le x),hc⟩

theorem weakRowsOK_perm (c:Nat) {L L':List Nat} (hp:L.Perm L'):weakRowsOK c L=weakRowsOK c L':=by
  unfold weakRowsOK
  congr 1
  funext j
  rw [(hp.filter (fun m=>!(m.testBit j))).length_eq]

theorem weakSort_hits (n c:Nat) (L:List Nat) (hl:L.length=n) (hm:∀x∈L,x∈hitMasks c) (hc:weakRowsOK c L=true):
    L.mergeSort (·≤·)∈weakHitRows n c:=by
  have hp:=List.mergeSort_perm L (fun a b:Nat=>decide (a≤b))
  apply weakHitRows_complete n c
  · exact hp.length_eq.trans hl
  · intro x hx
    exact hm x (hp.mem_iff.mp hx)
  · exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  · exact (weakRowsOK_perm c hp).trans hc

theorem weakCanon_normalize (n c:Nat) (A:List Nat) (hA:A∈weakHitRows n c) (hc:weakCanonCheck n c=true):
    ∃p,p.Perm (List.range c)∧permRows p A∈weakCanonRows n c:=by
  rcases List.any_eq_true.mp (List.all_eq_true.mp hc A hA) with ⟨p,hp,hh⟩
  exact ⟨p,perms_sound c hp,List.contains_iff_mem.mp hh⟩

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}

theorem weakRowsOK_of_family (F:StationFamilies I s) (a:Nat) (ha:a<3) (ha':a≠2) (hs:∀a<3,s.size a≤5):
    weakRowsOK s.c (rowMasksFromGraph s F.graph a 2)=true:=by
  unfold weakRowsOK
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  rw [colMiss_rowMasks s F.graph a 2 j (List.mem_range.mp hj)]
  exact (F.literal hs).miss (2,a) ((mem_orient_iff 2 a).mpr ⟨by decide,ha,ha'.symm⟩) j (List.mem_range.mp hj)

theorem weakHits_of_family (F:StationFamilies I s) (a:Nat) (ha:a<3) (ha':a≠2) (hs:∀a<3,s.size a≤5):
    ∀m∈rowMasksFromGraph s F.graph a 2,m∈hitMasks s.c:=by
  apply rowMask_hit_mem s F.graph a 2
  · exact fun i hi=>(F.literal hs).hit_le_three a 2 i ha (by decide) ha' hi
  · exact (F.literal hs).miss (a,2) ((mem_orient_iff a 2).mpr ⟨ha,by decide,ha'⟩)

theorem weak_graph_normalized (F:StationFamilies I s) (hs:∀a<3,s.size a≤5) (hc:weakCanonCheck s.a s.c=true)
    (hcard:Fintype.card I≤21):∃h∈F.graph.orbit s,h∈weakSmallCanonical s:=by
  let A:=rowMasksFromGraph s F.graph 0 2
  have hAs:A.mergeSort (·≤·)∈weakHitRows s.a s.c:=
    weakSort_hits _ _ A (by simp [A,rowMasks_length,Counts.size]) (F.weakHits_of_family 0 (by decide) (by decide) hs) (F.weakRowsOK_of_family 0 (by decide) (by decide) hs)
  obtain ⟨p,hp,hpc⟩:=weakCanon_normalize _ _ _ hAs hc
  obtain ⟨h,ho,hA,hB⟩:=relabel_sorted_rows s F.graph p hp
  obtain ⟨G,hG⟩:=F.orbit_has_family h ho
  let Ah:=rowMasksFromGraph s h 0 2
  let Bh:=rowMasksFromGraph s h 1 2
  let Mh:=rowMasksFromGraph s h 0 1
  have hAc:Ah∈weakCanonRows s.a s.c:=by
    rw [show Ah=permRows p A from hA,←permRows_perm_invariant p (List.mergeSort_perm A _)]
    exact hpc
  have hBhits:∀m∈Bh,m∈hitMasks s.c:=by rw [show Bh=rowMasksFromGraph s G.graph 1 2 by simp [Bh,hG]];exact G.weakHits_of_family 1 (by decide) (by decide) hs
  have hBrows:weakRowsOK s.c Bh=true:=by rw [show Bh=rowMasksFromGraph s G.graph 1 2 by simp [Bh,hG]];exact G.weakRowsOK_of_family 1 (by decide) (by decide) hs
  have hBsorted:Bh.Pairwise (·≤·):=by
    rw [show Bh=permRows p (rowMasksFromGraph s F.graph 1 2) from hB]
    exact List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _
  have hbL:Bh.length=s.b:=by simp [Bh,rowMasks_length,Counts.size]
  have haL:Ah.length=s.a:=by simp [Ah,rowMasks_length,Counts.size]
  have hmL:Mh.length=s.a:=by simp [Mh,rowMasks_length,Counts.size]
  have hBc:Bh∈weakHitRows s.b s.c:=weakHitRows_complete _ _ _ hbL hBhits hBsorted hBrows
  have hrow:∀i<s.a,rowChoiceOK s.c (rowAt Ah i) Bh (rowAt Mh i)=true:=by
    intro i hi
    rw [show Ah=rowMasksFromGraph s G.graph 0 2 by simp [Ah,hG],show Bh=rowMasksFromGraph s G.graph 1 2 by simp [Bh,hG],show Mh=rowMasksFromGraph s G.graph 0 1 by simp [Mh,hG]]
    exact (G.literal hs).rowChoiceOK i hi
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
    exact reconstruct_from_rowMasks s h (Graph.orbit_bounded s F.graph h ho)
  refine ⟨h,ho,List.mem_flatMap.mpr ⟨Ah,hAc,List.mem_filter.mpr ⟨?_,?_⟩⟩⟩
  · rw [←hrec]
    exact List.mem_flatMap.mpr ⟨Bh,hBc,List.mem_map.mpr ⟨Mh,hMc,rfl⟩⟩
  · rw [←hG]
    exact degreesOK_of_miss s G.graph (G.literal hs).miss

end StationFamilies

theorem small_broad_cover (s:Counts) (A ks R:List Nat) (he:(weakSmallAtA s A).map (Graph.key s)=ks)
    (W:List (CandidateAtomWitness s ks .high)) (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈weakSmallAtA s A) (ha:acceptKey s (g.key s)=true):g.key s∈R:=by
  apply candidate_atoms_cover_kept_broad s ks R .high W (fun w hw=>w.valid) hc _ _ ha
  rw [←he]
  exact List.mem_map.mpr ⟨g,hg,rfl⟩
end M3Graph
