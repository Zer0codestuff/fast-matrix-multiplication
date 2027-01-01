import CandidateMemo
import CubicWeakPruned
namespace M3Graph

def cubicWeakAtAB (A B:List Nat) : List Graph :=
  ((rowMaskLists 3 A B).map fun M=>highGraph A B 3 (rowEdgeMask M B.length)).filter (degreesOK ns333)
def cubicWeakBlock (A:List Nat) (Bs:List (List Nat)) : List Graph :=
  Bs.flatMap (cubicWeakAtAB A)

def cubeBBlocks : List (List (List Nat)) := [[[1,1,6],[1,1,7],[1,2,4],[1,2,5],[1,2,6],[1,2,7]],[[1,3,4],[1,3,5],[1,3,6],[1,3,7],[1,4,6],[1,4,7]],[[1,5,6],[1,5,7],[1,6,6],[1,6,7],[1,7,7],[2,2,5]],[[2,2,7],[2,3,4],[2,3,5],[2,3,6],[2,3,7],[2,4,5]],[[2,4,7],[2,5,5],[2,5,6],[2,5,7],[2,6,7],[2,7,7]],[[3,3,4],[3,3,5],[3,3,6],[3,3,7],[3,4,4],[3,4,5]],[[3,4,6],[3,4,7],[3,5,5],[3,5,6],[3,5,7],[3,6,6]],[[3,6,7],[3,7,7],[4,4,7],[4,5,6],[4,5,7],[4,6,7]],[[4,7,7],[5,5,6],[5,5,7],[5,6,6],[5,6,7],[5,7,7]],[[6,6,7],[6,7,7],[7,7,7]]]
theorem cubeBBlocks_exact : hitRows3=cubeBBlocks.flatten := by decide

theorem cubicWeak_mem_block (A:List Nat) (g:Graph) (hg:g∈cubicAtA A) :
    ∃ Bs∈cubeBBlocks, g∈cubicWeakBlock A Bs := by
  have hw:=cubicAtA_subset_weak A g hg
  rcases List.mem_filter.mp hw with ⟨hm,hd⟩
  rcases List.mem_flatMap.mp hm with ⟨B,hB,hM⟩
  rw [cubeBBlocks_exact] at hB
  rcases List.mem_flatten.mp hB with ⟨Bs,hBs,hB⟩
  exact ⟨Bs,hBs,List.mem_flatMap.mpr ⟨B,hB,List.mem_filter.mpr ⟨hM,hd⟩⟩⟩

theorem cubic_block_candidate_cover (A:List Nat) (Bs:List (List Nat)) (ks R:List Nat)
    (he:(cubicWeakBlock A Bs).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks .cubic))
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&&
      keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicWeakBlock A Bs) (ha:key333 ns333 (g.key ns333)=true) :
    g.key ns333∈R := by
  have hk:g.key ns333∈ks := by rw [←he]; exact List.mem_map.mpr ⟨g,hg,rfl⟩
  exact candidate_atoms_cover_kept ns333 ks R .cubic W hc _ hk (Atom.Holds.cubic ns333 _ ha)

end M3Graph
