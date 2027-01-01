import BFastGraphEngine
import HighActiveRows
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveFastListHigh444_6_b0_W:List FastAtomEntry := [⟨⟨37830,43365,51831⟩,[(0, 1, 1), (0, 2, 0), (1, 2, 0), (1, 3, 1), (2, 0, 0), (2, 1, 1), (3, 0, 2), (3, 3, 3), (5, 1, 2), (5, 2, 3), (1, 5, 2), (2, 5, 3), (0, 5, 5), (3, 5, 5), (5, 0, 5), (5, 3, 5)],Atom.shape⟩,⟨⟨25545,43365,51831⟩,[(0, 0, 0), (0, 3, 1), (1, 2, 0), (1, 3, 1), (2, 0, 0), (2, 1, 1), (3, 1, 2), (3, 2, 3), (5, 0, 2), (5, 3, 3), (1, 5, 2), (2, 5, 3), (0, 5, 5), (3, 5, 5), (5, 1, 5), (5, 2, 5)],Atom.shape⟩]
theorem ActiveFastListHigh444_6_b0_cover : ∀g∈highWeakBlock (Counts.mk 4 4 4) [3, 7, 11, 12] [[3, 5, 10, 12], [3, 6, 9, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12], [6, 7, 9, 12], [6, 9, 11, 12]],acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  apply fast_block_cover (Counts.mk 4 4 4) [3, 7, 11, 12] [[3, 5, 10, 12], [3, 6, 9, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12], [6, 7, 9, 12], [6, 9, 11, 12]] ActiveFastListHigh444_6_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveFastListHigh444_6_blocks:List (List (List Nat)):=[[[3, 5, 10, 12], [3, 6, 9, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12], [6, 7, 9, 12], [6, 9, 11, 12]]]
theorem ActiveFastListHigh444_6_blocks_eq : highMemoActiveRows [3, 7, 11, 12] hitRows44Data rowMemo44=ActiveFastListHigh444_6_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
theorem HighWeak444_6_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 4) [3, 7, 11, 12]) : acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_weak_mem_active_block (Counts.mk 4 4 4) [3, 7, 11, 12] hitRows44Data rowMemo44 hitRows44_exact
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 7, 11, 12]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveFastListHigh444_6_blocks ActiveFastListHigh444_6_blocks_eq g hg
  simp [ActiveFastListHigh444_6_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveFastListHigh444_6_b0_cover g hg
#print axioms HighWeak444_6_cover
end M3Graph
