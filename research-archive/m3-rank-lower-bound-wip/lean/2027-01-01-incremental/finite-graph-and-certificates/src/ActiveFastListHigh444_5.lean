import BFastGraphEngine
import HighActiveRows
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveFastListHigh444_5_b0_W:List FastAtomEntry := [⟨⟨30618,59731,52947⟩,[(0, 1, 0), (0, 3, 1), (1, 0, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (2, 2, 3), (3, 0, 1), (3, 1, 2), (3, 2, 3), (5, 2, 0), (5, 3, 3), (0, 5, 5), (1, 5, 5)],Atom.shape⟩,⟨⟨30666,59731,52947⟩,[(0, 1, 0), (0, 3, 1), (1, 2, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (2, 2, 3), (3, 0, 1), (3, 1, 2), (3, 2, 3), (5, 0, 0), (5, 3, 3), (0, 5, 5), (1, 5, 5)],Atom.shape⟩,⟨⟨30620,59731,52947⟩,[(0, 2, 0), (0, 3, 1), (1, 0, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (2, 2, 3), (3, 0, 1), (3, 1, 2), (3, 2, 3), (5, 1, 0), (5, 3, 3), (0, 5, 5), (1, 5, 5)],Atom.shape⟩,⟨⟨30668,59731,52947⟩,[(0, 2, 0), (0, 3, 1), (1, 2, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (2, 2, 3), (3, 0, 1), (3, 1, 2), (3, 2, 3), (5, 0, 0), (5, 1, 0), (5, 3, 3), (0, 5, 5), (1, 5, 5)],Atom.shape⟩,⟨⟨13260,51795,52947⟩,[(0, 2, 1), (1, 3, 2), (2, 0, 1), (2, 1, 2), (3, 0, 1), (3, 1, 2), (0, 3, 5), (1, 2, 5), (5, 0, 0), (5, 1, 0), (5, 2, 3), (5, 3, 3), (0, 5, 0), (1, 5, 0), (2, 5, 3), (3, 5, 3)],Atom.shape⟩,⟨⟨13276,51795,52947⟩,[(0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (3, 0, 1), (3, 1, 2), (0, 3, 5), (1, 2, 5), (5, 1, 0), (5, 2, 3), (5, 3, 3), (0, 5, 0), (2, 5, 3), (3, 5, 3)],Atom.shape⟩,⟨⟨13262,51795,52947⟩,[(0, 1, 0), (0, 2, 1), (1, 3, 2), (2, 0, 1), (2, 1, 2), (3, 0, 1), (3, 1, 2), (0, 3, 5), (1, 2, 5), (5, 0, 0), (5, 2, 3), (5, 3, 3), (1, 5, 0), (2, 5, 3), (3, 5, 3)],Atom.shape⟩,⟨⟨13278,51795,52947⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 0, 1), (2, 1, 2), (3, 0, 1), (3, 1, 2), (0, 3, 5), (1, 2, 5), (5, 2, 3), (5, 3, 3), (2, 5, 3), (3, 5, 3), (5, 5, 0)],Atom.shape⟩]
theorem ActiveFastListHigh444_5_b0_cover : ∀g∈highWeakBlock (Counts.mk 4 4 4) [3, 5, 14, 14] [[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 12], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [3, 7, 9, 12], [3, 7, 9, 14], [3, 9, 12, 14], [3, 9, 13, 14], [5, 6, 9, 10]],acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  apply fast_block_cover (Counts.mk 4 4 4) [3, 5, 14, 14] [[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 12], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [3, 7, 9, 12], [3, 7, 9, 14], [3, 9, 12, 14], [3, 9, 13, 14], [5, 6, 9, 10]] ActiveFastListHigh444_5_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveFastListHigh444_5_b1_W:List FastAtomEntry := []
theorem ActiveFastListHigh444_5_b1_cover : ∀g∈highWeakBlock (Counts.mk 4 4 4) [3, 5, 14, 14] [[5, 6, 9, 11], [5, 6, 9, 14], [5, 7, 9, 10], [5, 7, 9, 14], [5, 9, 10, 14], [5, 9, 11, 14]],acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  apply fast_block_cover (Counts.mk 4 4 4) [3, 5, 14, 14] [[5, 6, 9, 11], [5, 6, 9, 14], [5, 7, 9, 10], [5, 7, 9, 14], [5, 9, 10, 14], [5, 9, 11, 14]] ActiveFastListHigh444_5_b1_W
  · apply graphListEq_sound;decide
  · decide
def ActiveFastListHigh444_5_blocks:List (List (List Nat)):=[[[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 12], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [3, 7, 9, 12], [3, 7, 9, 14], [3, 9, 12, 14], [3, 9, 13, 14], [5, 6, 9, 10]], [[5, 6, 9, 11], [5, 6, 9, 14], [5, 7, 9, 10], [5, 7, 9, 14], [5, 9, 10, 14], [5, 9, 11, 14]]]
theorem ActiveFastListHigh444_5_blocks_eq : highMemoActiveRows [3, 5, 14, 14] hitRows44Data rowMemo44=ActiveFastListHigh444_5_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
theorem HighWeak444_5_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 4) [3, 5, 14, 14]) : acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_weak_mem_active_block (Counts.mk 4 4 4) [3, 5, 14, 14] hitRows44Data rowMemo44 hitRows44_exact
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 5, 14, 14]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveFastListHigh444_5_blocks ActiveFastListHigh444_5_blocks_eq g hg
  simp [ActiveFastListHigh444_5_blocks] at hBs
  rcases hBs with h0|h1
  · subst Bs;exact ActiveFastListHigh444_5_b0_cover g hg
  · subst Bs;exact ActiveFastListHigh444_5_b1_cover g hg
#print axioms HighWeak444_5_cover
end M3Graph
