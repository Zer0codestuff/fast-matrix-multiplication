import BFastGraphEngine
import HighActiveRows
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveFastListHigh444_3_b0_W:List FastAtomEntry := [⟨⟨23190,51795,51807⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (5, 0, 1), (5, 1, 2), (2, 5, 1), (3, 5, 2), (0, 5, 5), (1, 5, 5), (5, 2, 5), (5, 3, 5), (5, 5, 3)],Atom.shape⟩,⟨⟨23254,51795,51807⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (1, 2, 5), (5, 0, 1), (5, 1, 2), (2, 5, 1), (3, 5, 2), (0, 5, 5), (5, 3, 5), (5, 5, 3)],Atom.shape⟩,⟨⟨23130,51795,51807⟩,[(0, 1, 0), (1, 0, 0), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (0, 3, 5), (1, 2, 5), (5, 0, 1), (5, 1, 2), (5, 2, 1), (5, 3, 2), (0, 5, 1), (2, 5, 1), (1, 5, 2), (3, 5, 2), (5, 5, 3)],Atom.shape⟩,⟨⟨23258,51795,51807⟩,[(0, 1, 0), (1, 0, 0), (1, 3, 2), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (0, 3, 5), (1, 2, 5), (5, 0, 1), (5, 1, 2), (5, 2, 1), (0, 5, 1), (2, 5, 1), (3, 5, 2), (5, 5, 3)],Atom.shape⟩,⟨⟨23134,51795,51807⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (0, 3, 5), (1, 2, 5), (5, 0, 1), (5, 1, 2), (5, 3, 2), (2, 5, 1), (1, 5, 2), (3, 5, 2), (5, 5, 3)],Atom.shape⟩,⟨⟨23198,51795,51807⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (0, 3, 5), (5, 0, 1), (5, 1, 2), (2, 5, 1), (3, 5, 2), (1, 5, 5), (5, 2, 5), (5, 5, 3)],Atom.shape⟩,⟨⟨23262,51795,51807⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 3, 2), (2, 1, 0), (2, 3, 3), (3, 0, 0), (3, 2, 3), (0, 3, 5), (1, 2, 5), (5, 0, 1), (5, 1, 2), (2, 5, 1), (3, 5, 2), (5, 5, 3)],Atom.shape⟩]
theorem ActiveFastListHigh444_3_b0_cover : ∀g∈highWeakBlock (Counts.mk 4 4 4) [3, 5, 11, 13] [[3, 5, 10, 12], [3, 6, 9, 12], [3, 6, 11, 12], [3, 6, 12, 13], [5, 6, 9, 10], [5, 6, 10, 11], [5, 6, 10, 13]],acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  apply fast_block_cover (Counts.mk 4 4 4) [3, 5, 11, 13] [[3, 5, 10, 12], [3, 6, 9, 12], [3, 6, 11, 12], [3, 6, 12, 13], [5, 6, 9, 10], [5, 6, 10, 11], [5, 6, 10, 13]] ActiveFastListHigh444_3_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveFastListHigh444_3_blocks:List (List (List Nat)):=[[[3, 5, 10, 12], [3, 6, 9, 12], [3, 6, 11, 12], [3, 6, 12, 13], [5, 6, 9, 10], [5, 6, 10, 11], [5, 6, 10, 13]]]
theorem ActiveFastListHigh444_3_blocks_eq : highMemoActiveRows [3, 5, 11, 13] hitRows44Data rowMemo44=ActiveFastListHigh444_3_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
theorem HighWeak444_3_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 4) [3, 5, 11, 13]) : acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_weak_mem_active_block (Counts.mk 4 4 4) [3, 5, 11, 13] hitRows44Data rowMemo44 hitRows44_exact
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 5, 11, 13]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveFastListHigh444_3_blocks ActiveFastListHigh444_3_blocks_eq g hg
  simp [ActiveFastListHigh444_3_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveFastListHigh444_3_b0_cover g hg
#print axioms HighWeak444_3_cover
end M3Graph
