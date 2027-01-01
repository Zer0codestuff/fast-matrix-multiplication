import BFastGraphEngine
import HighActiveRows
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveFastListHigh444_11_b0_W:List FastAtomEntry := []
theorem ActiveFastListHigh444_11_b0_cover : ∀g∈highWeakBlock (Counts.mk 4 4 4) [3, 13, 13, 14] [[3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [5, 6, 9, 10]],acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  apply fast_block_cover (Counts.mk 4 4 4) [3, 13, 13, 14] [[3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [5, 6, 9, 10]] ActiveFastListHigh444_11_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveFastListHigh444_11_blocks:List (List (List Nat)):=[[[3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 6, 9, 12], [3, 6, 9, 13], [3, 6, 9, 14], [5, 6, 9, 10]]]
theorem ActiveFastListHigh444_11_blocks_eq : highMemoActiveRows [3, 13, 13, 14] hitRows44Data rowMemo44=ActiveFastListHigh444_11_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
theorem HighWeak444_11_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 4) [3, 13, 13, 14]) : acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_weak_mem_active_block (Counts.mk 4 4 4) [3, 13, 13, 14] hitRows44Data rowMemo44 hitRows44_exact
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 13, 13, 14]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveFastListHigh444_11_blocks ActiveFastListHigh444_11_blocks_eq g hg
  simp [ActiveFastListHigh444_11_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveFastListHigh444_11_b0_cover g hg
#print axioms HighWeak444_11_cover
end M3Graph
