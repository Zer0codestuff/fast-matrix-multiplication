import ActiveHigh4441Part0
import ActiveHigh4441Part1
import ActiveHigh4441Part2
import ActiveHigh4441Part3
import ActiveHigh4441Part4
import BFastGraphEngine
import HighActiveRows
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveFastListHigh444_1_blocks:List (List (List Nat)):=[[[3, 5, 9, 14]], [[3, 5, 10, 12]], [[3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 12], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14]], [[3, 6, 9, 12]], [[3, 6, 9, 13], [3, 6, 9, 14], [3, 6, 10, 13]], [[3, 6, 11, 12], [3, 6, 11, 13], [3, 6, 12, 13], [3, 6, 13, 14], [3, 7, 9, 12], [3, 7, 9, 14], [3, 7, 10, 12], [3, 7, 10, 13], [3, 7, 12, 13], [3, 7, 12, 14], [3, 7, 13, 14], [3, 9, 12, 14], [3, 9, 13, 14]], [[3, 10, 12, 13], [3, 10, 13, 14], [3, 11, 12, 13], [3, 11, 12, 14], [3, 11, 13, 14]], [[5, 6, 9, 10]], [[5, 6, 9, 11], [5, 6, 9, 14], [5, 6, 10, 11], [5, 6, 10, 13]], [[5, 6, 11, 12], [5, 6, 11, 13], [5, 6, 11, 14]], [[5, 7, 9, 10], [5, 7, 9, 14], [5, 7, 10, 11], [5, 7, 10, 12], [5, 7, 10, 14], [5, 7, 11, 12], [5, 7, 11, 14], [5, 9, 10, 14], [5, 9, 11, 14], [5, 10, 11, 12], [5, 10, 11, 13], [5, 10, 13, 14], [5, 11, 12, 14], [5, 11, 13, 14]], [[6, 7, 9, 10], [6, 7, 9, 11], [6, 7, 9, 12], [6, 7, 9, 13], [6, 7, 9, 14], [6, 7, 10, 13], [6, 7, 11, 12], [6, 7, 11, 13], [6, 9, 10, 13], [6, 9, 11, 12], [6, 9, 11, 13], [6, 9, 11, 14], [6, 9, 13, 14], [6, 10, 11, 13], [6, 11, 12, 13], [6, 11, 13, 14]], [[7, 9, 10, 12], [7, 9, 10, 13], [7, 9, 10, 14], [7, 9, 11, 12], [7, 9, 11, 14]], [[7, 9, 12, 14], [7, 9, 13, 14], [7, 10, 11, 12], [7, 10, 11, 13], [7, 10, 12, 13], [7, 10, 13, 14], [7, 11, 12, 13], [7, 11, 12, 14], [7, 11, 13, 14]]]
theorem ActiveFastListHigh444_1_blocks_eq : highMemoActiveRows [3, 5, 10, 12] hitRows44Data rowMemo44=ActiveFastListHigh444_1_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
theorem HighWeak444_1_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 4 4 4) [3, 5, 10, 12]) : acceptKey (Counts.mk 4 4 4) (g.key (Counts.mk 4 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_weak_mem_active_block (Counts.mk 4 4 4) [3, 5, 10, 12] hitRows44Data rowMemo44 hitRows44_exact
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 5, 10, 12]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveFastListHigh444_1_blocks ActiveFastListHigh444_1_blocks_eq g hg
  simp [ActiveFastListHigh444_1_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13
  · subst Bs;exact ActiveFastListHigh444_1_b0_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b1_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b2_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b3_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b4_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b5_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b6_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b7_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b8_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b9_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b10_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b11_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b12_cover g hg
  · subst Bs;exact ActiveFastListHigh444_1_b13_cover g hg
#print axioms HighWeak444_1_cover
end M3Graph
