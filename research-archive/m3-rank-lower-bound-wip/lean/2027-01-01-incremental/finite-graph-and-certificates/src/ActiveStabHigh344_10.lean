import HighActiveRep
import HighMemo44
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh344_10_b0_W:List FastAtomEntry := [⟨⟨1452,51795,3423⟩,[(0, 2, 1), (0, 3, 2), (1, 1, 0), (1, 3, 3), (2, 0, 0), (2, 2, 3), (5, 0, 1), (5, 1, 2), (0, 5, 0), (1, 5, 1), (2, 5, 2), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 3, 5), (5, 5, 3)],Atom.plane 0 1 0⟩]
theorem ActiveStabHigh344_10_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 4 4) [7, 11, 13] [[3, 5, 10, 12]],acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 4 4) [7, 11, 13] [[3, 5, 10, 12]] ActiveStabHigh344_10_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh344_10_blocks:List (List (List Nat)):=[[[3, 5, 10, 12]]]
def ActiveStabHigh344_10_reps:List (List Nat):=[[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 13], [3, 5, 11, 14], [3, 5, 14, 14], [3, 6, 10, 13], [3, 6, 11, 12], [3, 6, 11, 13], [3, 6, 11, 14], [3, 6, 12, 13], [3, 6, 13, 13], [3, 6, 13, 14], [3, 7, 11, 12], [3, 7, 11, 13], [3, 7, 11, 14], [3, 7, 12, 13], [3, 7, 12, 14], [3, 7, 13, 13], [3, 7, 13, 14], [3, 7, 14, 14], [3, 12, 13, 14], [3, 13, 13, 14], [3, 13, 14, 14], [6, 7, 10, 11], [6, 7, 10, 13], [6, 7, 11, 11], [6, 7, 11, 13], [6, 7, 11, 14], [6, 10, 13, 13], [6, 11, 11, 13], [6, 11, 11, 14], [6, 11, 13, 14], [7, 7, 11, 11], [7, 7, 11, 13], [7, 7, 11, 14], [7, 7, 14, 14], [7, 11, 13, 14], [7, 11, 14, 14]]
theorem ActiveStabHigh344_10_blocks_eq : highMemoActiveRepRows [7, 11, 13] hitRows44Data ActiveStabHigh344_10_reps rowMemo44=ActiveStabHigh344_10_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh344_10_stab:List (List Nat):=[[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]
theorem ActiveStabHigh344_10_norm : stabCheck 4 [7, 11, 13] (hitRows 4 4) ActiveStabHigh344_10_reps ActiveStabHigh344_10_stab=true:=by
  rw [hitRows44_exact];decide
theorem ActiveStabHigh344_10_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 4 4) [7, 11, 13] ActiveStabHigh344_10_reps):acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 4 4) [7, 11, 13] hitRows44Data ActiveStabHigh344_10_reps rowMemo44
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh344_10_reps.all (fun B=>hitRows44Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([7, 11, 13]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh344_10_blocks ActiveStabHigh344_10_blocks_eq g hg
  simp [ActiveStabHigh344_10_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveStabHigh344_10_b0_cover g hg
#print axioms ActiveStabHigh344_10_norm
#print axioms ActiveStabHigh344_10_cover
end M3Graph
