import HighActiveRep
import HighMemo44
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh344_9_b0_W:List FastAtomEntry := []
theorem ActiveStabHigh344_9_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 4 4) [7, 7, 11] [[3, 5, 10, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12]],acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 4 4) [7, 7, 11] [[3, 5, 10, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12]] ActiveStabHigh344_9_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh344_9_blocks:List (List (List Nat)):=[[[3, 5, 10, 12], [5, 6, 9, 10], [5, 7, 10, 12], [5, 10, 11, 12]]]
def ActiveStabHigh344_9_reps:List (List Nat):=[[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 10, 14], [3, 5, 11, 12], [3, 5, 11, 13], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14], [3, 5, 14, 14], [3, 7, 9, 12], [3, 7, 9, 13], [3, 7, 9, 14], [3, 7, 11, 12], [3, 7, 11, 13], [3, 7, 12, 13], [3, 7, 13, 13], [3, 7, 13, 14], [3, 9, 12, 14], [3, 9, 13, 14], [3, 9, 14, 14], [3, 11, 12, 13], [3, 11, 13, 13], [3, 11, 13, 14], [3, 12, 13, 14], [3, 13, 13, 14], [5, 6, 9, 10], [5, 6, 9, 11], [5, 6, 9, 14], [5, 6, 11, 11], [5, 6, 11, 12], [5, 6, 11, 13], [5, 6, 13, 14], [5, 7, 9, 10], [5, 7, 9, 11], [5, 7, 9, 14], [5, 7, 10, 11], [5, 7, 10, 12], [5, 7, 10, 13], [5, 7, 10, 14], [5, 7, 11, 11], [5, 7, 11, 12], [5, 7, 11, 13], [5, 7, 11, 14], [5, 7, 12, 14], [5, 7, 13, 14], [5, 7, 14, 14], [5, 9, 10, 14], [5, 9, 11, 14], [5, 9, 14, 14], [5, 10, 11, 12], [5, 10, 11, 13], [5, 10, 11, 14], [5, 10, 13, 14], [5, 11, 11, 12], [5, 11, 11, 13], [5, 11, 11, 14], [5, 11, 12, 14], [5, 11, 13, 14], [5, 11, 14, 14], [5, 13, 14, 14], [7, 7, 9, 10], [7, 7, 9, 11], [7, 7, 9, 12], [7, 7, 9, 13], [7, 7, 9, 14], [7, 7, 11, 11], [7, 7, 11, 12], [7, 7, 11, 13], [7, 7, 12, 13], [7, 7, 13, 13], [7, 7, 13, 14], [7, 9, 10, 12], [7, 9, 10, 13], [7, 9, 11, 12], [7, 9, 11, 13], [7, 9, 11, 14], [7, 9, 12, 14], [7, 9, 13, 14], [7, 9, 14, 14], [7, 11, 11, 12], [7, 11, 11, 13], [7, 11, 12, 13], [7, 11, 13, 13], [7, 11, 13, 14], [7, 12, 13, 14], [7, 13, 13, 14], [9, 10, 13, 14], [9, 11, 12, 14], [9, 11, 13, 14], [9, 11, 14, 14], [9, 13, 14, 14], [11, 11, 12, 13], [11, 11, 13, 13], [11, 11, 13, 14], [11, 12, 13, 14], [11, 13, 13, 14], [13, 13, 14, 14]]
theorem ActiveStabHigh344_9_blocks_eq : highMemoActiveRepRows [7, 7, 11] hitRows44Data ActiveStabHigh344_9_reps rowMemo44=ActiveStabHigh344_9_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh344_9_stab:List (List Nat):=[[0, 1, 2, 3], [1, 0, 2, 3]]
theorem ActiveStabHigh344_9_norm : stabCheck 4 [7, 7, 11] (hitRows 4 4) ActiveStabHigh344_9_reps ActiveStabHigh344_9_stab=true:=by
  rw [hitRows44_exact];decide
theorem ActiveStabHigh344_9_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 4 4) [7, 7, 11] ActiveStabHigh344_9_reps):acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 4 4) [7, 7, 11] hitRows44Data ActiveStabHigh344_9_reps rowMemo44
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh344_9_reps.all (fun B=>hitRows44Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([7, 7, 11]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh344_9_blocks ActiveStabHigh344_9_blocks_eq g hg
  simp [ActiveStabHigh344_9_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveStabHigh344_9_b0_cover g hg
#print axioms ActiveStabHigh344_9_norm
#print axioms ActiveStabHigh344_9_cover
end M3Graph
