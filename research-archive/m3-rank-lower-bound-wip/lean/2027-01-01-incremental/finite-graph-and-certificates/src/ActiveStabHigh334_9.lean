import HighActiveRep
import HighMemo34
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh334_9_b0_W:List FastAtomEntry := []
theorem ActiveStabHigh334_9_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [7, 7, 11] [[3, 5, 9], [3, 5, 10], [3, 5, 12], [3, 7, 12], [3, 9, 12], [3, 11, 12], [3, 12, 13], [5, 6, 9], [5, 6, 12], [5, 7, 9], [5, 7, 10], [5, 7, 12], [5, 9, 10], [5, 9, 11], [5, 9, 14], [5, 10, 11]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [7, 7, 11] [[3, 5, 9], [3, 5, 10], [3, 5, 12], [3, 7, 12], [3, 9, 12], [3, 11, 12], [3, 12, 13], [5, 6, 9], [5, 6, 12], [5, 7, 9], [5, 7, 10], [5, 7, 12], [5, 9, 10], [5, 9, 11], [5, 9, 14], [5, 10, 11]] ActiveStabHigh334_9_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_9_b1_W:List FastAtomEntry := [⟨⟨319,3241,2303⟩,[(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 2, 3), (5, 0, 3), (5, 1, 3), (2, 5, 0), (2, 5, 1), (5, 5, 2)],Atom.shape⟩]
theorem ActiveStabHigh334_9_b1_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [7, 7, 11] [[5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 11, 12], [5, 12, 14], [7, 7, 12], [7, 9, 12], [7, 11, 12], [7, 12, 13], [9, 10, 12], [9, 11, 12], [9, 12, 14], [11, 11, 12], [11, 12, 13], [12, 13, 14]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [7, 7, 11] [[5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 11, 12], [5, 12, 14], [7, 7, 12], [7, 9, 12], [7, 11, 12], [7, 12, 13], [9, 10, 12], [9, 11, 12], [9, 12, 14], [11, 11, 12], [11, 12, 13], [12, 13, 14]] ActiveStabHigh334_9_b1_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_9_blocks:List (List (List Nat)):=[[[3, 5, 9], [3, 5, 10], [3, 5, 12], [3, 7, 12], [3, 9, 12], [3, 11, 12], [3, 12, 13], [5, 6, 9], [5, 6, 12], [5, 7, 9], [5, 7, 10], [5, 7, 12], [5, 9, 10], [5, 9, 11], [5, 9, 14], [5, 10, 11]], [[5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 11, 12], [5, 12, 14], [7, 7, 12], [7, 9, 12], [7, 11, 12], [7, 12, 13], [9, 10, 12], [9, 11, 12], [9, 12, 14], [11, 11, 12], [11, 12, 13], [12, 13, 14]]]
def ActiveStabHigh334_9_reps:List (List Nat):=[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 7, 9], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 9, 12], [3, 9, 13], [3, 9, 14], [3, 11, 12], [3, 11, 13], [3, 12, 13], [3, 13, 13], [3, 13, 14], [5, 6, 9], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 7, 9], [5, 7, 10], [5, 7, 11], [5, 7, 12], [5, 7, 13], [5, 7, 14], [5, 9, 10], [5, 9, 11], [5, 9, 14], [5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 11, 11], [5, 11, 12], [5, 11, 13], [5, 11, 14], [5, 12, 14], [5, 13, 14], [5, 14, 14], [7, 7, 9], [7, 7, 11], [7, 7, 12], [7, 7, 13], [7, 9, 10], [7, 9, 11], [7, 9, 12], [7, 9, 13], [7, 9, 14], [7, 11, 11], [7, 11, 12], [7, 11, 13], [7, 12, 13], [7, 13, 13], [7, 13, 14], [9, 10, 12], [9, 10, 13], [9, 11, 12], [9, 11, 13], [9, 11, 14], [9, 12, 14], [9, 13, 14], [9, 14, 14], [11, 11, 12], [11, 11, 13], [11, 12, 13], [11, 13, 13], [11, 13, 14], [12, 13, 14], [13, 13, 14]]
theorem ActiveStabHigh334_9_blocks_eq : highMemoActiveRepRows [7, 7, 11] hitRows34Data ActiveStabHigh334_9_reps rowMemo34=ActiveStabHigh334_9_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh334_9_stab:List (List Nat):=[[0, 1, 2, 3], [1, 0, 2, 3]]
theorem ActiveStabHigh334_9_norm : stabCheck 4 [7, 7, 11] (hitRows 3 4) ActiveStabHigh334_9_reps ActiveStabHigh334_9_stab=true:=by
  rw [hitRows34_exact];decide
theorem ActiveStabHigh334_9_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 3 4) [7, 7, 11] ActiveStabHigh334_9_reps):acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 3 4) [7, 7, 11] hitRows34Data ActiveStabHigh334_9_reps rowMemo34
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh334_9_reps.all (fun B=>hitRows34Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo34_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([7, 7, 11]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh334_9_blocks ActiveStabHigh334_9_blocks_eq g hg
  simp [ActiveStabHigh334_9_blocks] at hBs
  rcases hBs with h0|h1
  · subst Bs;exact ActiveStabHigh334_9_b0_cover g hg
  · subst Bs;exact ActiveStabHigh334_9_b1_cover g hg
#print axioms ActiveStabHigh334_9_norm
#print axioms ActiveStabHigh334_9_cover
end M3Graph
