import HighActiveRep
import HighMemo44
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh344_8_b0_W:List FastAtomEntry := [⟨⟨858,51795,3499⟩,[(0, 1, 0), (1, 0, 0), (1, 2, 3), (2, 0, 1), (2, 1, 2), (0, 3, 5), (5, 2, 1), (5, 3, 2), (5, 3, 3), (0, 5, 1), (1, 5, 2), (2, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0)],Atom.plane 0 1 1⟩,⟨⟨860,51795,3499⟩,[(0, 2, 1), (1, 0, 0), (1, 2, 3), (2, 0, 1), (2, 1, 2), (0, 3, 5), (5, 1, 0), (5, 3, 2), (5, 3, 3), (0, 5, 0), (1, 5, 2), (2, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 1)],Atom.plane 0 1 1⟩,⟨⟨862,51795,3499⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 2, 3), (2, 0, 1), (2, 1, 2), (0, 3, 5), (5, 3, 2), (5, 3, 3), (1, 5, 2), (2, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 0), (5, 5, 1)],Atom.plane 0 1 1⟩,⟨⟨860,55891,3499⟩,[(0, 2, 1), (0, 3, 0), (1, 0, 0), (1, 2, 3), (2, 0, 1), (2, 1, 2), (5, 1, 0), (5, 3, 2), (5, 3, 3), (1, 5, 2), (2, 5, 3), (0, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 1)],Atom.plane 0 1 1⟩,⟨⟨1443,43365,3499⟩,[(0, 0, 0), (0, 1, 1), (1, 1, 2), (1, 3, 3), (2, 0, 2), (2, 2, 3), (5, 2, 0), (5, 3, 1), (1, 5, 0), (2, 5, 1), (0, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 3, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 1 0⟩,⟨⟨1446,43365,3499⟩,[(0, 1, 1), (0, 2, 0), (1, 1, 2), (1, 3, 3), (2, 0, 2), (2, 2, 3), (5, 0, 0), (5, 3, 1), (1, 5, 0), (2, 5, 1), (0, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 3, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 1 0⟩,⟨⟨1449,43365,3499⟩,[(0, 0, 0), (0, 3, 1), (1, 1, 2), (1, 3, 3), (2, 0, 2), (2, 2, 3), (5, 1, 1), (5, 2, 0), (1, 5, 0), (2, 5, 1), (0, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 3, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 1 0⟩,⟨⟨1452,43365,3499⟩,[(0, 2, 0), (0, 3, 1), (1, 1, 2), (1, 3, 3), (2, 0, 2), (2, 2, 3), (5, 0, 0), (5, 1, 1), (1, 5, 0), (2, 5, 1), (0, 5, 5), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 3, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 1 0⟩]
theorem ActiveStabHigh344_8_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 4 4) [3, 13, 14] [[3, 5, 10, 12], [3, 5, 10, 13], [5, 6, 9, 10]],acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 4 4) [3, 13, 14] [[3, 5, 10, 12], [3, 5, 10, 13], [5, 6, 9, 10]] ActiveStabHigh344_8_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh344_8_blocks:List (List (List Nat)):=[[[3, 5, 10, 12], [3, 5, 10, 13], [5, 6, 9, 10]]]
def ActiveStabHigh344_8_reps:List (List Nat):=[[3, 5, 9, 14], [3, 5, 10, 12], [3, 5, 10, 13], [3, 5, 11, 12], [3, 5, 11, 13], [3, 5, 11, 14], [3, 5, 12, 14], [3, 5, 13, 14], [3, 5, 14, 14], [3, 7, 11, 12], [3, 7, 11, 13], [3, 7, 12, 13], [3, 7, 13, 13], [3, 7, 13, 14], [3, 12, 13, 14], [3, 13, 13, 14], [5, 6, 9, 10], [5, 6, 9, 11], [5, 6, 9, 14], [5, 6, 11, 11], [5, 6, 11, 12], [5, 6, 11, 13], [5, 6, 13, 14], [5, 7, 9, 11], [5, 7, 9, 14], [5, 7, 10, 11], [5, 7, 10, 12], [5, 7, 10, 13], [5, 7, 10, 14], [5, 7, 11, 11], [5, 7, 11, 12], [5, 7, 11, 13], [5, 7, 11, 14], [5, 7, 12, 14], [5, 7, 13, 14], [5, 7, 14, 14], [5, 9, 14, 14], [5, 10, 13, 14], [5, 11, 11, 12], [5, 11, 11, 13], [5, 11, 11, 14], [5, 11, 12, 14], [5, 11, 13, 14], [5, 11, 14, 14], [5, 13, 14, 14], [7, 7, 11, 11], [7, 7, 11, 12], [7, 7, 11, 13], [7, 7, 12, 13], [7, 7, 13, 13], [7, 7, 13, 14], [7, 11, 12, 13], [7, 11, 13, 13], [7, 11, 13, 14], [7, 12, 13, 14], [7, 13, 13, 14], [13, 13, 14, 14]]
theorem ActiveStabHigh344_8_blocks_eq : highMemoActiveRepRows [3, 13, 14] hitRows44Data ActiveStabHigh344_8_reps rowMemo44=ActiveStabHigh344_8_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh344_8_stab:List (List Nat):=[[0, 1, 2, 3], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 3, 2]]
theorem ActiveStabHigh344_8_norm : stabCheck 4 [3, 13, 14] (hitRows 4 4) ActiveStabHigh344_8_reps ActiveStabHigh344_8_stab=true:=by
  rw [hitRows44_exact];decide
theorem ActiveStabHigh344_8_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 4 4) [3, 13, 14] ActiveStabHigh344_8_reps):acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 4 4) [3, 13, 14] hitRows44Data ActiveStabHigh344_8_reps rowMemo44
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh344_8_reps.all (fun B=>hitRows44Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo44_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 13, 14]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh344_8_blocks ActiveStabHigh344_8_blocks_eq g hg
  simp [ActiveStabHigh344_8_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveStabHigh344_8_b0_cover g hg
#print axioms ActiveStabHigh344_8_norm
#print axioms ActiveStabHigh344_8_cover
end M3Graph
