import HighActiveRep
import HighMemo34
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh334_10_b0_W:List FastAtomEntry := [⟨⟨84,2387,3423⟩,[(0, 2, 0), (1, 1, 0), (2, 0, 0), (5, 0, 1), (5, 1, 2), (5, 2, 3), (0, 5, 1), (1, 5, 1), (0, 5, 2), (2, 5, 2), (1, 5, 3), (2, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5)],Atom.plane 0 2 1⟩,⟨⟨340,2643,3423⟩,[(0, 2, 1), (1, 1, 0), (2, 0, 0), (2, 2, 3), (5, 0, 1), (5, 1, 2), (0, 5, 0), (1, 5, 1), (0, 5, 2), (2, 5, 2), (1, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 3)],Atom.plane 0 2 0⟩,⟨⟨468,2659,3423⟩,[(0, 2, 1), (1, 1, 1), (2, 0, 0), (2, 1, 2), (2, 2, 3), (5, 0, 1), (0, 5, 0), (1, 5, 0), (0, 5, 2), (1, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 2 0⟩,⟨⟨244,3171,3423⟩,[(0, 2, 2), (1, 1, 1), (1, 2, 3), (2, 0, 0), (2, 1, 2), (5, 0, 1), (0, 5, 0), (1, 5, 0), (0, 5, 1), (2, 5, 3), (5, 0, 5), (5, 1, 5), (5, 2, 5), (5, 5, 2), (5, 5, 3)],Atom.plane 0 2 0⟩]
theorem ActiveStabHigh334_10_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [7, 11, 13] [[3, 5, 9], [3, 5, 10], [3, 6, 10], [3, 6, 12], [3, 7, 12], [3, 12, 13], [3, 12, 14], [6, 7, 10], [6, 10, 13]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [7, 11, 13] [[3, 5, 9], [3, 5, 10], [3, 6, 10], [3, 6, 12], [3, 7, 12], [3, 12, 13], [3, 12, 14], [6, 7, 10], [6, 10, 13]] ActiveStabHigh334_10_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_10_blocks:List (List (List Nat)):=[[[3, 5, 9], [3, 5, 10], [3, 6, 10], [3, 6, 12], [3, 7, 12], [3, 12, 13], [3, 12, 14], [6, 7, 10], [6, 10, 13]]]
def ActiveStabHigh334_10_reps:List (List Nat):=[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 14], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 12, 14], [3, 13, 13], [3, 13, 14], [3, 14, 14], [6, 7, 10], [6, 7, 11], [6, 7, 14], [6, 10, 13], [6, 11, 11], [6, 11, 13], [6, 11, 14], [7, 7, 11], [7, 7, 14], [7, 11, 13], [7, 11, 14], [7, 14, 14]]
theorem ActiveStabHigh334_10_blocks_eq : highMemoActiveRepRows [7, 11, 13] hitRows34Data ActiveStabHigh334_10_reps rowMemo34=ActiveStabHigh334_10_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh334_10_stab:List (List Nat):=[[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]
theorem ActiveStabHigh334_10_norm : stabCheck 4 [7, 11, 13] (hitRows 3 4) ActiveStabHigh334_10_reps ActiveStabHigh334_10_stab=true:=by
  rw [hitRows34_exact];decide
theorem ActiveStabHigh334_10_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 3 4) [7, 11, 13] ActiveStabHigh334_10_reps):acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 3 4) [7, 11, 13] hitRows34Data ActiveStabHigh334_10_reps rowMemo34
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh334_10_reps.all (fun B=>hitRows34Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo34_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([7, 11, 13]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh334_10_blocks ActiveStabHigh334_10_blocks_eq g hg
  simp [ActiveStabHigh334_10_blocks] at hBs
  rcases hBs with h0
  · subst Bs;exact ActiveStabHigh334_10_b0_cover g hg
#print axioms ActiveStabHigh334_10_norm
#print axioms ActiveStabHigh334_10_cover
end M3Graph
