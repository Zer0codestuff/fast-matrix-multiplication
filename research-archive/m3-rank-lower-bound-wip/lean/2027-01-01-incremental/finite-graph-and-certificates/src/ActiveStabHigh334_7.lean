import HighActiveRep
import HighMemo34
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh334_7_b0_W:List FastAtomEntry := [⟨⟨362,2643,3471⟩,[(0, 1, 0), (1, 0, 0), (1, 2, 3), (2, 0, 0), (2, 2, 3), (5, 0, 1), (5, 1, 2), (5, 2, 1), (0, 5, 1), (1, 5, 2), (2, 5, 2), (0, 5, 5), (5, 1, 5), (5, 5, 3)],Atom.shape⟩,⟨⟨366,2643,3471⟩,[(0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 2, 3), (2, 0, 0), (2, 2, 3), (5, 0, 1), (5, 1, 2), (1, 5, 2), (2, 5, 2), (0, 5, 5), (5, 1, 5), (5, 5, 1), (5, 5, 3)],Atom.shape⟩,⟨⟨506,2659,3471⟩,[(0, 1, 1), (1, 0, 0), (1, 1, 2), (1, 2, 3), (2, 0, 0), (2, 1, 2), (2, 2, 3), (5, 0, 1), (5, 2, 1), (0, 5, 0), (0, 5, 5), (5, 5, 2), (5, 5, 3)],Atom.shape⟩,⟨⟨508,2659,3471⟩,[(0, 2, 1), (1, 0, 0), (1, 1, 2), (1, 2, 3), (2, 0, 0), (2, 1, 2), (2, 2, 3), (5, 0, 1), (5, 1, 1), (0, 5, 0), (0, 5, 5), (5, 5, 2), (5, 5, 3)],Atom.shape⟩,⟨⟨220,3427,3471⟩,[(0, 2, 0), (1, 0, 0), (1, 1, 2), (2, 0, 0), (2, 1, 2), (5, 0, 1), (5, 1, 1), (5, 2, 2), (5, 2, 3), (0, 5, 1), (1, 5, 3), (2, 5, 3), (0, 5, 5)],Atom.shape⟩,⟨⟨222,3427,3471⟩,[(0, 1, 1), (0, 2, 0), (1, 0, 0), (1, 1, 2), (2, 0, 0), (2, 1, 2), (5, 0, 1), (5, 2, 2), (5, 2, 3), (1, 5, 3), (2, 5, 3), (0, 5, 5), (5, 5, 1)],Atom.shape⟩]
theorem ActiveStabHigh334_7_b0_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 13, 13] [[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 12, 14]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [3, 13, 13] [[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 12, 14]] ActiveStabHigh334_7_b0_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_7_b1_W:List FastAtomEntry := [⟨⟨433,2661,3471⟩,[(0, 0, 0), (1, 1, 2), (1, 2, 3), (2, 1, 2), (2, 2, 3), (5, 0, 2), (5, 1, 1), (5, 2, 1), (1, 5, 0), (2, 5, 0), (0, 5, 1), (0, 5, 5), (5, 0, 5), (5, 5, 3)],Atom.shape⟩,⟨⟨435,2661,3471⟩,[(0, 0, 0), (0, 1, 1), (1, 1, 2), (1, 2, 3), (2, 1, 2), (2, 2, 3), (5, 0, 2), (5, 2, 1), (1, 5, 0), (2, 5, 0), (0, 5, 5), (5, 0, 5), (5, 5, 1), (5, 5, 3)],Atom.shape⟩,⟨⟨437,2661,3471⟩,[(0, 0, 0), (0, 2, 1), (1, 1, 2), (1, 2, 3), (2, 1, 2), (2, 2, 3), (5, 0, 2), (5, 1, 1), (1, 5, 0), (2, 5, 0), (0, 5, 5), (5, 0, 5), (5, 5, 1), (5, 5, 3)],Atom.shape⟩]
theorem ActiveStabHigh334_7_b1_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 13, 13] [[3, 13, 14], [5, 6, 9], [5, 6, 10], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 10], [5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [6, 7, 10], [6, 7, 11], [6, 7, 12], [6, 7, 13]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [3, 13, 13] [[3, 13, 14], [5, 6, 9], [5, 6, 10], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 10], [5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [6, 7, 10], [6, 7, 11], [6, 7, 12], [6, 7, 13]] ActiveStabHigh334_7_b1_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_7_b2_W:List FastAtomEntry := [⟨⟨220,3494,3471⟩,[(0, 2, 0), (1, 0, 2), (1, 1, 3), (2, 0, 2), (2, 1, 3), (5, 0, 1), (5, 1, 1), (5, 2, 2), (5, 2, 3), (1, 5, 0), (2, 5, 0), (0, 5, 1), (0, 5, 5)],Atom.shape⟩,⟨⟨221,3494,3471⟩,[(0, 0, 1), (0, 2, 0), (1, 0, 2), (1, 1, 3), (2, 0, 2), (2, 1, 3), (5, 1, 1), (5, 2, 2), (5, 2, 3), (1, 5, 0), (2, 5, 0), (0, 5, 5), (5, 5, 1)],Atom.shape⟩,⟨⟨222,3494,3471⟩,[(0, 1, 1), (0, 2, 0), (1, 0, 2), (1, 1, 3), (2, 0, 2), (2, 1, 3), (5, 0, 1), (5, 2, 2), (5, 2, 3), (1, 5, 0), (2, 5, 0), (0, 5, 5), (5, 5, 1)],Atom.shape⟩]
theorem ActiveStabHigh334_7_b2_cover : ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 13, 13] [[6, 7, 14], [6, 10, 13], [6, 11, 11], [6, 11, 12], [6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 14]],acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  apply fast_forced_block_cover (Counts.mk 3 3 4) [3, 13, 13] [[6, 7, 14], [6, 10, 13], [6, 11, 11], [6, 11, 12], [6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 14]] ActiveStabHigh334_7_b2_W
  · apply graphListEq_sound;decide
  · decide
def ActiveStabHigh334_7_blocks:List (List (List Nat)):=[[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 12, 14]], [[3, 13, 14], [5, 6, 9], [5, 6, 10], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 10], [5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [6, 7, 10], [6, 7, 11], [6, 7, 12], [6, 7, 13]], [[6, 7, 14], [6, 10, 13], [6, 11, 11], [6, 11, 12], [6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 14]]]
def ActiveStabHigh334_7_reps:List (List Nat):=[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 12, 14], [3, 13, 13], [3, 13, 14], [3, 14, 14], [5, 6, 9], [5, 6, 10], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 9], [5, 7, 10], [5, 7, 11], [5, 7, 12], [5, 7, 13], [5, 7, 14], [5, 9, 14], [5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 11, 11], [5, 11, 12], [5, 11, 13], [5, 11, 14], [5, 12, 14], [5, 13, 14], [5, 14, 14], [6, 7, 10], [6, 7, 11], [6, 7, 12], [6, 7, 13], [6, 7, 14], [6, 10, 13], [6, 11, 11], [6, 11, 12], [6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 13], [6, 13, 14], [7, 7, 11], [7, 7, 12], [7, 7, 13], [7, 7, 14], [7, 11, 12], [7, 11, 13], [7, 11, 14], [7, 12, 13], [7, 12, 14], [7, 13, 13], [7, 13, 14], [7, 14, 14], [12, 13, 14], [13, 13, 14], [13, 14, 14]]
theorem ActiveStabHigh334_7_blocks_eq : highMemoActiveRepRows [3, 13, 13] hitRows34Data ActiveStabHigh334_7_reps rowMemo34=ActiveStabHigh334_7_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh334_7_stab:List (List Nat):=[[0, 1, 2, 3], [0, 1, 3, 2]]
theorem ActiveStabHigh334_7_norm : stabCheck 4 [3, 13, 13] (hitRows 3 4) ActiveStabHigh334_7_reps ActiveStabHigh334_7_stab=true:=by
  rw [hitRows34_exact];decide
theorem ActiveStabHigh334_7_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 13, 13] ActiveStabHigh334_7_reps):acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 3 4) [3, 13, 13] hitRows34Data ActiveStabHigh334_7_reps rowMemo34
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh334_7_reps.all (fun B=>hitRows34Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo34_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 13, 13]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh334_7_blocks ActiveStabHigh334_7_blocks_eq g hg
  simp [ActiveStabHigh334_7_blocks] at hBs
  rcases hBs with h0|h1|h2
  · subst Bs;exact ActiveStabHigh334_7_b0_cover g hg
  · subst Bs;exact ActiveStabHigh334_7_b1_cover g hg
  · subst Bs;exact ActiveStabHigh334_7_b2_cover g hg
#print axioms ActiveStabHigh334_7_norm
#print axioms ActiveStabHigh334_7_cover
end M3Graph
