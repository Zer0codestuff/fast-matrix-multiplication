import ActiveStabHigh334_3Part0
import ActiveStabHigh334_3Part1
import HighActiveRep
import HighMemo34
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh334_3_blocks:List (List (List Nat)):=[[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 14], [3, 6, 9]], [[3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 9], [3, 7, 10], [3, 7, 12], [3, 7, 13], [3, 7, 14]], [[3, 9, 12], [3, 9, 13], [3, 9, 14]], [[3, 10, 12], [3, 10, 13], [3, 10, 14], [3, 11, 12], [3, 11, 13], [3, 11, 14], [3, 12, 13]], [[3, 12, 14], [3, 13, 14], [6, 7, 9], [6, 9, 10], [6, 9, 11], [6, 9, 14], [7, 7, 9], [7, 9, 10], [7, 9, 11], [7, 9, 14]], [[9, 10, 12], [9, 10, 13], [9, 10, 14], [9, 11, 13], [9, 11, 14]]]
def ActiveStabHigh334_3_reps:List (List Nat):=[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 14], [3, 6, 9], [3, 6, 10], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 9], [3, 7, 10], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 9, 12], [3, 9, 13], [3, 9, 14], [3, 10, 12], [3, 10, 13], [3, 10, 14], [3, 11, 12], [3, 11, 13], [3, 11, 14], [3, 12, 13], [3, 12, 14], [3, 13, 13], [3, 13, 14], [3, 14, 14], [6, 7, 9], [6, 7, 10], [6, 7, 11], [6, 7, 14], [6, 9, 10], [6, 9, 11], [6, 9, 14], [6, 10, 11], [6, 10, 13], [6, 11, 11], [6, 11, 13], [6, 11, 14], [7, 7, 9], [7, 7, 10], [7, 7, 11], [7, 7, 14], [7, 9, 10], [7, 9, 11], [7, 9, 14], [7, 10, 11], [7, 10, 12], [7, 10, 13], [7, 10, 14], [7, 11, 11], [7, 11, 13], [7, 11, 14], [7, 14, 14], [9, 10, 12], [9, 10, 13], [9, 10, 14], [9, 11, 13], [9, 11, 14], [9, 14, 14], [10, 11, 12], [10, 11, 13], [10, 11, 14], [10, 13, 13], [10, 13, 14], [11, 11, 13], [11, 11, 14], [11, 13, 14], [11, 14, 14]]
theorem ActiveStabHigh334_3_blocks_eq : highMemoActiveRepRows [3, 5, 14] hitRows34Data ActiveStabHigh334_3_reps rowMemo34=ActiveStabHigh334_3_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh334_3_stab:List (List Nat):=[[0, 1, 2, 3], [0, 2, 1, 3]]
theorem ActiveStabHigh334_3_norm : stabCheck 4 [3, 5, 14] (hitRows 3 4) ActiveStabHigh334_3_reps ActiveStabHigh334_3_stab=true:=by
  rw [hitRows34_exact];decide
theorem ActiveStabHigh334_3_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 5, 14] ActiveStabHigh334_3_reps):acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 3 4) [3, 5, 14] hitRows34Data ActiveStabHigh334_3_reps rowMemo34
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh334_3_reps.all (fun B=>hitRows34Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo34_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 5, 14]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh334_3_blocks ActiveStabHigh334_3_blocks_eq g hg
  simp [ActiveStabHigh334_3_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5
  · subst Bs;exact ActiveStabHigh334_3_b0_cover g hg
  · subst Bs;exact ActiveStabHigh334_3_b1_cover g hg
  · subst Bs;exact ActiveStabHigh334_3_b2_cover g hg
  · subst Bs;exact ActiveStabHigh334_3_b3_cover g hg
  · subst Bs;exact ActiveStabHigh334_3_b4_cover g hg
  · subst Bs;exact ActiveStabHigh334_3_b5_cover g hg
#print axioms ActiveStabHigh334_3_norm
#print axioms ActiveStabHigh334_3_cover
end M3Graph
