import ActiveStabHigh334_1Part0
import ActiveStabHigh334_1Part1
import ActiveStabHigh334_1Part2
import ActiveStabHigh334_1Part3
import ActiveStabHigh334_1Part4
import ActiveStabHigh334_1Part5
import HighActiveRep
import HighMemo34
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ActiveStabHigh334_1_blocks:List (List (List Nat)):=[[[3, 5, 9], [3, 5, 10], [3, 5, 11]], [[3, 5, 12]], [[3, 5, 13], [3, 5, 14]], [[3, 6, 9]], [[3, 6, 11]], [[3, 6, 12]], [[3, 6, 13], [3, 6, 14], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 13, 14]], [[5, 6, 9]], [[5, 6, 10]], [[5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 9]], [[5, 7, 10], [5, 7, 11], [5, 7, 12], [5, 7, 14], [5, 9, 11], [5, 9, 14]], [[5, 10, 12]], [[5, 10, 13], [5, 11, 12], [5, 11, 13], [5, 11, 14], [5, 12, 14], [5, 13, 14]], [[6, 7, 9], [6, 7, 11], [6, 7, 12], [6, 7, 13], [6, 7, 14]], [[6, 9, 12]], [[6, 9, 13], [6, 11, 12]], [[6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 14], [7, 11, 12], [7, 11, 13], [7, 12, 13], [7, 12, 14], [7, 13, 14], [12, 13, 14]]]
def ActiveStabHigh334_1_reps:List (List Nat):=[[3, 5, 9], [3, 5, 10], [3, 5, 11], [3, 5, 12], [3, 5, 13], [3, 5, 14], [3, 6, 9], [3, 6, 11], [3, 6, 12], [3, 6, 13], [3, 6, 14], [3, 7, 11], [3, 7, 12], [3, 7, 13], [3, 7, 14], [3, 12, 13], [3, 13, 13], [3, 13, 14], [5, 6, 9], [5, 6, 10], [5, 6, 11], [5, 6, 12], [5, 6, 13], [5, 6, 14], [5, 7, 9], [5, 7, 10], [5, 7, 11], [5, 7, 12], [5, 7, 13], [5, 7, 14], [5, 9, 11], [5, 9, 14], [5, 10, 12], [5, 10, 13], [5, 11, 11], [5, 11, 12], [5, 11, 13], [5, 11, 14], [5, 12, 14], [5, 13, 14], [5, 14, 14], [6, 7, 9], [6, 7, 11], [6, 7, 12], [6, 7, 13], [6, 7, 14], [6, 9, 12], [6, 9, 13], [6, 11, 11], [6, 11, 12], [6, 11, 13], [6, 11, 14], [6, 12, 13], [6, 13, 13], [6, 13, 14], [7, 7, 11], [7, 7, 12], [7, 7, 13], [7, 7, 14], [7, 11, 12], [7, 11, 13], [7, 12, 13], [7, 12, 14], [7, 13, 13], [7, 13, 14], [7, 14, 14], [12, 13, 14], [13, 13, 14]]
theorem ActiveStabHigh334_1_blocks_eq : highMemoActiveRepRows [3, 5, 10] hitRows34Data ActiveStabHigh334_1_reps rowMemo34=ActiveStabHigh334_1_blocks.flatten:=by
  apply beq_iff_eq.mp;decide
def ActiveStabHigh334_1_stab:List (List Nat):=[[0, 1, 2, 3], [1, 0, 3, 2]]
theorem ActiveStabHigh334_1_norm : stabCheck 4 [3, 5, 10] (hitRows 3 4) ActiveStabHigh334_1_reps ActiveStabHigh334_1_stab=true:=by
  rw [hitRows34_exact];decide
theorem ActiveStabHigh334_1_cover (g:Graph) (hg:g∈highForcedWeakBlock (Counts.mk 3 3 4) [3, 5, 10] ActiveStabHigh334_1_reps):acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  obtain ⟨Bs,hBs,hg⟩:=high_forced_mem_active_rep_blocks (Counts.mk 3 3 4) [3, 5, 10] hitRows34Data ActiveStabHigh334_1_reps rowMemo34
    (fun B hB=>List.contains_iff_mem.mp (List.all_eq_true.mp (show ActiveStabHigh334_1_reps.all (fun B=>hitRows34Data.contains B)=true by decide) B hB))
    (fun u hu=>rowMemo34_exact u (List.contains_iff_mem.mp (List.all_eq_true.mp (show ([3, 5, 10]:List Nat).all (fun v=>(hitMasks 4).contains v)=true by decide) u hu)))
    ActiveStabHigh334_1_blocks ActiveStabHigh334_1_blocks_eq g hg
  simp [ActiveStabHigh334_1_blocks] at hBs
  rcases hBs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
  · subst Bs;exact ActiveStabHigh334_1_b0_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b1_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b2_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b3_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b4_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b5_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b6_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b7_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b8_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b9_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b10_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b11_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b12_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b13_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b14_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b15_cover g hg
  · subst Bs;exact ActiveStabHigh334_1_b16_cover g hg
#print axioms ActiveStabHigh334_1_norm
#print axioms ActiveStabHigh334_1_cover
end M3Graph
