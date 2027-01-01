import ActiveStabHigh334_0
import ActiveStabHigh334_1Split
import ActiveStabHigh334_2
import ActiveStabHigh334_3Split
import ActiveStabHigh334_4
import ActiveStabHigh334_5Split
import ActiveStabHigh334_6
import ActiveStabHigh334_7
import ActiveStabHigh334_8
import ActiveStabHigh334_9
import ActiveStabHigh334_10
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ActiveStabHigh334_cover (A:List Nat) (hA:A∈canonHitRows 3 4):∃reps stab:List (List Nat),
    stabCheck 4 A (hitRows 3 4) reps stab=true ∧ ∀g∈highForcedWeakBlock (Counts.mk 3 3 4) A reps,acceptKey (Counts.mk 3 3 4) (g.key (Counts.mk 3 3 4))=false:=by
  rw [canonRows34] at hA
  simp at hA
  rcases hA with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10
  · subst A;exact ⟨ActiveStabHigh334_0_reps,ActiveStabHigh334_0_stab,ActiveStabHigh334_0_norm,ActiveStabHigh334_0_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_1_reps,ActiveStabHigh334_1_stab,ActiveStabHigh334_1_norm,ActiveStabHigh334_1_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_2_reps,ActiveStabHigh334_2_stab,ActiveStabHigh334_2_norm,ActiveStabHigh334_2_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_3_reps,ActiveStabHigh334_3_stab,ActiveStabHigh334_3_norm,ActiveStabHigh334_3_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_4_reps,ActiveStabHigh334_4_stab,ActiveStabHigh334_4_norm,ActiveStabHigh334_4_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_5_reps,ActiveStabHigh334_5_stab,ActiveStabHigh334_5_norm,ActiveStabHigh334_5_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_6_reps,ActiveStabHigh334_6_stab,ActiveStabHigh334_6_norm,ActiveStabHigh334_6_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_7_reps,ActiveStabHigh334_7_stab,ActiveStabHigh334_7_norm,ActiveStabHigh334_7_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_8_reps,ActiveStabHigh334_8_stab,ActiveStabHigh334_8_norm,ActiveStabHigh334_8_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_9_reps,ActiveStabHigh334_9_stab,ActiveStabHigh334_9_norm,ActiveStabHigh334_9_cover⟩
  · subst A;exact ⟨ActiveStabHigh334_10_reps,ActiveStabHigh334_10_stab,ActiveStabHigh334_10_norm,ActiveStabHigh334_10_cover⟩
#print axioms ActiveStabHigh334_cover
end M3Graph
