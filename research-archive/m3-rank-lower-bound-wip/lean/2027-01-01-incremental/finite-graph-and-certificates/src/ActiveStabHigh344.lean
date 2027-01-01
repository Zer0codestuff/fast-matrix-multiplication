import ActiveStabHigh344_0
import ActiveStabHigh344_1Split
import ActiveStabHigh344_2
import ActiveStabHigh344_3
import ActiveStabHigh344_4
import ActiveStabHigh344_5
import ActiveStabHigh344_6
import ActiveStabHigh344_7
import ActiveStabHigh344_8
import ActiveStabHigh344_9
import ActiveStabHigh344_10
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ActiveStabHigh344_cover (A:List Nat) (hA:A∈canonHitRows 3 4):∃reps stab:List (List Nat),
    stabCheck 4 A (hitRows 4 4) reps stab=true ∧ ∀g∈highForcedWeakBlock (Counts.mk 3 4 4) A reps,acceptKey (Counts.mk 3 4 4) (g.key (Counts.mk 3 4 4))=false:=by
  rw [canonRows34] at hA
  simp at hA
  rcases hA with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10
  · subst A;exact ⟨ActiveStabHigh344_0_reps,ActiveStabHigh344_0_stab,ActiveStabHigh344_0_norm,ActiveStabHigh344_0_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_1_reps,ActiveStabHigh344_1_stab,ActiveStabHigh344_1_norm,ActiveStabHigh344_1_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_2_reps,ActiveStabHigh344_2_stab,ActiveStabHigh344_2_norm,ActiveStabHigh344_2_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_3_reps,ActiveStabHigh344_3_stab,ActiveStabHigh344_3_norm,ActiveStabHigh344_3_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_4_reps,ActiveStabHigh344_4_stab,ActiveStabHigh344_4_norm,ActiveStabHigh344_4_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_5_reps,ActiveStabHigh344_5_stab,ActiveStabHigh344_5_norm,ActiveStabHigh344_5_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_6_reps,ActiveStabHigh344_6_stab,ActiveStabHigh344_6_norm,ActiveStabHigh344_6_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_7_reps,ActiveStabHigh344_7_stab,ActiveStabHigh344_7_norm,ActiveStabHigh344_7_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_8_reps,ActiveStabHigh344_8_stab,ActiveStabHigh344_8_norm,ActiveStabHigh344_8_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_9_reps,ActiveStabHigh344_9_stab,ActiveStabHigh344_9_norm,ActiveStabHigh344_9_cover⟩
  · subst A;exact ⟨ActiveStabHigh344_10_reps,ActiveStabHigh344_10_stab,ActiveStabHigh344_10_norm,ActiveStabHigh344_10_cover⟩
#print axioms ActiveStabHigh344_cover
end M3Graph
