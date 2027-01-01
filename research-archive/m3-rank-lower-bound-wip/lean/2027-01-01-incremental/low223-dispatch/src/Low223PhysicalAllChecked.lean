import Physical223Residual
import Floor21Bridge
import Low223Residual730
import E627FinalPack04
import E630Proof09
import E1430Proof06
import TwinGraphPhysical
import OneMissGraphPhysical

#check M3Graph.PhysicalNumbering

/-! Exhaustive physical 223 dispatch. The eight exact local terminals are kernel checked; this connector
is a separate proof with a separately executed full private axiom audit.
The reflection theorem supplies an actual renumbered physical tape, not
just an abstract accepting graph. -/
namespace M3Graph
open M3Foundation
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
namespace PhysicalNumbering

theorem physical223_exclusion (N : PhysicalNumbering T ns223)
    (h : T.IsMinimal) (hI : Fintype.card I ≤ 21) : False := by
  classical
  have h21 : Fintype.card I = 21 := Nat.le_antisymm hI h.1.length_ge_twenty_one
  obtain ⟨g, hg, N', hN'⟩ := N.actual223_residual h hI
  simp only [old223, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg
  · exact M3Low627.physical627_impossible N' h hI (hN'.trans hg)
  · exact M3Low630.physical630_impossible N' h hI (hN'.trans hg)
  · exact M3Twin.twin14_physical_impossible N' h h21 (hN'.trans hg)
  · exact M3Low1430.physical1430_impossible N' h hI (hN'.trans hg)
  · exact M3Low223.physical730_impossible N' h hI (hN'.trans hg)
  · exact M3OneMiss.oneMiss8_physical_impossible N' h h21 (hN'.trans hg)
  · exact M3Twin.twin10_physical_impossible N' h h21 (hN'.trans hg)
  · exact M3OneMiss.oneMiss12_physical_impossible N' h h21 (hN'.trans hg)

end PhysicalNumbering
end M3Graph
#check M3Graph.PhysicalNumbering.physical223_exclusion
