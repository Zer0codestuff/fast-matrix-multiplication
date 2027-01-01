import PhysicalStabilizerHigh
import ActiveStabHigh344
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
namespace PhysicalNumbering
theorem physical344_exclusion (N:PhysicalNumbering (K:=K) (I:=I) T ⟨3,4,4⟩)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):False:=by
  apply N.high_exclusion_of_stabilizer h hI _ (by decide) canonRows34_cover ActiveStabHigh344_cover
  intro a ha
  have hh:a=0∨a=1∨a=2:=by omega
  rcases hh with rfl|rfl|rfl <;> decide
end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.physical344_exclusion
