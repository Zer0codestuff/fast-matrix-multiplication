import PhysicalBroadPartial
import BKernel223LightMerged
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
namespace PhysicalNumbering
theorem actual223_residual (N:PhysicalNumbering (K:=K) (I:=I) T ns223)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):∃g∈old223,∃N':PhysicalNumbering T ns223,N'.family.graph=g:=by
  have hs:∀a<3,ns223.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  obtain ⟨g,hg,he⟩:=cover223_light_family N.family (N.orbit_accept_actual h hI hs)
  have hB:g.bounded ns223=true:=List.all_eq_true.mp (show old223.all (fun g=>g.bounded ns223)=true by decide) g hg
  obtain ⟨N',hN'⟩:=(RelabelEquiv.numbering_iff T ns223 he N.family.graph_bounded hB hs).mp ⟨N,rfl⟩
  exact ⟨g,hg,N',hN'⟩
end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.actual223_residual
