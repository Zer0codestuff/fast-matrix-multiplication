import PhysicalBroadPartial
import HighStabilizer
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {s:Counts}
namespace PhysicalNumbering

theorem high_exclusion_of_stabilizer (N:PhysicalNumbering (K:=K) (I:=I) T s)
    (h:T.IsMinimal) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (hc:4≤s.c)
    (hcanon:hitCanonCheck s.a s.c=true)
    (hcover:∀A∈canonHitRows s.a s.c,∃ reps stab:List (List Nat),
      stabCheck s.c A (hitRows s.b s.c) reps stab=true ∧
      ∀g∈highForcedWeakBlock s A reps,acceptKey s (g.key s)=false):False:=by
  obtain ⟨g,hg,hA,hB⟩:=high_graph_rows_normalized s N.family.graph (N.family.rowReady_of_family hs hc hI) hcanon
  obtain ⟨N',hN'⟩:=N.orbit_has_numbering g hg
  obtain ⟨reps,stab,hcheck,hbad⟩:=hcover (rowMasksFromGraph s g 0 2) hA
  have hready:HighRowReady s g:=by rw [←hN'];exact N'.family.rowReady_of_family hs hc hI
  obtain ⟨g',hg',hmem⟩:=high_graph_stab_block s g hready _ _ rfl rfl _ reps stab hcheck hB
  have hg'':g'∈g.orbit s:=hg'
  rw [←hN'] at hg''
  obtain ⟨G,hG⟩:=N'.family.orbit_has_family g' hg''
  have hf:Signal.forcedEdge Ops.bool s (keyEdges s g')=true:=by rw [←hG];exact G.forcedEdge_true
  have hbound:=Graph.orbit_bounded s N'.family.graph g' hg''
  have hbad':=hbad g' (List.mem_filter.mpr ⟨hmem,graph_forced_ofSignal s g' hbound hf⟩)
  have ht:=N'.orbit_accept_actual h hI hs g' hg''
  rw [hbad'] at ht
  contradiction
end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.high_exclusion_of_stabilizer
