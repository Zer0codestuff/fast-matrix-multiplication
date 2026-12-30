import PhysicalCubePriority
import PriorityCubeCombined
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
namespace PhysicalNumbering

theorem actual333_residual (N:PhysicalNumbering (K:=K) (I:=I) T ns333) (h:T.IsMinimal) (hI:Fintype.card I≤21):
    ∃g∈old333,∃N':PhysicalNumbering T ns333,N'.family.graph=g:=by
  have hs:∀a<3,ns333.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  have hslo:∀a<3,2≤ns333.size a:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  have hshi:∀a<3,ns333.size a≤3:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  obtain ⟨N',hA,hmin⟩:=N.cube_minimal_numbering hI
  let g:=N'.family.graph
  let A:=rowMasksFromGraph ns333 g 0 2
  let B:=rowMasksFromGraph ns333 g 1 2
  have hbL:B.length=3:=by simp [B,rowMasks_length,Counts.size,ns333]
  have hBhits:∀m∈B,m∈hitMasks 3:=N'.family.weakHits_of_family 1 (by decide) (by decide) hs
  have hBrows:rows3OK B=true:=N'.family.weakRowsOK_of_family 1 (by decide) (by decide) hs
  have hBs:B.mergeSort (·≤·)∈hitRows3:=sort_hits3 B hbL hBhits hBrows
  obtain ⟨reps,stab,hcheck,hcover⟩:=priorityCube_cover A hA
  obtain ⟨g',hg',hrow,hAtA,hweak⟩:=cube_graph_stab g (N'.family.cubeReady_of_family hI) A B rfl rfl reps stab hcheck hBs
  obtain ⟨N2,hN2⟩:=N'.orbit_has_numbering g' hg'
  have hrow2:rowMasksFromGraph ns333 N2.family.graph 0 2=A:=by rw [hN2];exact hrow
  have hA2:rowMasksFromGraph ns333 N2.family.graph 0 2∈canonRows3:=hrow2.symm ▸ hA
  have hmin2:∀M:PhysicalNumbering (K:=K) (I:=I) T ns333,rowMasksFromGraph ns333 M.family.graph 0 2∈canonRows3→
      cubePriority (rowMasksFromGraph ns333 N2.family.graph 0 2)≤cubePriority (rowMasksFromGraph ns333 M.family.graph 0 2):=by
    intro M hM
    rw [hrow2]
    exact hmin M hM
  have hp:=N2.cube_preferred_of_minimal hA2 hmin2
  rw [hrow2,hN2] at hp
  have hb:g'.bounded ns333=true:=by rw [←hN2];exact N2.family.graph_bounded
  have ha:acceptKey ns333 (g'.key ns333)=true:=by rw [←hN2];exact N2.acceptKey_actual h hI hs
  have hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g')=true:=by rw [←hN2];exact N2.family.matchOK_small hslo hshi
  have hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g')=true:=by rw [←hN2];exact N2.family.forcedEdge_true
  have hblock:g'∈cubePriorityBlock A reps:=List.mem_filter.mpr ⟨cubic_fast_of_weak_block A reps g' hweak hb hm hf,hp⟩
  have hk:=hcover g' hAtA hblock hb ha hm hf
  obtain ⟨r,hr,he⟩:=orbit_key_cover ns333 old333 g' hb hk
  have hbr:r.bounded ns333=true:=List.all_eq_true.mp (show old333.all (fun q=>q.bounded ns333)=true by decide) r hr
  obtain ⟨N3,hN3⟩:=(RelabelEquiv.numbering_iff T ns333 he hb hbr hs).mp ⟨N2,hN2⟩
  exact ⟨r,hr,N3,hN3⟩
end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.actual333_residual
