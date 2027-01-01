import BPlanePhysicalFamily
import OrbitTrim
import HighC5Broad
import High224Combined
import High234Chunked
import High244Chunked
import Kernel222
import Kernel233Light
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {s:Counts}
namespace PhysicalNumbering
theorem high_exclusion_of_cover (N:PhysicalNumbering (K:=K) (I:=I) T s)
    (h:T.IsMinimal) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (hc:4≤s.c)
    (hcanon:hitCanonCheck s.a s.c=true)
    (hcover:∀g∈highCanonicalPruned s,acceptKey s (g.key s)=false):False:=by
  obtain ⟨g,hg,hc⟩:=high_graph_normalized s N.family.graph (N.family.rowReady_of_family hs hc hI) hcanon
  have he:=N.orbit_accept_actual h hI hs g hg
  rw [hcover g hc] at he
  contradiction

theorem physical_max5_exclusion (N:PhysicalNumbering (K:=K) (I:=I) T s)
    (h:T.IsMinimal) (hI:Fintype.card I≤21) (hc:2≤s.a∧s.a≤s.b∧s.b≤s.c∧s.c=5):False:=by
  have hs:∀a<3,s.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> simp [Counts.size] <;> omega
  exact max5_broad_exclusion s N.family.graph hc (N.family.rowReady_of_family hs (by omega) hI)
    (N.orbit_accept_actual h hI hs)

theorem physical224_exclusion (N:PhysicalNumbering (K:=K) (I:=I) T ⟨2,2,4⟩)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):False:=by
  apply N.high_exclusion_of_cover h hI _ (by decide) canonRows24_cover HighAtom224_cover
  intro a ha
  have hh:a=0∨a=1∨a=2:=by omega
  rcases hh with rfl|rfl|rfl <;> decide

theorem physical234_exclusion (N:PhysicalNumbering (K:=K) (I:=I) T ⟨2,3,4⟩)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):False:=by
  apply N.high_exclusion_of_cover h hI _ (by decide) canonRows24_cover HighAtom234_cover
  intro a ha
  have hh:a=0∨a=1∨a=2:=by omega
  rcases hh with rfl|rfl|rfl <;> decide

theorem physical244_exclusion (N:PhysicalNumbering (K:=K) (I:=I) T ⟨2,4,4⟩)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):False:=by
  apply N.high_exclusion_of_cover h hI _ (by decide) canonRows24_cover HighAtom244_cover
  intro a ha
  have hh:a=0∨a=1∨a=2:=by omega
  rcases hh with rfl|rfl|rfl <;> decide

theorem actual222_residual (N:PhysicalNumbering (K:=K) (I:=I) T ns222)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):∃g∈old222,∃N':PhysicalNumbering T ns222,N'.family.graph=g:=by
  have hs:∀a<3,ns222.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  obtain ⟨g,hg,he⟩:=cover222_exact N.family.graph N.family.graph_bounded (N.acceptKey_actual h hI hs)
  have hB:g.bounded ns222=true:=List.all_eq_true.mp (show old222.all (fun g=>g.bounded ns222)=true by decide) g hg
  obtain ⟨N',hN'⟩:=(RelabelEquiv.numbering_iff T ns222 he N.family.graph_bounded hB hs).mp ⟨N,rfl⟩
  exact ⟨g,hg,N',hN'⟩

theorem actual233_residual (N:PhysicalNumbering (K:=K) (I:=I) T ns233)
    (h:T.IsMinimal) (hI:Fintype.card I≤21):∃g∈old233,∃N':PhysicalNumbering T ns233,N'.family.graph=g:=by
  have hs:∀a<3,ns233.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  obtain ⟨g,hg,he⟩:=cover233_light_family N.family (N.orbit_accept_actual h hI hs)
  have hB:g.bounded ns233=true:=List.all_eq_true.mp (show old233.all (fun g=>g.bounded ns233)=true by decide) g hg
  obtain ⟨N',hN'⟩:=(RelabelEquiv.numbering_iff T ns233 he N.family.graph_bounded hB hs).mp ⟨N,rfl⟩
  exact ⟨g,hg,N',hN'⟩
end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.physical_max5_exclusion
#print axioms M3Graph.PhysicalNumbering.physical224_exclusion
#print axioms M3Graph.PhysicalNumbering.physical234_exclusion
#print axioms M3Graph.PhysicalNumbering.physical244_exclusion
#print axioms M3Graph.PhysicalNumbering.actual222_residual
#print axioms M3Graph.PhysicalNumbering.actual233_residual
