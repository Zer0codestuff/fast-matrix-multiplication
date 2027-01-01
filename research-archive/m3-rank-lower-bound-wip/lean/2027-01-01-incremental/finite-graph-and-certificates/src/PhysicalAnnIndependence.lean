import PhysicalAnnFrame
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem d_pair_independent (hI:Fintype.card I≤21) (e:Fin 2→Fin (s.size d)) (he:Function.Injective e) :
    LinearIndependent K (fun j=>fr.drow (e j)):=by
  exact two_atom_rows_independent fr.minimal (by simp)
    (strong_pointCapacity fr.minimal.1.reverse.rotate (by simp) (by simp) (by simp) hI)
    (fun j=>F.supports d (e j))
    (fun _ _ heq=>he (fr.station_inj d fr.hd _ _ heq))
    (fun j=>fr.dcol (e j)) (fun j=>fr.drow (e j))
    (fun j=>(fr.d_facts (e j)).1) (fun j=>(fr.d_facts (e j)).2.1)
    (fun j=>(fr.atomD _ (e j).isLt).1) (fun j=>(fr.d_facts (e j)).2.2)

theorem d_triple_independent (hI:Fintype.card I≤21) (e:Fin 3→Fin (s.size d)) (he:Function.Injective e) :
    LinearIndependent K (fun j=>fr.drow (e j)):=by
  exact three_atom_rows_independent fr.minimal (by simp)
    (strong_pointCapacity fr.minimal.1.reverse.rotate (by simp) (by simp) (by simp) hI)
    (sharp_planeCapacity fr.minimal.1.reverse.rotate (by simp) (by simp) (by simp) hI)
    (fun j=>F.supports d (e j))
    (fun _ _ heq=>he (fr.station_inj d fr.hd _ _ heq))
    (fun j=>fr.dcol (e j)) (fun j=>fr.drow (e j))
    (fun j=>(fr.d_facts (e j)).1) (fun j=>(fr.d_facts (e j)).2.1)
    (fun j=>(fr.atomD _ (e j).isLt).1) (fun j=>(fr.d_facts (e j)).2.2)


end AnnPhysicalFrame
end M3Graph
