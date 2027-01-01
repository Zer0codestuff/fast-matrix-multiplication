import BFastGraphEngine
import GraphForcedTransfer
import HighActiveRows
namespace M3Graph

def highForcedWeakBlock (s:Counts) (A:List Nat) (Bs:List (List Nat)):List Graph:=
  (highWeakBlock s A Bs).filter (fun g=>g.forcedEdge s)

theorem fast_forced_block_cover (s:Counts) (A:List Nat) (Bs:List (List Nat)) (W:List FastAtomEntry)
    (he:W.map FastAtomEntry.g=highForcedWeakBlock s A Bs) (hc:W.all (FastAtomEntry.check s)=true):
    ∀g∈highForcedWeakBlock s A Bs,acceptKey s (g.key s)=false:=by
  intro g hg
  rw [←he] at hg
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hg
  exact FastAtomEntry.rejected s p (List.all_eq_true.mp hc p hp)
end M3Graph
#print axioms M3Graph.fast_forced_block_cover
