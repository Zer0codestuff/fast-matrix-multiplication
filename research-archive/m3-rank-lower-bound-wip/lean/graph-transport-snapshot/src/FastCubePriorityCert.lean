import FastCubeCert
import CubePriorityNormalize
namespace M3Graph

theorem fast_cube_priority_block_cover (A:List Nat) (Bs:List (List Nat)) (W:List FastCubeEntry)
    (he:W.map FastCubeEntry.graph=cubePriorityBlock A Bs) (hc:W.all FastCubeEntry.check=true):
    ∀g∈cubePriorityBlock A Bs,acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  intro g hg ha
  rw [←he] at hg
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hg
  exact p.cover (List.all_eq_true.mp hc p hp) ha

end M3Graph
#print axioms M3Graph.fast_cube_priority_block_cover
