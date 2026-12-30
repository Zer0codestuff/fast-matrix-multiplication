import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube4_b6_W:List FastCubeEntry := []
theorem PriorityCube4_b6_cover : ∀g∈cubePriorityBlock [1, 2, 7] [[4, 5, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 7], [5, 7, 7], [7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 2, 7] [[4, 5, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 7], [5, 7, 7], [7, 7, 7]] PriorityCube4_b6_W
  · apply graphListEq_sound;decide
  · decide
#print axioms PriorityCube4_b6_cover
end M3Graph
