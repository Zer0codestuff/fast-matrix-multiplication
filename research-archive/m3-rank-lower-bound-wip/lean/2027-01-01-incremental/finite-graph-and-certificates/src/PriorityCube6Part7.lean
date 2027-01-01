import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube6_b21_W:List FastCubeEntry := []
theorem PriorityCube6_b21_cover : ∀g∈cubePriorityBlock [1, 3, 6] [[4, 6, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 3, 6] [[4, 6, 7], [4, 7, 7], [5, 5, 6], [5, 5, 7], [5, 6, 6], [5, 6, 7], [5, 7, 7], [6, 6, 7]] PriorityCube6_b21_W
  · apply graphListEq_sound;decide
  · decide
def PriorityCube6_b22_W:List FastCubeEntry := []
theorem PriorityCube6_b22_cover : ∀g∈cubePriorityBlock [1, 3, 6] [[6, 7, 7], [7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 3, 6] [[6, 7, 7], [7, 7, 7]] PriorityCube6_b22_W
  · apply graphListEq_sound;decide
  · decide
#print axioms PriorityCube6_b21_cover
#print axioms PriorityCube6_b22_cover
end M3Graph
