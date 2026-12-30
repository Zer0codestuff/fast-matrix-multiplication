import CubePreferredEarly
namespace M3Graph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def PriorityCube3_b18_W:List FastCubeEntry := []
theorem PriorityCube3_b18_cover : ∀g∈cubePriorityBlock [1, 2, 5] [[6, 7, 7], [7, 7, 7]],acceptKey ns333 (g.key ns333)=true→g.key ns333∈cubeSurvivorKeys:=by
  apply fast_cube_priority_early_cover [1, 2, 5] [[6, 7, 7], [7, 7, 7]] PriorityCube3_b18_W
  · apply graphListEq_sound;decide
  · decide
#print axioms PriorityCube3_b18_cover
end M3Graph
