import CubicPruned
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem cubicOrbit0 : 25159991 ∈ orbitKeys ns333 old333 := by
  apply List.mem_flatMap.mpr
  refine ⟨(Graph.mk 95 473 500),by decide,?_⟩
  apply List.mem_map.mpr
  refine ⟨(Graph.mk 95 473 500).relabel ns333 [0,1,2] ([0,1,2],[0,1,2],[2,1,0]),?_,by decide⟩
  apply List.mem_flatMap.mpr
  refine ⟨[0,1,2],by decide,?_⟩
  exact List.mem_map.mpr ⟨([0,1,2],[0,1,2],[2,1,0]),by decide,rfl⟩
theorem cubicOrbit1 : 62609323 ∈ orbitKeys ns333 old333 := by
  apply List.mem_flatMap.mpr
  refine ⟨(Graph.mk 238 238 238),by decide,?_⟩
  apply List.mem_map.mpr
  refine ⟨(Graph.mk 238 238 238).relabel ns333 [0,1,2] ([0,1,2],[0,1,2],[2,1,0]),?_,by decide⟩
  apply List.mem_flatMap.mpr
  refine ⟨[0,1,2],by decide,?_⟩
  exact List.mem_map.mpr ⟨([0,1,2],[0,1,2],[2,1,0]),by decide,rfl⟩
#print axioms cubicOrbit0
#print axioms cubicOrbit1
end M3Graph
