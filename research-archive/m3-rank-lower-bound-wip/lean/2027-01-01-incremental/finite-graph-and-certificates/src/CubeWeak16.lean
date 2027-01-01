import CandidateMemo
import CubicCanonList
import CubicWeakPruned
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def CubeWeak16_keys : List Nat := [134095871]
theorem CubeWeak16_keys_eq : (cubicWeakAtA [7,7,7]).map (Graph.key ns333)=CubeWeak16_keys := by decide
#print axioms CubeWeak16_keys_eq
def CubeWeak16_E : List (Nat × Nat) := [(0,0x1),(1,0x1),(2,0x1),(3,0x1),(4,0x1),(5,0x1),(6,0x1),(7,0x1),(8,0x1),(9,0x1),(10,0x0),(11,0x0),(12,0x0),(13,0x1),(14,0x0),(15,0x0),(16,0x0),(17,0x1),(18,0x1),(19,0x1),(20,0x1),(21,0x1),(22,0x1),(23,0x1),(24,0x1),(25,0x1),(26,0x1)]
theorem CubeWeak16_Eeq : edgeMemo ns333 CubeWeak16_keys=CubeWeak16_E := by decide
#print axioms CubeWeak16_Eeq
def CubeWeak16_L : List (Slot × Nat) := [(((0,0,0),0),0x1),(((0,0,1),0),0x0),(((0,0,2),0),0x0),(((0,1,0),0),0x0),(((0,1,1),0),0x1),(((0,1,2),0),0x0),(((0,2,0),0),0x0),(((0,2,1),0),0x0),(((0,2,2),0),0x1),(((1,0,0),0),0x1),(((1,0,1),0),0x0),(((1,0,2),0),0x0),(((1,1,0),0),0x0),(((1,1,1),0),0x1),(((1,1,2),0),0x0),(((1,2,0),0),0x0),(((1,2,1),0),0x0),(((1,2,2),0),0x1),(((2,0,0),0),0x1),(((2,0,1),0),0x0),(((2,0,2),0),0x0),(((2,1,0),0),0x0),(((2,1,1),0),0x1),(((2,1,2),0),0x0),(((2,2,0),0),0x0),(((2,2,1),0),0x0),(((2,2,2),0),0x1),(((0,0,5),0),0x0),(((0,1,5),0),0x0),(((0,2,5),0),0x0),(((1,0,5),0),0x0),(((1,1,5),0),0x0),(((1,2,5),0),0x0),(((2,0,5),0),0x0),(((2,1,5),0),0x0),(((2,2,5),0),0x0),(((5,0,0),0),0x0),(((5,0,1),0),0x0),(((5,0,2),0),0x0),(((5,1,0),0),0x0),(((5,1,1),0),0x0),(((5,1,2),0),0x0),(((5,2,0),0),0x0),(((5,2,1),0),0x0),(((5,2,2),0),0x0),(((0,5,0),0),0x0),(((1,5,0),0),0x0),(((2,5,0),0),0x0),(((0,5,1),0),0x0),(((1,5,1),0),0x0),(((2,5,1),0),0x0),(((0,5,2),0),0x0),(((1,5,2),0),0x0),(((2,5,2),0),0x0),(((0,5,5),1),0x0),(((0,5,5),2),0x0),(((0,5,5),3),0x0),(((1,5,5),1),0x0),(((1,5,5),2),0x0),(((1,5,5),3),0x0),(((2,5,5),1),0x0),(((2,5,5),2),0x0),(((2,5,5),3),0x0),(((5,0,5),1),0x0),(((5,0,5),2),0x0),(((5,0,5),3),0x0),(((5,1,5),1),0x0),(((5,1,5),2),0x0),(((5,1,5),3),0x0),(((5,2,5),1),0x0),(((5,2,5),2),0x0),(((5,2,5),3),0x0),(((5,5,0),1),0x0),(((5,5,0),2),0x0),(((5,5,0),3),0x0),(((5,5,1),1),0x0),(((5,5,1),2),0x0),(((5,5,1),3),0x0),(((5,5,2),1),0x0),(((5,5,2),2),0x0),(((5,5,2),3),0x0)]
theorem CubeWeak16_Leq : liveMemo ns333 CubeWeak16_keys CubeWeak16_E=CubeWeak16_L := by decide
#print axioms CubeWeak16_Leq
def CubeWeak16_R : List Nat := []
theorem CubeWeak16_word0 : candidateAtomWord ns333 CubeWeak16_keys (Atom.shape)=0x0 := by
  rw [candidateAtomWordMemo_exact ns333 CubeWeak16_keys CubeWeak16_E CubeWeak16_L CubeWeak16_Eeq CubeWeak16_Leq]
  decide
#print axioms CubeWeak16_word0
def CubeWeak16_W : List (CandidateAtomWitness ns333 CubeWeak16_keys .cubic) := [⟨(Atom.shape),0x0,by decide,CubeWeak16_word0⟩]
theorem CubeWeak16_mask : andMasks CubeWeak16_keys.length (CubeWeak16_W.map CandidateAtomWitness.value) &&& keepWord CubeWeak16_keys (fun k=>!(CubeWeak16_R.contains k))=0 := by decide
theorem CubeWeak16_cover (g : Graph) (hg:g∈cubicAtA [7,7,7]) (ha:key333 ns333 (g.key ns333)=true) : g.key ns333∈CubeWeak16_R :=
  cubic_weak_candidate_cover [7,7,7] CubeWeak16_keys CubeWeak16_R CubeWeak16_keys_eq CubeWeak16_W CubeWeak16_mask g hg ha
#print axioms CubeWeak16_cover
end M3Graph
