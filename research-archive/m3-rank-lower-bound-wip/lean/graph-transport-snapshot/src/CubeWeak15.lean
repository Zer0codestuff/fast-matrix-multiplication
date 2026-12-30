import CandidateMemo
import CubicCanonList
import CubicWeakPruned
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def CubeWeak15_keys : List Nat := [132522943,132785087,133047231,133309375,133571519,133833663,134095807,57844671,58368959,57877439,58139583,57885631,58147775,58409919,58672063,20665279,57853375,58115519,58377663,58639807,20665791,20666815,20928959]
theorem CubeWeak15_keys_eq : (cubicWeakAtA [3,7,7]).map (Graph.key ns333)=CubeWeak15_keys := by decide
#print axioms CubeWeak15_keys_eq
def CubeWeak15_E : List (Nat × Nat) := [(0,0x7fffff),(1,0x7fffff),(2,0x7fffff),(3,0x7fffff),(4,0x7fffff),(5,0x7fffff),(6,0x0),(7,0x7fffff),(8,0x7fffff),(9,0xffff),(10,0x1f0000),(11,0x600000),(12,0x708000),(13,0x7ff),(14,0x7ff800),(15,0xf0180),(16,0x70fe00),(17,0x7fffff),(18,0x4a5455),(19,0x7ce166),(20,0x7ffff8),(21,0x7fffff),(22,0xf7fff),(23,0x7f),(24,0x7fffff),(25,0xf7fff),(26,0x7f)]
theorem CubeWeak15_Eeq : edgeMemo ns333 CubeWeak15_keys=CubeWeak15_E := by decide
#print axioms CubeWeak15_Eeq
def CubeWeak15_L : List (Slot × Nat) := [(((0,0,0),0),0x5455),(((0,0,1),0),0xa0000),(((0,0,2),0),0x0),(((0,1,0),0),0x708000),(((0,1,1),0),0x166),(((0,1,2),0),0x0),(((0,2,0),0),0xf0180),(((0,2,1),0),0x70fe00),(((0,2,2),0),0x0),(((1,0,0),0),0xffff),(((1,0,1),0),0x1f0000),(((1,0,2),0),0x600000),(((1,1,0),0),0x0),(((1,1,1),0),0x7ff),(((1,1,2),0),0xf7800),(((1,2,0),0),0x0),(((1,2,1),0),0x0),(((1,2,2),0),0x7f),(((2,0,0),0),0xffff),(((2,0,1),0),0x1f0000),(((2,0,2),0),0x600000),(((2,1,0),0),0x0),(((2,1,1),0),0x7ff),(((2,1,2),0),0xf7800),(((2,2,0),0),0x0),(((2,2,1),0),0x0),(((2,2,2),0),0x7f),(((0,0,5),0),0x400000),(((0,1,5),0),0xc6000),(((0,2,5),0),0x78),(((1,0,5),0),0x0),(((1,1,5),0),0x0),(((1,2,5),0),0x0),(((2,0,5),0),0x0),(((2,1,5),0),0x0),(((2,2,5),0),0x0),(((5,0,0),0),0x0),(((5,0,1),0),0x0),(((5,0,2),0),0x0),(((5,1,0),0),0x0),(((5,1,1),0),0x0),(((5,1,2),0),0x708000),(((5,2,0),0),0x0),(((5,2,1),0),0x0),(((5,2,2),0),0x7fff80),(((0,5,0),0),0x2a2a),(((1,5,0),0),0x7f0000),(((2,5,0),0),0x7f0000),(((0,5,1),0),0x50099),(((1,5,1),0),0x60f800),(((2,5,1),0),0x60f800),(((0,5,2),0),0x0),(((1,5,2),0),0x108780),(((2,5,2),0),0x108780),(((0,5,5),1),0x339f87),(((0,5,5),2),0x0),(((0,5,5),3),0x0),(((1,5,5),1),0x0),(((1,5,5),2),0x0),(((1,5,5),3),0x0),(((2,5,5),1),0x0),(((2,5,5),2),0x0),(((2,5,5),3),0x0),(((5,0,5),1),0x35abaa),(((5,0,5),2),0x0),(((5,0,5),3),0x0),(((5,1,5),1),0x739e99),(((5,1,5),2),0x0),(((5,1,5),3),0x0),(((5,2,5),1),0x7fff87),(((5,2,5),2),0x0),(((5,2,5),3),0x0),(((5,5,0),1),0x0),(((5,5,0),2),0x0),(((5,5,0),3),0x0),(((5,5,1),1),0x0),(((5,5,1),2),0x0),(((5,5,1),3),0x0),(((5,5,2),1),0x7f),(((5,5,2),2),0x0),(((5,5,2),3),0x0)]
theorem CubeWeak15_Leq : liveMemo ns333 CubeWeak15_keys CubeWeak15_E=CubeWeak15_L := by decide
#print axioms CubeWeak15_Leq
def CubeWeak15_R : List Nat := []
theorem CubeWeak15_word0 : candidateAtomWord ns333 CubeWeak15_keys (Atom.shape)=0x0 := by
  rw [candidateAtomWordMemo_exact ns333 CubeWeak15_keys CubeWeak15_E CubeWeak15_L CubeWeak15_Eeq CubeWeak15_Leq]
  decide
#print axioms CubeWeak15_word0
def CubeWeak15_W : List (CandidateAtomWitness ns333 CubeWeak15_keys .cubic) := [⟨(Atom.shape),0x0,by decide,CubeWeak15_word0⟩]
theorem CubeWeak15_mask : andMasks CubeWeak15_keys.length (CubeWeak15_W.map CandidateAtomWitness.value) &&& keepWord CubeWeak15_keys (fun k=>!(CubeWeak15_R.contains k))=0 := by decide
theorem CubeWeak15_cover (g : Graph) (hg:g∈cubicAtA [3,7,7]) (ha:key333 ns333 (g.key ns333)=true) : g.key ns333∈CubeWeak15_R :=
  cubic_weak_candidate_cover [3,7,7] CubeWeak15_keys CubeWeak15_R CubeWeak15_keys_eq CubeWeak15_W CubeWeak15_mask g hg ha
#print axioms CubeWeak15_cover
end M3Graph
