import CandidateMemo
import CubicCanonList
import CubicWeakPruned
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def CubeWeak10_keys : List Nat := [132522935,132785079,133047223,133309367,133571511,133833655,134095799,57844663,58368951,57877431,58139575,58401719,58663863,57910199,58434487,95040439,96089015,20657079,57885623,58147767,58409911,58672055,57918391,58442679,20665271,20669367,20931511,20702135,95040951,95303095,96089527,96351671,20657591,20919735,57853367,58115511,58377655,58639799,57918903,58181047,58443191,58705335,20665783,20927927,20702647,20964791,39274423,39798711,20666807,20928951,20703671,20965815]
theorem CubeWeak10_keys_eq : (cubicWeakAtA [1,7,7]).map (Graph.key ns333)=CubeWeak10_keys := by decide
#print axioms CubeWeak10_keys_eq
def CubeWeak10_E : List (Nat × Nat) := [(0,0xfffffffffffff),(1,0xfffffffffffff),(2,0xfffffffffffff),(3,0x0),(4,0xfffffffffffff),(5,0xfffffffffffff),(6,0x0),(7,0xfffffffffffff),(8,0xfffffffffffff),(9,0xc0000fffffff),(10,0xfffff0000000),(11,0xf000000000000),(12,0x30c03f1038000),(13,0xc3003fe03ffff),(14,0xffffc0ffc0000),(15,0xc33fc08c06180),(16,0xfffc30ffe7e00),(17,0xfffffffffffff),(18,0xaeaaaa4281455),(19,0xfbf33ffb3d966),(20,0xfffffcfff7ff8),(21,0xf3fffffffffff),(22,0xc3fc00fc7fff),(23,0xf001807f),(24,0xf3fffffffffff),(25,0xc3fc00fc7fff),(26,0xf001807f)]
theorem CubeWeak10_Eeq : edgeMemo ns333 CubeWeak10_keys=CubeWeak10_E := by decide
#print axioms CubeWeak10_Eeq
def CubeWeak10_L : List (Slot × Nat) := [(((0,0,0),0),0xc00004281455),(((0,0,1),0),0x0),(((0,0,2),0),0x0),(((0,1,0),0),0x30c03f1038000),(((0,1,1),0),0x0),(((0,1,2),0),0x0),(((0,2,0),0),0xc33fc08c06180),(((0,2,1),0),0x0),(((0,2,2),0),0x0),(((1,0,0),0),0xfffffff),(((1,0,1),0),0x3ffff0000000),(((1,0,2),0),0xf000000000000),(((1,1,0),0),0x0),(((1,1,1),0),0x7fff),(((1,1,2),0),0xc3fc00fc0000),(((1,2,0),0),0x0),(((1,2,1),0),0x0),(((1,2,2),0),0xf001807f),(((2,0,0),0),0xfffffff),(((2,0,1),0),0x3ffff0000000),(((2,0,2),0),0xf000000000000),(((2,1,0),0),0x0),(((2,1,1),0),0x7fff),(((2,1,2),0),0xc3fc00fc0000),(((2,2,0),0),0x0),(((2,2,1),0),0x0),(((2,2,2),0),0xf001807f),(((0,0,5),0),0xa2aaaa0000000),(((0,1,5),0),0xcb3300eb05966),(((0,2,5),0),0x3cc03c73f1e78),(((1,0,5),0),0x0),(((1,1,5),0),0x0),(((1,2,5),0),0x0),(((2,0,5),0),0x0),(((2,1,5),0),0x0),(((2,2,5),0),0x0),(((5,0,0),0),0x0),(((5,0,1),0),0xc00000000000),(((5,0,2),0),0x0),(((5,1,0),0),0x0),(((5,1,1),0),0xc3003fe038000),(((5,1,2),0),0xf3c000f000000),(((5,2,0),0),0x0),(((5,2,1),0),0xfffc30ffe7e00),(((5,2,2),0),0xfffff0ffe7f80),(((0,5,0),0),0x2140a2a),(((1,5,0),0),0xffffff0000000),(((2,5,0),0),0xffffff0000000),(((0,5,1),0),0x0),(((1,5,1),0),0xfc0000fff8000),(((2,5,1),0),0xfc0000fff8000),(((0,5,2),0),0x0),(((1,5,2),0),0x3c030f027f80),(((2,5,2),0),0x3c030f027f80),(((0,5,5),1),0x555dd79cfe79f),(((0,5,5),2),0x441040a081),(((0,5,5),3),0x0),(((1,5,5),1),0x0),(((1,5,5),2),0x0),(((1,5,5),3),0x0),(((2,5,5),1),0x0),(((2,5,5),2),0x0),(((2,5,5),3),0x0),(((5,0,5),1),0x5d5555bd7ebaa),(((5,0,5),2),0x0),(((5,0,5),3),0x0),(((5,1,5),1),0x34ccff14fa699),(((5,1,5),2),0x0),(((5,1,5),3),0x0),(((5,2,5),1),0x3c30008187),(((5,2,5),2),0x0),(((5,2,5),3),0x0),(((5,5,0),1),0x0),(((5,5,0),2),0x0),(((5,5,0),3),0x0),(((5,5,1),1),0x3c000001ff),(((5,5,1),2),0x0),(((5,5,1),3),0x0),(((5,5,2),1),0xf001807f),(((5,5,2),2),0x0),(((5,5,2),3),0x0)]
theorem CubeWeak10_Leq : liveMemo ns333 CubeWeak10_keys CubeWeak10_E=CubeWeak10_L := by decide
#print axioms CubeWeak10_Leq
def CubeWeak10_R : List Nat := []
theorem CubeWeak10_word0 : candidateAtomWord ns333 CubeWeak10_keys (Atom.shape)=0x0 := by
  rw [candidateAtomWordMemo_exact ns333 CubeWeak10_keys CubeWeak10_E CubeWeak10_L CubeWeak10_Eeq CubeWeak10_Leq]
  decide
#print axioms CubeWeak10_word0
def CubeWeak10_W : List (CandidateAtomWitness ns333 CubeWeak10_keys .cubic) := [⟨(Atom.shape),0x0,by decide,CubeWeak10_word0⟩]
theorem CubeWeak10_mask : andMasks CubeWeak10_keys.length (CubeWeak10_W.map CandidateAtomWitness.value) &&& keepWord CubeWeak10_keys (fun k=>!(CubeWeak10_R.contains k))=0 := by decide
theorem CubeWeak10_cover (g : Graph) (hg:g∈cubicAtA [1,7,7]) (ha:key333 ns333 (g.key ns333)=true) : g.key ns333∈CubeWeak10_R :=
  cubic_weak_candidate_cover [1,7,7] CubeWeak10_keys CubeWeak10_R CubeWeak10_keys_eq CubeWeak10_W CubeWeak10_mask g hg ha
#print axioms CubeWeak10_cover
end M3Graph
