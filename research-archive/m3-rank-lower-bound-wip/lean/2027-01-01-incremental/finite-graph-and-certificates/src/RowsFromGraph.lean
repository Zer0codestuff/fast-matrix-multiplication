import Encoding
import SortIndices
namespace M3Graph

def rowMasksFromGraph (s : Counts) (g : Graph) (a b : Nat) : List Nat :=
  (vertices s a).map fun i =>
    packBools ((vertices s b).map fun j=>g.edge s a i b j)

theorem rowMasks_length (s : Counts) (g : Graph) (a b : Nat) :
    (rowMasksFromGraph s g a b).length=s.size a := by simp [rowMasksFromGraph,vertices]

theorem rowMasks_bit (s : Counts) (g : Graph) (a b i j : Nat)
    (hi:i<s.size a) (hj:j<s.size b) :
    (rowAt (rowMasksFromGraph s g a b) i).testBit j=g.edge s a i b j := by
  unfold rowAt rowMasksFromGraph vertices
  simp [List.getElem?_range hi,packed_bools_bit,List.getElem?_range hj]

theorem rowMasks_bound (s : Counts) (g : Graph) (a b i : Nat)
    (hi:i<s.size a) : rowAt (rowMasksFromGraph s g a b) i < 2^(s.size b) := by
  unfold rowAt rowMasksFromGraph vertices
  simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  have h := packBools_bound ((List.range (s.size b)).map fun j => g.edge s a i b j)
  simpa using h

def permBank (ps : List Nat × List Nat × List Nat) (a : Nat) : List Nat :=
  if a=0 then ps.1 else if a=1 then ps.2.1 else ps.2.2

theorem permBank_sound (s : Counts) (ps : List Nat × List Nat × List Nat)
    (hps:ps∈permutations s) (a : Nat) (ha:a<3) :
    (permBank ps a).Perm (List.range (s.size a)) := by
  have hh := permutations_sound s ps hps
  have h : a=0∨a=1∨a=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem permAxis_identity (a : Nat) (ha:a<3) :
    permAxis [0,1,2] a=a := by
  unfold permAxis
  change ((List.range 3)[a]?).getD 0=a
  simp [List.getElem?_range ha]

theorem rowAt_eq_getElem (L : List Nat) (i : Nat) (hi:i<L.length) :
    rowAt L i=L[i] := by simp [rowAt,List.getElem?_eq_getElem hi]

theorem rowMasks_relabel (s : Counts) (g : Graph)
    (ps : List Nat × List Nat × List Nat) (hps : ps∈permutations s)
    (a b : Nat) (ha:a<3) (hb:b<3) :
    rowMasksFromGraph s (g.relabel s [0,1,2] ps) a b =
      (permBank ps a).map (fun i=>permMask (rowAt (rowMasksFromGraph s g a b) i) (permBank ps b)) := by
  have hPa := permBank_sound s ps hps a ha
  have hPb := permBank_sound s ps hps b hb
  have hla : (permBank ps a).length=s.size a := by simpa using hPa.length_eq
  have hlb : (permBank ps b).length=s.size b := by simpa using hPb.length_eq
  apply List.ext_getElem
  · simp [rowMasks_length,hla]
  · intro i hi h'i
    have hi' : i<s.size a := by simpa [rowMasks_length] using hi
    have hip : i<(permBank ps a).length := by omega
    have hpi : (permBank ps a)[i]<s.size a := by
      exact List.mem_range.mp (hPa.mem_iff.mp (List.getElem_mem hip))
    rw [← rowAt_eq_getElem _ i hi,List.getElem_map]
    apply Nat.eq_of_testBit_eq
    intro j
    change (rowAt (rowMasksFromGraph s (g.relabel s [0,1,2] ps) a b) i).testBit j =
      (permMask (rowAt (rowMasksFromGraph s g a b) (permBank ps a)[i]) (permBank ps b)).testBit j
    by_cases hj:j<s.size b
    · have hjp:j<(permBank ps b).length := by omega
      have hpj : (permBank ps b)[j]<s.size b := by
        exact List.mem_range.mp (hPb.mem_iff.mp (List.getElem_mem hjp))
      rw [rowMasks_bit _ _ _ _ _ _ hi' hj,permMask_bit _ _ _ hjp,
        rowMasks_bit _ _ _ _ _ _ hpi hpj,
        Graph.relabel_edge s g [0,1,2] ps a i b j ha hb hi' hj,
        permAxis_identity a ha,permAxis_identity b hb]
      unfold permAt
      change g.edge s a ((permBank ps a)[i]?.getD absent) b ((permBank ps b)[j]?.getD absent)=_
      simp [List.getElem?_eq_getElem hip,List.getElem?_eq_getElem hjp]
    · have h1 := rowMasks_bound s (g.relabel s [0,1,2] ps) a b i hi'
      have h2 : permMask (rowAt (rowMasksFromGraph s g a b) (permBank ps a)[i]) (permBank ps b) < 2^(s.size b) := by
        unfold permMask
        simpa [hlb] using packBools_bound ((permBank ps b).map
          (fun k => (rowAt (rowMasksFromGraph s g a b) (permBank ps a)[i]).testBit k))
      have hh : 2^(s.size b) ≤ 2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (h1.trans_le hh),Nat.testBit_lt_two_pow (h2.trans_le hh)]

end M3Graph
