import Atoms
import CandidateWords
import HighPruned
namespace M3Graph

def candidateAtomWord (s : Counts) (ks : List Nat) (a : Atom) : Nat :=
  let o := Ops.packed ks.length
  a.value o s (edgeVal o s (candidateInput ks))

theorem candidateAtomWord_bit (s : Counts) (ks : List Nat) (i : Nat)
    (hi:i<ks.length) (a : Atom) :
    (candidateAtomWord s ks a).testBit i =
      a.value Ops.bool s (edgeVal Ops.bool s ks[i].testBit) := by
  unfold candidateAtomWord
  rw [Atom.map_value (Ops.packedHom _ _ hi)]
  congr 1
  funext a k b j
  unfold edgeVal
  cases edgeIndex s a k b j <;>
    simp [Ops.packed,Ops.bool,candidateInput,packed_bools_bit,List.getElem?_eq_getElem hi]

structure CandidateAtomWitness (s : Counts) (ks : List Nat) (p : ProfileKind) where
  atom : Atom
  value : Nat
  valid : atom.valid s p
  exactWord : candidateAtomWord s ks atom=value

theorem candidate_atoms_none (s : Counts) (ks : List Nat) (p : ProfileKind)
    (W : List (CandidateAtomWitness s ks p))
    (hc : andMasks ks.length (W.map CandidateAtomWitness.value)=0)
    (k : Nat) (hk:k∈ks)
    (ha : Atom.Holds s (edgeVal Ops.bool s k.testBit) p) : False := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
  have hw : (andMasks ks.length (W.map CandidateAtomWitness.value)).testBit i=true := by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_map.mp hv with ⟨w,hw,hv⟩
    rw [← hv,← w.exactWord,candidateAtomWord_bit s ks i hi w.atom,he]
    exact Atom.necessary ha w.atom w.valid
  simp [hc] at hw

theorem high_candidate_atoms_cover (s : Counts) (A : List Nat) (ks : List Nat)
    (he : (highAtAPruned s A).map (Graph.key s)=ks)
    (W : List (CandidateAtomWitness s ks .high))
    (hc : andMasks ks.length (W.map CandidateAtomWitness.value)=0)
    (g : Graph) (hg:g∈highAtAPruned s A) : acceptKey s (g.key s)=false := by
  by_cases h : acceptKey s (g.key s)=true
  · exfalso
    have hk : g.key s∈ks := by rw [←he]; exact List.mem_map.mpr ⟨g,hg,rfl⟩
    exact candidate_atoms_none s ks .high W hc (g.key s) hk (Atom.Holds.high s _ h)
  · simpa using h

end M3Graph
