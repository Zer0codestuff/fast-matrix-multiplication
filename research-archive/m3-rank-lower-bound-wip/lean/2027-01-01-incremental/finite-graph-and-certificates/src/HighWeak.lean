import CandidateMemo
import HighCanonLists
namespace M3Graph

def highWeakAtA (s:Counts) (A:List Nat):List Graph :=
  ((hitRows s.b s.c).flatMap fun B=>
    (rowMaskLists s.c A B).map (fun M=>highGraph A B s.c (rowEdgeMask M B.length))).filter (degreesOK s)

theorem highAtAPruned_subset_weak (s:Counts) (A:List Nat) (g:Graph)
    (h:g∈highAtAPruned s A):g∈highWeakAtA s A := by
  rcases List.mem_filter.mp h with ⟨hg,hp⟩
  simp only [Bool.and_eq_true] at hp
  exact List.mem_filter.mpr ⟨hg,hp.1⟩

theorem high_weak_atoms_cover (s:Counts) (A ks:List Nat)
    (he:(highWeakAtA s A).map (Graph.key s)=ks)
    (W:List (CandidateAtomWitness s ks .high))
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value)=0)
    (g:Graph) (hg:g∈highAtAPruned s A):acceptKey s (g.key s)=false := by
  by_cases h:acceptKey s (g.key s)=true
  · have hk:g.key s∈ks := by rw [←he]; exact List.mem_map.mpr ⟨g,highAtAPruned_subset_weak s A g hg,rfl⟩
    exact False.elim (candidate_atoms_none s ks .high W hc _ hk (Atom.Holds.high s _ h))
  · simpa using h

end M3Graph
