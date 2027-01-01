import CubicPruned
namespace M3Graph

/-- The expensive literal shape enumeration is not needed to generate a
superset of candidates. Shape remains an independently checked atomic
necessary test; alternatively selected atoms alone may exclude an invalid
shape. The original row-pruned candidates are a subset. -/
def cubicWeakAtA (A : List Nat) : List Graph :=
  (hitRows3.flatMap fun B =>
    (rowMaskLists 3 A B).map (fun M => highGraph A B 3 (rowEdgeMask M B.length))).filter
      (degreesOK ns333)

theorem cubicAtA_subset_weak (A : List Nat) (g : Graph) (h:g∈cubicAtA A) :
    g∈cubicWeakAtA A := by
  rcases List.mem_filter.mp h with ⟨hg,hp⟩
  simp only [Bool.and_eq_true] at hp
  exact List.mem_filter.mpr ⟨hg,hp.1⟩

theorem cubic_weak_candidate_cover (A ks R : List Nat)
    (he:(cubicWeakAtA A).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks .cubic))
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&&
      keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicAtA A) (ha:key333 ns333 (g.key ns333)=true) :
    g.key ns333∈R := by
  have hk:g.key ns333∈ks := by
    rw [←he]
    exact List.mem_map.mpr ⟨g,cubicAtA_subset_weak A g hg,rfl⟩
  exact candidate_atoms_cover_kept ns333 ks R .cubic W hc _ hk (Atom.Holds.cubic ns333 _ ha)

end M3Graph
