import CubicWeakPruned
namespace M3Graph

theorem candidate_atoms_cover_kept_broad (s:Counts) (ks R:List Nat) (p:ProfileKind)
    (W:List (CandidateAtomWitness s ks p))
    (hv:∀w∈W,w.atom.valid s .high)
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (k:Nat) (hk:k∈ks) (ha:acceptKey s k=true):k∈R:=by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hk
  have hw:(andMasks ks.length (W.map CandidateAtomWitness.value)).testBit i=true:=by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hvm
    rcases List.mem_map.mp hvm with ⟨w,hw,hv'⟩
    rw [←hv',←w.exactWord,candidateAtomWord_bit s ks i hi w.atom,he]
    exact Atom.necessary (Atom.Holds.high s _ ha) w.atom (hv w hw)
  have hh:=congrArg (fun n:Nat=>n.testBit i) hc
  simpa [hw,keepWord_bit ks _ i hi,he] using hh

theorem cubic_weak_broad_cover (A ks R:List Nat)
    (he:(cubicWeakAtA A).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks p))
    (hv:∀w∈W,w.atom.valid ns333 .high)
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicAtA A) (ha:acceptKey ns333 (g.key ns333)=true):g.key ns333∈R:=by
  have hk:g.key ns333∈ks:=by rw [←he];exact List.mem_map.mpr ⟨g,cubicAtA_subset_weak A g hg,rfl⟩
  exact candidate_atoms_cover_kept_broad ns333 ks R p W hv hc _ hk ha

end M3Graph
