import LightAtoms
import CubicWeakBlocks
namespace M3Graph

theorem candidate_atoms_cover_kept_light (s:Counts) (ks R:List Nat) (p:ProfileKind)
    (W:List (CandidateAtomWitness s ks p))
    (hv:∀w∈W,w.atom.light=true)
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (k:Nat) (hk:k∈ks) (ha:acceptKey s k=true)
    (hm:Signal.matchOK Ops.bool s (edgeVal Ops.bool s k.testBit)=true)
    (hf:Signal.forcedEdge Ops.bool s (edgeVal Ops.bool s k.testBit)=true):k∈R:=by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hk
  have hw:(andMasks ks.length (W.map CandidateAtomWitness.value)).testBit i=true:=by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hvm
    rcases List.mem_map.mp hvm with ⟨w,hw,hv'⟩
    rw [←hv',←w.exactWord,candidateAtomWord_bit s ks i hi w.atom,he]
    exact Atom.necessary_light ha hm hf w.atom w.valid (hv w hw)
  have hh:=congrArg (fun n:Nat=>n.testBit i) hc
  simpa [hw,keepWord_bit ks _ i hi,he] using hh

theorem cubic_weak_light_cover (A ks R:List Nat)
    (he:(cubicWeakAtA A).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks .cubic))
    (hv:∀w∈W,w.atom.light=true)
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicAtA A) (ha:acceptKey ns333 (g.key ns333)=true)
    (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true):g.key ns333∈R:=by
  have hk:g.key ns333∈ks:=by rw [←he];exact List.mem_map.mpr ⟨g,cubicAtA_subset_weak A g hg,rfl⟩
  exact candidate_atoms_cover_kept_light ns333 ks R .cubic W hv hc _ hk ha hm hf

theorem cubic_block_light_cover (A:List Nat) (Bs:List (List Nat)) (ks R:List Nat)
    (he:(cubicWeakBlock A Bs).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks .cubic))
    (hv:∀w∈W,w.atom.light=true)
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&& keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicWeakBlock A Bs) (ha:acceptKey ns333 (g.key ns333)=true)
    (hm:Signal.matchOK Ops.bool ns333 (keyEdges ns333 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns333 (keyEdges ns333 g)=true):g.key ns333∈R:=by
  have hk:g.key ns333∈ks:=by rw [←he];exact List.mem_map.mpr ⟨g,hg,rfl⟩
  exact candidate_atoms_cover_kept_light ns333 ks R .cubic W hv hc _ hk ha hm hf
#print axioms cubic_weak_light_cover
#print axioms cubic_block_light_cover
end M3Graph
