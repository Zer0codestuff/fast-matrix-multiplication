import PairMatching
namespace M3Graph

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}

theorem forcedEdge_true (F:StationFamilies I s):Signal.forcedEdge Ops.bool s (keyEdges s F.graph)=true:=by
  unfold Signal.forcedEdge
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro ab hab
  obtain ⟨ha,hb,hab'⟩:=(mem_orient_iff ab.1 ab.2).mp hab
  let c:=3-ab.1-ab.2
  have hc:c<3:=by dsimp [c];omega
  have hac:ab.1≠c:=by dsimp [c];omega
  have hbc:ab.2≠c:=by dsimp [c];omega
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro i hi
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro j hj
  have hi':i<s.size ab.1:=List.mem_range.mp hi
  have hj':j<s.size ab.2:=List.mem_range.mp hj
  change (!(Ops.bool.exactly 3 (vertices s c) _ && Ops.bool.exactly 1 (vertices s c) _) || keyEdges s F.graph ab.1 i ab.2 j)=true
  rw [Ops.exactly_bool,Ops.exactly_bool]
  have he1:((vertices s c).filter (keyEdges s F.graph ab.1 i c)).length=
      ((vertices s c).filter (supportHit F.supports ab.1 i c)).length:=by
    congr 1; apply List.filter_congr; intro v hv; unfold keyEdges
    rw [keyEdge_eq s F.graph F.graph_bounded ab.1 i c v ha hc hi' (List.mem_range.mp hv),F.graph_edge _ _ _ _ ha hc hac hi' (List.mem_range.mp hv)]
  have he2:((vertices s c).filter (fun v=> keyEdges s F.graph ab.1 i c v && keyEdges s F.graph ab.2 j c v)).length=
      ((vertices s c).filter (fun v=>supportHit F.supports ab.1 i c v && supportHit F.supports ab.2 j c v)).length:=by
    congr 1; apply List.filter_congr;intro v hv;unfold keyEdges
    rw [keyEdge_eq s F.graph F.graph_bounded ab.1 i c v ha hc hi' (List.mem_range.mp hv),F.graph_edge _ _ _ _ ha hc hac hi' (List.mem_range.mp hv),
      keyEdge_eq s F.graph F.graph_bounded ab.2 j c v hb hc hj' (List.mem_range.mp hv),F.graph_edge _ _ _ _ hb hc hbc hj' (List.mem_range.mp hv)]
  change (!(decide (((vertices s c).filter (keyEdges s F.graph ab.1 i c)).length=3) && decide (((vertices s c).filter (fun v=>keyEdges s F.graph ab.1 i c v && keyEdges s F.graph ab.2 j c v)).length=1)) || keyEdges s F.graph ab.1 i ab.2 j)=true
  rw [he1,he2]
  by_cases h1:((vertices s c).filter (supportHit F.supports ab.1 i c)).length=3 <;>
    by_cases h2:((vertices s c).filter (fun v=>supportHit F.supports ab.1 i c v && supportHit F.supports ab.2 j c v)).length=1
  all_goals try simp [h1,h2]
  have hh:=F.fullForce ab.1 ab.2 c i j ha hb hc hab' hac hbc hi' hj' h2 (Or.inl h1)
  unfold keyEdges
  rw [keyEdge_eq s F.graph F.graph_bounded ab.1 i ab.2 j ha hb hi' hj',F.graph_edge _ _ _ _ ha hb hab' hi' hj']
  exact hh

end StationFamilies

namespace Atom

def light (a:Atom):Bool:=match a with
  | .outer | .excess | .outer333 | .rect333 => false
  | _=>true

theorem necessary_light {s:Counts} {e:EdgeVal Bool} {p:ProfileKind}
    (h:Signal.accept Ops.bool s e=true) (hm:Signal.matchOK Ops.bool s e=true) (hf:Signal.forcedEdge Ops.bool s e=true)
    (a:Atom) (hv:a.valid s p) (hl:a.light=true):a.value Ops.bool s e=true:=by
  cases a with
  | shape=>exact necessary (Holds.high s e h) .shape hv
  | axis k d=>exact necessary (Holds.high s e h) (.axis k d) hv
  | plane a c j=>exact necessary (Holds.high s e h) (.plane a c j) hv
  | double8 a c j k=>exact necessary (Holds.high s e h) (.double8 a c j k) hv
  | matchOK=>exact hm
  | forced=>exact hf
  | outer=>simp [light] at hl
  | excess=>simp [light] at hl
  | outer333=>simp [light] at hl
  | rect333=>simp [light] at hl
end Atom

theorem atom_certificate_light (s:Counts) (ab:Nat) (p:ProfileKind) (W:List (AtomWitness s ab p)) (ks:List Nat)
    (hl:∀w∈W,w.atom.light=true)
    (hc:andMasks (2^suffixBits s) (W.map AtomWitness.value) &&& (BExp.full (2^suffixBits s) ^^^ keyMask (sliceKeys s ab ks))=0)
    (g:Graph) (hb:g.bounded s=true) (hab:g.ab=ab)
    (ha:acceptKey s (g.key s)=true) (hm:Signal.matchOK Ops.bool s (keyEdges s g)=true)
    (hf:Signal.forcedEdge Ops.bool s (keyEdges s g)=true):g.key s∈ks:=by
  obtain ⟨i,hi,he⟩:=key_split s g hb
  rw [hab] at he
  have hw:(andMasks (2^suffixBits s) (W.map AtomWitness.value)).testBit i=true:=by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_map.mp hv with ⟨w,hw,hv⟩
    rw [←hv,←w.exactWord,atomWord_bit s ab i hi w.atom,←he]
    exact Atom.necessary_light ha hm hf w.atom w.valid (hl w hw)
  have hh:=congrArg (fun n:Nat=>n.testBit i) hc
  simp [hw,BExp.full,hi,keyMask_bit] at hh
  rw [he]
  exact sliceKeys_mem _ _ _ _ hh
end M3Graph
