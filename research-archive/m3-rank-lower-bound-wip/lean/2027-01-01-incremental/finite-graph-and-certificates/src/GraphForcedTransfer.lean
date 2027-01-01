import LightAtoms
namespace M3Graph
theorem graph_forced_ofSignal (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hf:Signal.forcedEdge Ops.bool s (keyEdges s g)=true):g.forcedEdge s=true:=by
  unfold Signal.forcedEdge at hf
  rw [Ops.all_bool] at hf
  unfold Graph.forcedEdge
  apply List.all_eq_true.mpr
  intro ab hab
  obtain ⟨ha,hb',hn⟩:=(mem_orient_iff ab.1 ab.2).mp hab
  let c:=3-ab.1-ab.2
  have hc:c<3:=by dsimp [c];omega
  have hac:ab.1≠c:=by dsimp [c];omega
  have hbc:ab.2≠c:=by dsimp [c];omega
  have hh:=List.all_eq_true.mp hf ab hab
  rw [Ops.all_bool] at hh
  apply List.all_eq_true.mpr
  intro i hi
  have hh':=List.all_eq_true.mp hh i hi
  rw [Ops.all_bool] at hh'
  apply List.all_eq_true.mpr
  intro j hj
  have hq:=List.all_eq_true.mp hh' j hj
  change (Ops.bool.implies (Ops.bool.and (Ops.bool.exactly 3 (vertices s c) (keyEdges s g ab.1 i c))
      (Ops.bool.exactly 1 (vertices s c) (fun k=>Ops.bool.and (keyEdges s g ab.1 i c k) (keyEdges s g ab.2 j c k))))
      (keyEdges s g ab.1 i ab.2 j))=true at hq
  rw [Ops.exactly_bool,Ops.exactly_bool] at hq
  have hi':i<s.size ab.1:=List.mem_range.mp hi
  have hj':j<s.size ab.2:=List.mem_range.mp hj
  have he (k:Nat) (hk:k∈vertices s c):keyEdges s g ab.1 i c k=g.edge s ab.1 i c k:=
    keyEdge_eq s g hb ab.1 i c k ha hc hi' (List.mem_range.mp hk)
  have he' (k:Nat) (hk:k∈vertices s c):keyEdges s g ab.2 j c k=g.edge s ab.2 j c k:=
    keyEdge_eq s g hb ab.2 j c k hb' hc hj' (List.mem_range.mp hk)
  have h1:((vertices s c).filter (keyEdges s g ab.1 i c))=(vertices s c).filter (g.edge s ab.1 i c):=List.filter_congr he
  have h2:((vertices s c).filter fun k=>Ops.bool.and (keyEdges s g ab.1 i c k) (keyEdges s g ab.2 j c k))=
      (((vertices s c).filter (g.edge s ab.1 i c)).filter (g.edge s ab.2 j c)):=by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k hk
    rw [show Ops.bool.and (keyEdges s g ab.1 i c k) (keyEdges s g ab.2 j c k)=(keyEdges s g ab.1 i c k && keyEdges s g ab.2 j c k) from rfl,he k hk,he' k hk]
    exact Bool.and_comm _ _
  rw [h1,h2] at hq
  change (!(decide (((vertices s c).filter (g.edge s ab.1 i c)).length=3) && decide ((((vertices s c).filter (g.edge s ab.1 i c)).filter (g.edge s ab.2 j c)).length=1)) || keyEdges s g ab.1 i ab.2 j)=true at hq
  rw [show keyEdges s g ab.1 i ab.2 j=g.edge s ab.1 i ab.2 j from keyEdge_eq s g hb ab.1 i ab.2 j ha hb' hi' hj'] at hq
  change (!((((vertices s c).filter (g.edge s ab.1 i c)).length==3) &&
      ((((vertices s c).filter (g.edge s ab.1 i c)).filter (g.edge s ab.2 j c)).length==1)) || g.edge s ab.1 i ab.2 j)=true
  by_cases h3:((vertices s c).filter (g.edge s ab.1 i c)).length=3 <;>
    by_cases h4:(((vertices s c).filter (g.edge s ab.1 i c)).filter (g.edge s ab.2 j c)).length=1 <;>
    simp [h3,h4] at hq ⊢
  all_goals exact hq

end M3Graph
#print axioms M3Graph.graph_forced_ofSignal
