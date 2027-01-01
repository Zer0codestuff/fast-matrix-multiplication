import Kernel233Combined
import LightAtoms
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
namespace M3Graph
theorem cover233_light_0 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=0)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_0_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 0 .low Atomic233_0_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_0_mask g hb hab ha hm hf)
theorem cover233_light_1 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=1)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_1_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 1 .low Atomic233_1_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_1_mask g hb hab ha hm hf)
theorem cover233_light_3 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=3)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_3_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 3 .low Atomic233_3_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_3_mask g hb hab ha hm hf)
theorem cover233_light_7 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=7)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_7_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 7 .low Atomic233_7_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_7_mask g hb hab ha hm hf)
theorem cover233_light_9 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=9)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_9_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 9 .low Atomic233_9_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_9_mask g hb hab ha hm hf)
theorem cover233_light_10 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=10)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_10_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 10 .low Atomic233_10_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_10_mask g hb hab ha hm hf)
theorem cover233_light_11 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=11)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_11_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 11 .low Atomic233_11_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_11_mask g hb hab ha hm hf)
theorem cover233_light_14 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=14)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_14_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 14 .low Atomic233_14_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_14_mask g hb hab ha hm hf)
theorem cover233_light_15 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=15)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_15_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 15 .low Atomic233_15_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_15_mask g hb hab ha hm hf)
theorem cover233_light_27 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=27)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_27_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 27 .low Atomic233_27_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_27_mask g hb hab ha hm hf)
theorem cover233_light_29 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=29)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_29_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 29 .low Atomic233_29_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_29_mask g hb hab ha hm hf)
theorem cover233_light_31 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=31)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_31_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 31 .low Atomic233_31_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_31_mask g hb hab ha hm hf)
theorem cover233_light_63 (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab=63)
    (ha:acceptKey ns233 (g.key ns233)=true)
    (hm:Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true)
    (hf:Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  have hl:Atomic233_63_W.all (fun w=>w.atom.light)=true:=by decide
  exact orbit_key_cover ns233 old233 g hb (atom_certificate_light ns233 63 .low Atomic233_63_W (orbitKeys ns233 old233) (List.all_eq_true.mp hl) Atomic233_63_mask g hb hab ha hm hf)
theorem cover233_light_normalized (g:Graph) (hb:g.bounded ns233=true) (hab:g.ab∈ab23)
    (ha:acceptKey ns233 (g.key ns233)=true ∧ Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true ∧ Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true):∃h∈old233,RelabelEquiv ns233 g h:=by
  simp [ab23] at hab
  rcases hab with h0|h1|h3|h7|h9|h10|h11|h14|h15|h27|h29|h31|h63
  · exact cover233_light_0 g hb h0 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_1 g hb h1 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_3 g hb h3 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_7 g hb h7 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_9 g hb h9 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_10 g hb h10 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_11 g hb h11 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_14 g hb h14 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_15 g hb h15 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_27 g hb h27 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_29 g hb h29 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_31 g hb h31 ha.1 ha.2.1 ha.2.2
  · exact cover233_light_63 g hb h63 ha.1 ha.2.1 ha.2.2
theorem cover233_light_family {I:Type*} [Fintype I] [DecidableEq I] (F:StationFamilies I ns233)
    (ha:∀g∈F.graph.orbit ns233,acceptKey ns233 (g.key ns233)=true):∃h∈old233,RelabelEquiv ns233 F.graph h:=by
  apply lift_ab_cover ns233 F.graph old233 ab23 F.graph_bounded (by decide) (by decide) (by decide)
    (fun g=>acceptKey ns233 (g.key ns233)=true ∧ Signal.matchOK Ops.bool ns233 (keyEdges ns233 g)=true ∧ Signal.forcedEdge Ops.bool ns233 (keyEdges ns233 g)=true)
  · intro g hg
    obtain ⟨G,he⟩:=F.orbit_has_family g hg
    refine ⟨ha g hg,?_,?_⟩
    · rw [←he]
      apply G.matchOK_small
      · intro a ha
        have hh:a=0∨a=1∨a=2:=by omega
        rcases hh with rfl|rfl|rfl <;> decide
      · intro a ha
        have hh:a=0∨a=1∨a=2:=by omega
        rcases hh with rfl|rfl|rfl <;> decide
    · rw [←he]
      exact G.forcedEdge_true
  · exact cover233_light_normalized
#print axioms cover233_light_family
end M3Graph
