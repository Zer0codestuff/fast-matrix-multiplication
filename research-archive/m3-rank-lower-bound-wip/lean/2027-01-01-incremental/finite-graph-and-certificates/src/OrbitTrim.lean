import OrbitInverseBanks
namespace M3Graph

def identityBanks (s:Counts):List Nat×List Nat×List Nat:=(List.range s.a,List.range s.b,List.range s.c)
theorem permAt_identityBanks (s:Counts) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    permAt (identityBanks s) a i=i:=by
  have he:a=0∨a=1∨a=2:=by omega
  rcases he with rfl|rfl|rfl
  · change (List.range s.a)[i]?.getD absent=i
    rw [List.getElem?_range (show i<s.a from hi)]
    rfl
  · change (List.range s.b)[i]?.getD absent=i
    rw [List.getElem?_range (show i<s.b from hi)]
    rfl
  · change (List.range s.c)[i]?.getD absent=i
    rw [List.getElem?_range (show i<s.c from hi)]
    rfl

/-- Truncates the unused high bits of arbitrary graph encodings. This
is important because the inductive relabel-equivalence relation itself
permits unbounded intermediate graphs. -/
def Graph.trim (s:Counts) (g:Graph):Graph:=g.relabel s [0,1,2] (identityBanks s)

theorem Graph.trim_bounded (s:Counts) (g:Graph):(g.trim s).bounded s=true:=
  g.relabel_bounded s _ _

theorem Graph.trim_edge (s:Counts) (g:Graph) (a i b j:Nat)
    (ha:a<3) (hb:b<3) (hi:i<s.size a) (hj:j<s.size b):
    (g.trim s).edge s a i b j=g.edge s a i b j:=by
  rw [Graph.trim,Graph.relabel_edge s g _ _ a i b j ha hb hi hj,
    permAxis_identity a ha,permAxis_identity b hb,
    permAt_identityBanks s a i ha hi,permAt_identityBanks s b j hb hj]

theorem Graph.trim_eq (s:Counts) (g:Graph) (hg:g.bounded s=true):g.trim s=g:=by
  exact Graph.eq_of_edges s _ _ (g.trim_bounded s) hg
    (fun i hi j hj=>Graph.trim_edge s g 0 i 1 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>Graph.trim_edge s g 1 i 2 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>Graph.trim_edge s g 2 i 0 j (by decide) (by decide) hi hj)

theorem Graph.relabel_trim_eq (s:Counts) (g:Graph) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s):
    (g.trim s).relabel s ax ps=g.relabel s ax ps:=by
  have hedge (a i b j:Nat) (ha:a<3) (hb:b<3) (hi:i<s.size a) (hj:j<s.size b):
      ((g.trim s).relabel s ax ps).edge s a i b j=(g.relabel s ax ps).edge s a i b j:=by
    rw [Graph.relabel_edge s (g.trim s) ax ps a i b j ha hb hi hj,
      Graph.relabel_edge s g ax ps a i b j ha hb hi hj]
    exact Graph.trim_edge s g _ _ _ _ (StationFamilies.axis_valid s ax hax a ha)
      (StationFamilies.axis_valid s ax hax b hb)
      (StationFamilies.relabel_index_valid s ax ps hax hps a i ha hi)
      (StationFamilies.relabel_index_valid s ax ps hax hps b j hb hj)
  exact Graph.eq_of_edges s _ _ ((g.trim s).relabel_bounded s ax ps) (g.relabel_bounded s ax ps)
    (fun i hi j hj=>hedge 0 i 1 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>hedge 1 i 2 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>hedge 2 i 0 j (by decide) (by decide) hi hj)

theorem Graph.orbit_trim (s:Counts) (g h:Graph) (hh:h∈g.orbit s):h.trim s∈(g.trim s).orbit s:=by
  rw [Graph.trim_eq s h (Graph.orbit_bounded s g h hh)]
  obtain ⟨ax,hax,hm⟩:=List.mem_flatMap.mp hh
  obtain ⟨ps,hps,he⟩:=List.mem_map.mp hm
  exact List.mem_flatMap.mpr ⟨ax,hax,List.mem_map.mpr ⟨ps,hps,
    (Graph.relabel_trim_eq s g ax ps hax hps).trans he⟩⟩

open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def HasNumbering (T:Tape) (s:Counts) (g:Graph):Prop:=∃N:PhysicalNumbering T s,N.family.graph=g

theorem numbering_orbit (T:Tape) (s:Counts) {g h:Graph} (hh:h∈g.orbit s):
    HasNumbering T s g→HasNumbering T s h:=by
  rintro ⟨N,hN⟩
  subst g
  exact N.orbit_has_numbering h hh

theorem RelabelEquiv.numbering_trim_iff (T:Tape) (s:Counts) {g h:Graph}
    (he:RelabelEquiv s g h) (hs:∀a<3,s.size a≤5):
    HasNumbering T s (g.trim s) ↔ HasNumbering T s (h.trim s):=by
  induction he with
  | refl => exact Iff.rfl
  | @step g h hh =>
    have hm:=Graph.orbit_trim s g h hh
    exact ⟨numbering_orbit T s hm,
      numbering_orbit T s (Graph.orbit_reverse_small s _ _ (Graph.trim_bounded s g) hm hs)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem RelabelEquiv.numbering_iff (T:Tape) (s:Counts) {g h:Graph}
    (he:RelabelEquiv s g h) (hg:g.bounded s=true) (hh:h.bounded s=true)
    (hs:∀a<3,s.size a≤5):HasNumbering T s g ↔ HasNumbering T s h:=by
  simpa only [Graph.trim_eq s g hg,Graph.trim_eq s h hh] using RelabelEquiv.numbering_trim_iff T s he hs
end M3Graph
#print axioms M3Graph.RelabelEquiv.numbering_iff
