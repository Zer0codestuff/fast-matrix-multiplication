import OrbitInverseSmall
import OrbitCover
namespace M3Graph

private theorem permBank_length_local (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a:Nat) (ha:a<3):(permBank ps a).length=s.size a:=by
  simpa using (permBank_sound s ps hps a ha).length_eq

def inverseBanks (s:Counts) (ax:List Nat) (ps:List Nat×List Nat×List Nat):List Nat×List Nat×List Nat:=
  let inv:=inverseList 3 ax
  (inverseList s.a (permBank ps (permAxis inv 0)),
   inverseList s.b (permBank ps (permAxis inv 1)),
   inverseList s.c (permBank ps (permAxis inv 2)))

theorem inverseBanks_bank (s:Counts) (ax:List Nat) (ps:List Nat×List Nat×List Nat) (a:Nat) (ha:a<3):
    permBank (inverseBanks s ax ps) a=
      inverseList (s.size a) (permBank ps (permAxis (inverseList 3 ax) a)):=by
  have he:a=0∨a=1∨a=2:=by omega
  rcases he with rfl|rfl|rfl <;>rfl

theorem inverseBanks_valid (s:Counts) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s) (hs:∀a<3,s.size a≤5):inverseBanks s ax ps∈permutations s:=by
  have hi:=inverseAxis_valid s ax hax
  have hbank:∀a<3,permBank (inverseBanks s ax ps) a∈perms (s.size a):=by
    intro a ha
    rw [inverseBanks_bank s ax ps a ha]
    apply inverseList_valid (hs a ha)
    apply perms_complete
    have hb:=StationFamilies.axis_valid s (inverseList 3 ax) hi a ha
    have hh:=permBank_sound s ps hps _ hb
    rwa [StationFamilies.axis_size s (inverseList 3 ax) hi a ha] at hh
  exact List.mem_flatMap.mpr ⟨_,hbank 0 (by decide),List.mem_flatMap.mpr ⟨_,hbank 1 (by decide),List.mem_map.mpr ⟨_,hbank 2 (by decide),rfl⟩⟩⟩

theorem inverseBanks_point (s:Counts) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s) (hs:∀a<3,s.size a≤5)
    (a i:Nat) (ha:a<3) (hi:i<s.size a):
    permAt ps (permAxis (inverseList 3 ax) a) (permAt (inverseBanks s ax ps) a i)=i:=by
  let inv:=inverseList 3 ax
  have hva:=inverseAxis_valid s ax hax
  let b:=permAxis inv a
  have hb:b<3:=StationFamilies.axis_valid s inv hva a ha
  have hsize:s.size b=s.size a:=StationFamilies.axis_size s inv hva a ha
  let p:=permBank ps b
  have hp:p∈perms (s.size a):=by
    apply perms_complete
    have hh:=permBank_sound s ps hps b hb
    rwa [hsize] at hh
  let ps':=inverseBanks s ax ps
  have hps':ps'∈permutations s:=inverseBanks_valid s ax ps hax hps hs
  have hb':permBank ps' a=inverseList (s.size a) p:=inverseBanks_bank s ax ps a ha
  have hi':i<(permBank ps' a).length:=by rw [permBank_length_local s ps' hps' a ha];exact hi
  have hp':permAt ps' a i=rowAt (inverseList (s.size a) p) i:=by
    change ((permBank ps' a)[i]?.getD absent)=_
    rw [←hb']
    unfold rowAt
    rw [List.getElem?_eq_getElem hi']
    rfl
  have hj:permAt ps' a i<p.length:=by
    rw [show p.length=s.size b from permBank_length_local s ps hps b hb,hsize]
    exact StationFamilies.station_index_valid s ps' hps' a i ha hi
  change (p[permAt ps' a i]?.getD absent)=i
  rw [show (p[permAt ps' a i]?.getD absent)=rowAt p (permAt ps' a i) by unfold rowAt;rw [List.getElem?_eq_getElem hj];rfl]
  rw [hp']
  exact inverseList_point (hs a ha) hp i hi

theorem Graph.inverse_relabel_small (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (ax:List Nat) (ps:List Nat×List Nat×List Nat) (hax:ax∈axisPerms s) (hps:ps∈permutations s) (hs:∀a<3,s.size a≤5):
    (g.relabel s ax ps).relabel s (inverseList 3 ax) (inverseBanks s ax ps)=g:=by
  let inv:=inverseList 3 ax
  let ips:=inverseBanks s ax ps
  have ha:=inverseAxis_valid s ax hax
  have hp:=inverseBanks_valid s ax ps hax hps hs
  let H:=g.relabel s ax ps
  let G:=H.relabel s inv ips
  have hbound:G.bounded s=true:=Graph.relabel_bounded s H inv ips
  have hedge (a i b j:Nat) (ha0:a<3) (hb0:b<3) (hi:i<s.size a) (hj:j<s.size b):
      G.edge s a i b j=g.edge s a i b j:=by
    change (H.relabel s inv ips).edge s a i b j=_
    rw [Graph.relabel_edge s H inv ips a i b j ha0 hb0 hi hj]
    change (g.relabel s ax ps).edge s (permAxis inv a) (permAt ips a i) (permAxis inv b) (permAt ips b j)=_
    rw [Graph.relabel_edge s g ax ps _ _ _ _ (StationFamilies.axis_valid s inv ha a ha0) (StationFamilies.axis_valid s inv ha b hb0)
      (StationFamilies.relabel_index_valid s inv ips ha hp a i ha0 hi)
      (StationFamilies.relabel_index_valid s inv ips ha hp b j hb0 hj)]
    have heA:permAxis ax (permAxis inv a)=a:=inverseAxis_point s ax hax a ha0
    have heB:permAxis ax (permAxis inv b)=b:=inverseAxis_point s ax hax b hb0
    have heI:permAt ps (permAxis inv a) (permAt ips a i)=i:=inverseBanks_point s ax ps hax hps hs a i ha0 hi
    have heJ:permAt ps (permAxis inv b) (permAt ips b j)=j:=inverseBanks_point s ax ps hax hps hs b j hb0 hj
    rw [heA,heB,heI,heJ]
  exact Graph.eq_of_edges s G g hbound hb
    (fun i hi j hj=>hedge 0 i 1 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>hedge 1 i 2 j (by decide) (by decide) hi hj)
    (fun i hi j hj=>hedge 2 i 0 j (by decide) (by decide) hi hj)

theorem Graph.orbit_reverse_small (s:Counts) (g h:Graph) (hg:g.bounded s=true)
    (hh:h∈g.orbit s) (hs:∀a<3,s.size a≤5):g∈h.orbit s:=by
  obtain ⟨ax,hax,hm⟩:=List.mem_flatMap.mp hh
  obtain ⟨ps,hps,he⟩:=List.mem_map.mp hm
  subst h
  exact List.mem_flatMap.mpr ⟨inverseList 3 ax,inverseAxis_valid s ax hax,
    List.mem_map.mpr ⟨inverseBanks s ax ps,inverseBanks_valid s ax ps hax hps hs,
      Graph.inverse_relabel_small s g hg ax ps hax hps hs⟩⟩

end M3Graph
#print axioms M3Graph.Graph.inverse_relabel_small
