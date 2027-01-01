import SupportFamily
import AssignedReconstruction
namespace M3Graph

private theorem grid_lt (m n i j:Nat) (hi:i<m) (hj:j<n):i*n+j<m*n := by
  have hh:=Nat.mul_le_mul_right n (show i+1≤m by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

private theorem fold_relation_bound (L:List (Nat×Nat)) (f:Nat→Nat→Bool) (n b z:Nat)
    (hz:z<2^n) (h:∀ij∈L,ij.1*b+ij.2<n):
    L.foldl (fun m ij=>if f ij.1 ij.2 then m||| (1<<< (ij.1*b+ij.2)) else m) z<2^n := by
  induction L generalizing z with
  | nil=>exact hz
  | cons x xs ih=>
    rw [List.foldl_cons]
    apply ih
    · split
      · apply Nat.or_lt_two_pow hz
        rw [Nat.shiftLeft_eq,Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (h x (by simp))
      · exact hz
    · intro ij hij
      exact h ij (by simp [hij])

theorem relationMask_bound (s:Counts) (a b:Nat) (f:Nat→Nat→Bool):
    relationMask s a b f<2^(s.size a*s.size b):=by
  unfold relationMask
  apply fold_relation_bound _ _ _ _ _ (Nat.two_pow_pos _)
  intro ij hij
  have hh:=(mem_pairs_iff (vertices s a) (vertices s b) ij.1 ij.2).mp hij
  exact grid_lt _ _ _ _ (List.mem_range.mp hh.1) (List.mem_range.mp hh.2)

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}

theorem graph_bounded (F:StationFamilies I s):F.graph.bounded s=true:=by
  apply decide_eq_true
  exact ⟨relationMask_bound s 0 1 (fun i j=>supportHit F.supports 0 i 1 j),relationMask_bound s 1 2 (fun i j=>supportHit F.supports 1 i 2 j),relationMask_bound s 2 0 (fun i j=>supportHit F.supports 2 i 0 j)⟩

private theorem axis_length (s:Counts) (ax:List Nat) (ha:ax∈axisPerms s):ax.length=3 :=
  (axisPerms_sound s ax ha).1.length_eq.trans rfl

theorem axis_valid (s:Counts) (ax:List Nat) (hax:ax∈axisPerms s) (a:Nat) (ha:a<3):
    permAxis ax a<3 := by
  have hl:=axis_length s ax hax
  have hai:a<ax.length:=by omega
  have hp:ax[a]∈axes:=(axisPerms_sound s ax hax).1.mem_iff.mp (List.getElem_mem hai)
  unfold permAxis
  rw [List.getElem?_eq_getElem hai]
  exact (mem_axes_iff _).mp hp

theorem axis_size (s:Counts) (ax:List Nat) (hax:ax∈axisPerms s) (a:Nat) (ha:a<3):
    s.size (permAxis ax a)=s.size a :=
  ((axisPerms_sound s ax hax).2 a ((mem_axes_iff a).mpr ha)).symm

theorem axis_inj (s:Counts) (ax:List Nat) (hax:ax∈axisPerms s) (a b:Nat)
    (ha:a<3) (hb:b<3) (he:permAxis ax a=permAxis ax b):a=b := by
  have hl:=axis_length s ax hax
  have hai:a<ax.length:=by omega
  have hbi:b<ax.length:=by omega
  have hn:ax.Nodup:=((axisPerms_sound s ax hax).1.nodup_iff).mpr (by decide)
  unfold permAxis at he
  rw [List.getElem?_eq_getElem hai,List.getElem?_eq_getElem hbi] at he
  exact hn.eq_of_getElem_eq hai hbi he

private theorem bank_length (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a:Nat) (ha:a<3):(permBank ps a).length=s.size a:=by
  simpa using (permBank_sound s ps hps a ha).length_eq

theorem station_index_valid (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    permAt ps a i<s.size a:=by
  have hl:=bank_length s ps hps a ha
  have hi':i<(permBank ps a).length:=by omega
  have hh:(permBank ps a)[i]∈List.range (s.size a):=
    (permBank_sound s ps hps a ha).mem_iff.mp (List.getElem_mem hi')
  change ((permBank ps a)[i]?.getD absent)<_
  rw [List.getElem?_eq_getElem hi']
  exact List.mem_range.mp hh

theorem station_index_inj (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a i j:Nat) (ha:a<3)
    (hi:i<s.size a) (hj:j<s.size a) (he:permAt ps a i=permAt ps a j):i=j:=by
  have hl:=bank_length s ps hps a ha
  have hi':i<(permBank ps a).length:=by omega
  have hj':j<(permBank ps a).length:=by omega
  have hn:(permBank ps a).Nodup:=((permBank_sound s ps hps a ha).nodup_iff).mpr List.nodup_range
  change ((permBank ps a)[i]?.getD absent)=((permBank ps a)[j]?.getD absent) at he
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at he
  exact hn.eq_of_getElem_eq hi' hj' he

theorem permAt_range_map (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a:Nat) (ha:a<3):
    (vertices s a).map (permAt ps a)=permBank ps a := by
  have hl:=bank_length s ps hps a ha
  apply List.ext_getElem
  · simp [vertices,hl]
  · intro j hj hj'
    simp only [List.getElem_map]
    have hj0:j<s.size a:=by simpa [vertices] using hj
    have hj1:j<(vertices s a).length:=by simpa [vertices] using hj0
    rw [show (vertices s a)[j]'hj1=j from by simp [vertices]]
    change ((permBank ps a)[j]?.getD absent)=_
    simp [List.getElem?_eq_getElem hj']

theorem permAt_filter_count (s:Counts) (ps:List Nat×List Nat×List Nat)
    (hps:ps∈permutations s) (a:Nat) (ha:a<3) (p:Nat→Bool):
    ((vertices s a).filter (fun j=>p (permAt ps a j))).length=
      ((vertices s a).filter p).length:=by
  have h:=((permBank_sound s ps hps a ha).filter p).length_eq
  rw [←permAt_range_map s ps hps a ha,List.filter_map,List.length_map] at h
  exact h

def relabelSupports (F:StationFamilies I s) (ax:List Nat) (ps:List Nat×List Nat×List Nat):
    Nat→Nat→Finset I := fun a i=>F.supports (permAxis ax a) (permAt ps a i)

theorem relabel_index_valid (s:Counts) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    permAt ps a i<s.size (permAxis ax a):=by
  rw [axis_size s ax hax a ha]
  exact station_index_valid s ps hps a i ha hi

def relabel (F:StationFamilies I s) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s):StationFamilies I s := by
  let A:=permAxis ax
  let p:=permAt ps
  have ha (a:Nat) (h:a<3):A a<3:=axis_valid s ax hax a h
  have haN (a b:Nat) (h1:a<3) (h2:b<3) (hn:a≠b):A a≠A b:=
    fun he=>hn (axis_inj s ax hax a b h1 h2 he)
  have hi (a i:Nat) (h:a<3) (h':i<s.size a):p a i<s.size (A a):=
    relabel_index_valid s ax ps hax hps a i h h'
  refine ⟨F.relabelSupports ax ps,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a i ha' hi'
    exact F.size3 _ _ (ha a ha') (hi a i ha' hi')
  · intro a i j ha' hi' hj hne
    exact F.disjoint _ _ _ (ha a ha') (hi a i ha' hi') (hi a j ha' hj)
      (fun he=>hne (station_index_inj s ps hps a i j ha' hi' hj he))
  · intro a b i j ha' hb hne hi' hj
    exact F.oppositeOne _ _ _ _ (ha a ha') (ha b hb) (haN a b ha' hb hne)
      (hi a i ha' hi') (hi b j hb hj)
  · intro a b c i j k ha' hb hc hab hac hbc hi' hj hk hAB hAC hBC
    exact F.triangle _ _ _ _ _ _ (ha a ha') (ha b hb) (ha c hc) (haN a b ha' hb hab)
      (haN a c ha' hc hac) (haN b c hb hc hbc) (hi a i ha' hi') (hi b j hb hj) (hi c k hc hk)
      hAB hAC hBC
  · intro a b i ha' hb hne hi'
    change ((vertices s b).filter (fun j=>!(supportHit F.supports (A a) (p a i) (A b) (p b j)))).length≤2
    rw [permAt_filter_count s ps hps b hb (fun j=>!(supportHit F.supports (A a) (p a i) (A b) j))]
    have he:vertices s b=vertices s (A b):=by
      unfold vertices
      rw [axis_size s ax hax b hb]
    rw [he]
    exact F.miss _ _ _ (ha a ha') (ha b hb) (haN a b ha' hb hne) (hi a i ha' hi')
  · intro a b i i' j k ha' hb hne hi' hii hj hk hjk h1 h2 h3 h4
    have hh:=F.twoMissUnique (A a) (A b) (p a i) (p a i') (p b j) (p b k)
      (ha a ha') (ha b hb) (haN a b ha' hb hne) (hi a i ha' hi') (hi a i' ha' hii)
      (hi b j hb hj) (hi b k hb hk) (fun he=>hjk (station_index_inj s ps hps b j k hb hj hk he))
      h1 h2 h3 h4
    exact station_index_inj s ps hps a i i' ha' hi' hii hh
  · intro a b c i j ha' hb hc hab hac hbc hi' hj hcommon hfull
    change ((vertices s c).filter (fun k=>supportHit F.supports (A a) (p a i) (A c) (p c k) &&
      supportHit F.supports (A b) (p b j) (A c) (p c k))).length=1 at hcommon
    change ((vertices s c).filter (fun k=>supportHit F.supports (A a) (p a i) (A c) (p c k))).length=3 ∨
      ((vertices s c).filter (fun k=>supportHit F.supports (A b) (p b j) (A c) (p c k))).length=3 at hfull
    have he:vertices s c=vertices s (A c):=by
      unfold vertices
      rw [axis_size s ax hax c hc]
    rw [permAt_filter_count s ps hps c hc (fun k=>supportHit F.supports (A a) (p a i) (A c) k &&
      supportHit F.supports (A b) (p b j) (A c) k),he] at hcommon
    rw [permAt_filter_count s ps hps c hc (fun k=>supportHit F.supports (A a) (p a i) (A c) k),
      permAt_filter_count s ps hps c hc (fun k=>supportHit F.supports (A b) (p b j) (A c) k),he] at hfull
    exact F.fullForce _ _ _ _ _ (ha a ha') (ha b hb) (ha c hc) (haN a b ha' hb hab)
      (haN a c ha' hc hac) (haN b c hb hc hbc) (hi a i ha' hi') (hi b j hb hj) hcommon hfull


theorem relabel_graph (F:StationFamilies I s) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s):
    (F.relabel ax ps hax hps).graph=F.graph.relabel s ax ps := by
  apply Graph.eq_of_edges s _ _ (F.relabel ax ps hax hps).graph_bounded
    (Graph.relabel_bounded s F.graph ax ps)
  all_goals
    intro i hi j hj
  · rw [(F.relabel ax ps hax hps).graph_edge 0 1 i j (by decide) (by decide) (by decide) hi hj,
      Graph.relabel_edge s F.graph ax ps 0 i 1 j (by decide) (by decide) hi hj,
      F.graph_edge _ _ _ _ (axis_valid s ax hax 0 (by decide)) (axis_valid s ax hax 1 (by decide))
        (fun he=>by have hh:=axis_inj s ax hax 0 1 (by decide) (by decide) he; omega)
        (relabel_index_valid s ax ps hax hps 0 i (by decide) hi)
        (relabel_index_valid s ax ps hax hps 1 j (by decide) hj)]
    rfl
  · rw [(F.relabel ax ps hax hps).graph_edge 1 2 i j (by decide) (by decide) (by decide) hi hj,
      Graph.relabel_edge s F.graph ax ps 1 i 2 j (by decide) (by decide) hi hj,
      F.graph_edge _ _ _ _ (axis_valid s ax hax 1 (by decide)) (axis_valid s ax hax 2 (by decide))
        (fun he=>by have hh:=axis_inj s ax hax 1 2 (by decide) (by decide) he; omega)
        (relabel_index_valid s ax ps hax hps 1 i (by decide) hi)
        (relabel_index_valid s ax ps hax hps 2 j (by decide) hj)]
    rfl
  · rw [(F.relabel ax ps hax hps).graph_edge 2 0 i j (by decide) (by decide) (by decide) hi hj,
      Graph.relabel_edge s F.graph ax ps 2 i 0 j (by decide) (by decide) hi hj,
      F.graph_edge _ _ _ _ (axis_valid s ax hax 2 (by decide)) (axis_valid s ax hax 0 (by decide))
        (fun he=>by have hh:=axis_inj s ax hax 2 0 (by decide) (by decide) he; omega)
        (relabel_index_valid s ax ps hax hps 2 i (by decide) hi)
        (relabel_index_valid s ax ps hax hps 0 j (by decide) hj)]
    rfl

theorem orbit_has_family (F:StationFamilies I s) (g:Graph) (hg:g∈F.graph.orbit s):
    ∃ F':StationFamilies I s,F'.graph=g := by
  rcases List.mem_flatMap.mp hg with ⟨ax,hax,hg⟩
  rcases List.mem_map.mp hg with ⟨ps,hps,he⟩
  exact ⟨F.relabel ax ps hax hps,(F.relabel_graph ax ps hax hps).trans he⟩

theorem rowReady_of_family (F:StationFamilies I s) (hs:∀a<3,s.size a≤5)
    (hc:4≤s.c) (hcard:Fintype.card I≤21):HighRowReady s F.graph := by
  apply highRowReady_of_physical s F.graph hc
  · exact (F.literal hs).rowPhysicalReady_exact hs (by omega) hcard
  · intro j hj
    obtain ⟨F',he⟩:=F.orbit_has_family j hj
    rw [←he]
    exact (F'.literal hs).rowPhysicalReady_exact hs (by omega) hcard

theorem cubeReady_of_family (F:StationFamilies I ns333) (hcard:Fintype.card I≤21):
    CubeRowReady F.graph := by
  have hs:∀a<3,ns333.size a≤5:=by
    intro a ha
    simp [Counts.size,ns333]
  apply cubeRowReady_of_physical F.graph
  · exact (F.literal hs).rowPhysicalReady_exact hs (by decide) hcard
  · intro j hj
    obtain ⟨F',he⟩:=F.orbit_has_family j hj
    rw [←he]
    exact (F'.literal hs).rowPhysicalReady_exact hs (by decide) hcard

end StationFamilies
end M3Graph
