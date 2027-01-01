import SignalPhysicalTransfer
namespace M3Graph

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem assigned_filter_count (p:Label→Bool):
    (L.actualAssignedList.filter p).length=(Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ p (L.label x)=true)).card := by
  unfold actualAssignedList
  rw [List.filter_map,List.length_map]
  let A:=Finset.univ.filter (fun x:I=>assigned s (L.label x)=true)
  let B:=Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ p (L.label x)=true)
  have he:(A.toList.filter (p ∘ L.label)).Perm B.toList:=by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList A).filter _) (Finset.nodup_toList B)).mpr
    intro x
    simp [A,B,Function.comp_def]
  rw [he.length_eq,Finset.length_toList]

theorem live_filter_count_finset (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool):
    ((slots s).filter (fun x=>Signal.live Ops.bool s (keyEdges s g) x && p x.1)).length=
      (Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ p (L.label x)=true)).card:=by
  rw [L.live_count_transfer hb hs,L.assigned_filter_count]

theorem actualAssigned_mem (l:Label) (hl:l∈L.actualAssignedList):∃x,assigned s (L.label x)=true∧L.label x=l:=by
  unfold actualAssignedList at hl
  obtain ⟨x,hx,he⟩:=List.mem_map.mp hl
  exact ⟨x,(Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2,he⟩

end LiteralIncidence

def annTest (s:Counts) (g:Graph) (l:Label) (k d j:Nat):Bool:=Signal.ann Ops.bool s (keyEdges s g) l k d j

def actualAnnLabels {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (k d j:Nat):Finset I:=
  Finset.univ.filter (fun x:I=>annTest s g (L.label x) k d j=true)

def actualAnnPairLabels {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (k d i j:Nat):Finset I:=
  actualAnnLabels L k d i ∩ actualAnnLabels L k d j

/-- The inferred annihilator tests have concrete physical capacity witnesses
on actual distinct tape labels, not just abstract graph slots. -/
structure AxisWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) where
  localOK:∀ k d,k<3→d<3→k≠d→∀x:I,Signal.slotAnnOK Ops.bool s (keyEdges s g) (L.label x) k d=true
  plane:∀ k d,k<3→d<3→k≠d→∀j<s.size d,(actualAnnLabels L k d j).card≤8
  point:∀ k d,k<3→d<3→k≠d→∀i<s.size d,∀j<s.size d,i≠j→(actualAnnPairLabels L k d i j).card≤3

theorem mem_choose2_iff (xs:List Nat) (i j:Nat): (i,j)∈choose2 xs↔i∈xs∧j∈xs∧i<j:=by
  simp [choose2,mem_pairs_iff,and_assoc]

namespace AxisWitness
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph} {L:LiteralIncidence I s g}

theorem axisOK_true (w:AxisWitness L) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5):
    Signal.axisOK Ops.bool s (keyEdges s g)=true := by
  unfold Signal.axisOK
  rw [Ops.all_bool]
  apply List.all_eq_true.mpr
  intro kd hkd
  obtain ⟨hk,hd,hkd'⟩:=(mem_orient_iff kd.1 kd.2).mp hkd
  dsimp only
  change (Ops.bool.all (vertices s kd.1) _ && (Ops.bool.all (slots s) _ &&
    (Ops.bool.all (vertices s kd.2) _ && Ops.bool.all (choose2 (vertices s kd.2)) _)))=true
  simp only [Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro i hi
    rw [Ops.le_bool]
    apply decide_eq_true
    have hi':i<s.size kd.1:=List.mem_range.mp hi
    have he:((vertices s kd.2).filter (Signal.miss Ops.bool (keyEdges s g) kd.1 i kd.2)).length=missDegree s g kd.1 i kd.2:=by
      unfold missDegree
      congr 1
      apply List.filter_congr
      intro j hj
      change (!(keyEdges s g kd.1 i kd.2 j))=(!(g.edge s kd.1 i kd.2 j))
      unfold keyEdges
      rw [keyEdge_eq s g hb kd.1 i kd.2 j hk hd hi' (List.mem_range.mp hj)]
    rw [he]
    exact L.miss kd hkd i hi'
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro x hx
    change (!(Signal.live Ops.bool s (keyEdges s g) x) || Signal.slotAnnOK Ops.bool s (keyEdges s g) x.1 kd.1 kd.2)=true
    by_cases h:Signal.live Ops.bool s (keyEdges s g) x=true
    · obtain ⟨y,_,hy⟩:=L.actualAssigned_mem x.1 (L.live_mem_transfer hb hs x hx h)
      simp [←hy,w.localOK kd.1 kd.2 hk hd hkd' y]
    · have h':Signal.live Ops.bool s (keyEdges s g) x=false:=by simpa using h
      simp [h']
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro j hj
    rw [Ops.le_bool]
    apply decide_eq_true
    change ((slots s).filter (fun x=>Signal.live Ops.bool s (keyEdges s g) x && annTest s g x.1 kd.1 kd.2 j)).length≤8
    rw [L.live_filter_count_finset hb hs (fun l=>annTest s g l kd.1 kd.2 j)]
    exact (Finset.card_le_card (by intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.2⟩)).trans
      (w.plane kd.1 kd.2 hk hd hkd' j (List.mem_range.mp hj))
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro ij hij
    obtain ⟨hi,hj,hlt⟩:=(mem_choose2_iff (vertices s kd.2) ij.1 ij.2).mp hij
    rw [Ops.le_bool]
    apply decide_eq_true
    change ((slots s).filter (fun x=>Signal.live Ops.bool s (keyEdges s g) x &&
      (annTest s g x.1 kd.1 kd.2 ij.1 && annTest s g x.1 kd.1 kd.2 ij.2))).length≤3
    rw [L.live_filter_count_finset hb hs (fun l=>annTest s g l kd.1 kd.2 ij.1 && annTest s g l kd.1 kd.2 ij.2)]
    apply (Finset.card_le_card ?_).trans (w.point kd.1 kd.2 hk hd hkd' ij.1 (List.mem_range.mp hi) ij.2 (List.mem_range.mp hj) (Nat.ne_of_lt hlt))
    intro x hx
    have hxy:=(Finset.mem_filter.mp hx).2.2
    simp only [Bool.and_eq_true] at hxy
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.2⟩⟩

end AxisWitness
end M3Graph
