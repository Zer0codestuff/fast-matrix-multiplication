import SignalLiteralSlots
namespace M3Graph

theorem triOver_count (s:Counts) (g:Graph) (hb:g.bounded s=true) (a i b j:Nat):
    ((Signal.triOver s a i b j).filter (Signal.tri Ops.bool (keyEdges s g))).length=
      edgeCount (g.triangleList s) a i b j := by
  unfold Signal.triOver edgeCount Graph.triangleList
  simp only [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro l hl
  rw [tri_eval s g hb l hl]
  simp [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

/-- Exact transfer of every count on live checker slots to the actual tape
label multiset. The Boolean predicate can be arbitrary, so all physical
plane and point capacities can use the same theorem. -/
theorem live_count_transfer (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5)
    (p:Label→Bool):
    ((slots s).filter (fun x=>Signal.live Ops.bool s (keyEdges s g) x && p x.1)).length=
      (L.actualAssignedList.filter p).length := by
  have hp:=(L.live_slot_perm hb hs).filter p
  have he:((slots s).filter (fun x=>Signal.live Ops.bool s (keyEdges s g) x && p x.1)).length=
      ((((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst).filter p).length := by
    rw [List.filter_map,List.length_map,List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x hx
    exact Bool.and_comm _ _
  rw [he,hp.length_eq]

theorem live_mem_transfer (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (x:Slot)
    (hx:x∈slots s) (hl:Signal.live Ops.bool s (keyEdges s g) x=true):
    x.1∈L.actualAssignedList := by
  apply (L.live_slot_perm hb hs).mem_iff.mp
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,hl⟩,rfl⟩

theorem live_all_transfer (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool)
    (h:∀l∈L.actualAssignedList,p l=true):
    (slots s).all (fun x=>!(Signal.live Ops.bool s (keyEdges s g) x) || p x.1)=true := by
  apply List.all_eq_true.mpr
  intro x hx
  by_cases hl:Signal.live Ops.bool s (keyEdges s g) x=true
  · simp [hl,h _ (L.live_mem_transfer hb hs x hx hl)]
  · have hf:Signal.live Ops.bool s (keyEdges s g) x=false:=by simpa using hl
    simp [hf]

theorem signal_shape_true (L:LiteralIncidence I s g) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5)
    (hcard:Fintype.card I≤21):
    Signal.shape Ops.bool s (keyEdges s g)=true := by
  unfold Signal.shape
  change ((Ops.bool.all orient fun ab=>Ops.bool.all (pairs (vertices s ab.1) (vertices s ab.2))
    fun ij=>Ops.bool.le 1 (Signal.triOver s ab.1 ij.1 ab.2 ij.2)
      (Signal.tri Ops.bool (keyEdges s g))) &&
    ((Ops.bool.all axes fun a=>Ops.bool.all (vertices s a) fun i=>
      Ops.bool.le 3 (Signal.stationBase s a i) (Signal.baseLive Ops.bool s (keyEdges s g))) &&
    Ops.bool.le 21 (slots s) (Signal.live Ops.bool s (keyEdges s g))))=true
  simp only [Bool.and_eq_true]
  refine ⟨?_,?_,?_⟩
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro ab hab
    obtain ⟨ha,hb',hne⟩:=(mem_orient_iff ab.1 ab.2).mp hab
    rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro ij hij
    obtain ⟨hi,hj⟩:=(mem_pairs_iff (vertices s ab.1) (vertices s ab.2) ij.1 ij.2).mp hij
    rw [Ops.le_bool,triOver_count s g hb]
    exact decide_eq_true (L.triangle_edgeCount_le_one ab.1 ab.2 ij.1 ij.2 ha hb' hne (List.mem_range.mp hi) (List.mem_range.mp hj))
  · rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro a ha
    rw [Ops.all_bool]
    apply List.all_eq_true.mpr
    intro i hi
    rw [Ops.le_bool,stationBase_live_count s g hb hs]
    exact decide_eq_true (L.baseCount_le_three (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide))
      a i ((mem_axes_iff a).mp ha) (List.mem_range.mp hi))
  · rw [Ops.le_bool]
    have hlen:= (L.live_slot_perm hb hs).length_eq
    rw [List.length_map] at hlen
    rw [hlen]
    apply decide_eq_true
    unfold actualAssignedList
    rw [List.length_map,Finset.length_toList]
    exact (Finset.card_le_univ _).trans hcard

end LiteralIncidence
end M3Graph
