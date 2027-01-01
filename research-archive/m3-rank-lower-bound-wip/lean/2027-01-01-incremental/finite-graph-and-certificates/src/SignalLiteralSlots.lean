import SignalBase
import AssignedReconstruction
namespace M3Graph

theorem stationBase_live_count (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5) (a i:Nat):
    ((Signal.stationBase s a i).filter (Signal.baseLive Ops.bool s (keyEdges s g))).length=
      count (baseLabels s g) a i := by
  unfold Signal.stationBase count
  rw [←live_base_eq s g hb hs]
  simp only [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro l hl
  exact Bool.and_comm _ _

theorem singleton_select_axis (s:Counts) (hs:∀a<3,s.size a≤5) (a i:Nat)
    (ha:a<3) (hi:i<s.size a):
    (if has s 0 (singleton a i) then 0 else if has s 1 (singleton a i) then 1 else 2)=a := by
  have h0:¬absent<s.a:=by have hh:=hs 0 (by decide); simp [Counts.size,absent] at *; omega
  have h1:¬absent<s.b:=by have hh:=hs 1 (by decide); simp [Counts.size,absent] at *; omega
  have ha':a=0∨a=1∨a=2:=by omega
  rcases ha' with rfl|rfl|rfl <;>
    simp [singleton,has,labAt,Counts.size,h0,h1] at hi ⊢ <;> simp [hi]

theorem singleton_labAt (a i:Nat) (ha:a<3):labAt (singleton a i) a=i := by
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with rfl|rfl|rfl <;> rfl

theorem singleton_live_iff (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5) (a i j:Nat) (ha:a<3) (hi:i<s.size a) (hj:j<3):
    Signal.live Ops.bool s (keyEdges s g) (singleton a i,j+1)=true ↔
      count (baseLabels s g) a i≤3-(j+1) := by
  unfold Signal.live
  simp only [Nat.succ_ne_zero,if_false]
  rw [singleton_select_axis s hs a i ha hi,singleton_labAt a i ha,Ops.le_bool,
      stationBase_live_count s g hb hs a i]
  simp

private theorem filter_range3_replicate (b:Nat) (hb:b≤3) (l:Label):
    ((List.range 3).filter (fun j=>decide (b≤3-(j+1)))).map (fun _=>l)=
      List.replicate (3-b) l := by
  have h:b=0∨b=1∨b=2∨b=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem singleton_live_list (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5) (a i:Nat) (ha:a<3) (hi:i<s.size a)
    (hcount:count (baseLabels s g) a i≤3):
    ((((List.range 3).map (fun j=>(singleton a i,j+1))).filter
      (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst)=
      List.replicate (3-count (baseLabels s g) a i) (singleton a i) := by
  rw [List.filter_map,List.map_map]
  have he:((List.range 3).filter
      (fun j=>Signal.live Ops.bool s (keyEdges s g) (singleton a i,j+1)))=
      (List.range 3).filter (fun j=>decide (count (baseLabels s g) a i≤3-(j+1))) := by
    apply List.filter_congr
    intro j hj
    apply Bool.eq_iff_iff.mpr
    rw [singleton_live_iff s g hb hs a i j ha hi (List.mem_range.mp hj)]
    simp
  simp only [Function.comp_def,Prod.fst] 
  rw [he]
  exact filter_range3_replicate _ hcount _

private theorem filter_flatMap_eq {α β:Type*} (L:List α) (f:α→List β) (p:β→Bool):
    (L.flatMap f).filter p=L.flatMap (fun x=>(f x).filter p) := by
  induction L with
  | nil => rfl
  | cons x xs ih=>simp [List.flatMap_cons,List.filter_append,ih]

/-- The bit checker slot bank, after filtering its exact live signal,
is exactly the reconstructed ordered shared/singleton literal labels. -/
theorem live_slot_labels_eq (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5)
    (hc:∀a<3,∀i<s.size a,count (baseLabels s g) a i≤3):
    ((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst=
      baseLabels s g++singleCompletion s g := by
  unfold slots singleCompletion
  rw [List.filter_append,List.map_append,List.filter_map,List.map_map]
  have hbase:((baseSlots s).filter (fun l=>Signal.live Ops.bool s (keyEdges s g) (l,0))).map
      (fun x=>x)=baseLabels s g := by
    simpa [Signal.live] using live_base_eq s g hb hs
  simp only [Function.comp_def,Prod.fst]
  rw [hbase]
  congr 1
  rw [filter_flatMap_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  rw [filter_flatMap_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have ha':a<3:=(mem_axes_iff a).mp ha
  have hi':i<s.size a:=List.mem_range.mp hi
  exact singleton_live_list s g hb hs a i ha' hi' (hc a ha' i hi')

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

/-- Exact transfer from graph checker live slots to the actual tape labels,
with literal repeated singleton multiplicities preserved. -/
theorem live_slot_perm (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5):
    (((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst).Perm L.actualAssignedList := by
  rw [live_slot_labels_eq s g hb hs (fun a ha i hi=>
    L.baseCount_le_three (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide)) a i ha hi)]
  exact L.completeLabelPerm hs

end LiteralIncidence
end M3Graph
