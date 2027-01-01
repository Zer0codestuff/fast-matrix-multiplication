import PhysicalNumbering
import NormalizeConstruction
namespace M3Graph

/-- Inverse permutation lists for the finite station counts. A bounded
kernel computation certifies completeness and pointwise inverse identity
for every permutation of at most five stations. -/
def inverseList (n:Nat) (p:List Nat):List Nat:=(List.range n).map (fun i=>p.idxOf i)
def inverseListCheck (n:Nat):Bool:=(perms n).all fun p=>
  (perms n).contains (inverseList n p) && (List.range n).all fun i=>rowAt p (rowAt (inverseList n p) i)==i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem inverseListCheck_small (n:Nat) (hn:n≤5):inverseListCheck n=true:=by
  have he:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem inverseList_valid {n:Nat} (hn:n≤5) {p:List Nat} (hp:p∈perms n):inverseList n p∈perms n:=by
  have hh:=List.all_eq_true.mp (inverseListCheck_small n hn) p hp
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hh).1

theorem inverseList_point {n:Nat} (hn:n≤5) {p:List Nat} (hp:p∈perms n) (i:Nat) (hi:i<n):
    rowAt p (rowAt (inverseList n p) i)=i:=by
  have hh:=List.all_eq_true.mp (inverseListCheck_small n hn) p hp
  exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 i (List.mem_range.mpr hi))

theorem inverseAxis_valid (s:Counts) (ax:List Nat) (hax:ax∈axisPerms s):inverseList 3 ax∈axisPerms s:=by
  have hp:ax∈perms 3:=perms_complete 3 (by simpa [axes,show List.range 3=[0,1,2] from by decide] using (axisPerms_sound s ax hax).1)
  have hp':inverseList 3 ax∈perms 3:=inverseList_valid (by decide) hp
  have hL:=perms_sound 3 hp'
  unfold axisPerms
  apply List.mem_filter.mpr
  refine ⟨permsFuel_complete axes _ 3 (by decide) (by simpa [axes,show List.range 3=[0,1,2] from by decide] using hL),?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have hi':i<3:=(mem_axes_iff i).mp hi
  have hlen:(inverseList 3 ax).length=3:=by simp [inverseList]
  have hj:permAxis (inverseList 3 ax) i<3:=by
    unfold permAxis
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.mem_range.mp (hL.mem_iff.mp (List.getElem_mem _))
  have he:permAxis ax (permAxis (inverseList 3 ax) i)=i:=inverseList_point (by decide) hp i hi'
  have hh:=StationFamilies.axis_size s ax hax _ hj
  rw [he] at hh
  exact beq_iff_eq.mpr hh

theorem inverseAxis_point (s:Counts) (ax:List Nat) (hax:ax∈axisPerms s) (a:Nat) (ha:a<3):
    permAxis ax (permAxis (inverseList 3 ax) a)=a:=
  inverseList_point (by decide) (perms_complete 3 (by simpa [axes,show List.range 3=[0,1,2] from by decide] using (axisPerms_sound s ax hax).1)) a ha

end M3Graph
#print axioms M3Graph.inverseListCheck_small
#print axioms M3Graph.inverseAxis_valid
