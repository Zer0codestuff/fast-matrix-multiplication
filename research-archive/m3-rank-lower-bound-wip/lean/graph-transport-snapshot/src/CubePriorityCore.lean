import CubicCanonList
import RowsFromGraph
import PrimitiveSort
namespace M3Graph

/-- Existing verified canonical A groups are preferred, followed by a fixed
finite ordering. Correctness requires only genuine relabeling witnesses, not
optimality of the ordering or of the offline search. -/
def cubePriorityTypes : List (List Nat) :=
  [[1,3,7],[1,7,7],[3,3,7],[3,5,7],[3,7,7],[7,7,7],[1,1,6],[1,1,7],
   [1,2,7],[1,3,5],[1,6,7],[1,3,6],[1,2,5],[1,2,4],[3,3,5],[3,5,6],[1,6,6]]
def cubePriority (A:List Nat):Nat:=cubePriorityTypes.idxOf A

theorem cubePriority_mem (A:List Nat):A∈cubePriorityTypes↔A∈canonRows3:=by
  rw [canonRows3_exact]
  constructor <;> intro h
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp (show cubePriorityTypes.all (fun a=>[[1,1,6],[1,1,7],[1,2,4],[1,2,5],[1,2,7],[1,3,5],[1,3,6],[1,3,7],[1,6,6],[1,6,7],[1,7,7],[3,3,5],[3,3,7],[3,5,6],[3,5,7],[3,7,7],[7,7,7]].contains a)=true by decide) A h)
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp (show ([[1,1,6],[1,1,7],[1,2,4],[1,2,5],[1,2,7],[1,3,5],[1,3,6],[1,3,7],[1,6,6],[1,6,7],[1,7,7],[3,3,5],[3,3,7],[3,5,6],[3,5,7],[3,7,7],[7,7,7]]:List (List Nat)).all (fun a=>cubePriorityTypes.contains a)=true by decide) A h)

theorem cubePriority_lt (A:List Nat) (h:A∈canonRows3):cubePriority A<17:=by
  exact List.idxOf_lt_length_of_mem ((cubePriority_mem A).mpr h)

structure CubePairWitness where
  score:Nat
  rev:Bool
  p:List Nat

def cubePairDefault:CubePairWitness:=⟨17,false,[]⟩
def cubePairRows (m:Nat) (rev:Bool):List Nat:=
  if rev then rowMasksFromGraph ns333 (Graph.mk m 0 0) 1 0 else rowMasksFromGraph ns333 (Graph.mk m 0 0) 0 1

def cubePairEntryOK (m:Nat) (w:CubePairWitness):Bool:=
  let A:=permRowsFast w.p (cubePairRows m w.rev)
  w.score==17 || ((perms 3).contains w.p && cubePriorityTypes.contains A && w.score==cubePriority A)

def cubeMask (g:Graph) (k:Nat):Nat:=if k=0 then g.ab else if k=1 then g.bc else g.ca
def cubePairAxes (k:Nat) (rev:Bool):List Nat:=
  if k=0 then (if rev then [1,2,0] else [0,2,1]) else if k=1 then
    (if rev then [2,0,1] else [1,0,2]) else (if rev then [0,1,2] else [2,1,0])
def cubeIdPerms :List Nat×List Nat×List Nat:=([0,1,2],[0,1,2],[0,1,2])

theorem cubePairAxes_mem (k:Nat) (rev:Bool) (hk:k<3):cubePairAxes k rev∈axisPerms ns333:=by
  have h:k=0∨k=1∨k=2:=by omega
  rcases h with rfl|rfl|rfl <;> cases rev <;> decide

theorem cubePairAxes_orbit (g:Graph) (k:Nat) (rev:Bool) (hk:k<3):
    g.relabel ns333 (cubePairAxes k rev) cubeIdPerms∈g.orbit ns333:=by
  apply List.mem_flatMap.mpr
  exact ⟨cubePairAxes k rev,cubePairAxes_mem k rev hk,List.mem_map.mpr ⟨cubeIdPerms,by decide,rfl⟩⟩

theorem cubePairRows_axes (g:Graph) (k:Nat) (rev:Bool) (hk:k<3):
    rowMasksFromGraph ns333 (g.relabel ns333 (cubePairAxes k rev) cubeIdPerms) 0 2=
      cubePairRows (cubeMask g k) rev:=by
  have he (i j:Nat) (hi:i<3) (hj:j<3):
    (g.relabel ns333 (cubePairAxes k rev) cubeIdPerms).edge ns333 0 i 2 j=
    (Graph.mk (cubeMask g k) 0 0).edge ns333 (if rev then 1 else 0) i (if rev then 0 else 1) j:=by
    rw [Graph.relabel_edge ns333 g (cubePairAxes k rev) cubeIdPerms 0 i 2 j (by decide) (by decide) hi hj]
    have hp (i:Nat) (hi:i<3):([0,1,2]:List Nat)[i]?.getD absent=i:=by
      change ((List.range 3)[i]?).getD absent=i
      simp [List.getElem?_range hi]
    have h:k=0∨k=1∨k=2:=by omega
    rcases h with rfl|rfl|rfl <;> cases rev <;>
      simp [cubePairAxes,cubeIdPerms,permAxis,permAt,cubeMask,Graph.edge,ns333,Counts.size,hp i hi,hp j hj]
  cases rev <;> unfold cubePairRows rowMasksFromGraph <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply List.map_congr_left <;> intro i hi <;> congr 1 <;> apply List.map_congr_left <;> intro j hj <;>
    exact he i j (List.mem_range.mp hi) (List.mem_range.mp hj)
end M3Graph
#print axioms M3Graph.cubePairRows_axes
#print axioms M3Graph.cubePriority_mem
