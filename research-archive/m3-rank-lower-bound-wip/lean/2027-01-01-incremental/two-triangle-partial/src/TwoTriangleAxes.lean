import TwoTriangleLabels
import PhysicalNumbering
import AtomGraph

/-! Actual two-station frames in all three cyclic banks, all six axes
chosen on one exact tape. Native pairings recover the precise
triangular incidence without an arbitrary genericity assumption. -/
namespace M3TwoTriangle
open M3Graph M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
open M3Weighted233
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure TriangleAxes (F:StationFamilies I ns222) where
  S:TTape
  minimal:S.IsMinimal
  A:StationAxes 2 S.rotate (fun i=>F.supports 0 i)
  B:StationAxes 2 S.rotate.rotate (fun i=>F.supports 1 i)
  C:StationAxes 2 S (fun i=>F.supports 2 i)
  AC:∀i j:Fin 2,dotProduct (A.row i) (C.col j)=0↔
      keyEdges ns222 F.graph 0 i 2 j=false
  BA:∀i j:Fin 2,dotProduct (B.row i) (A.col j)=0↔
      keyEdges ns222 F.graph 1 i 0 j=false
  CB:∀i j:Fin 2,dotProduct (C.row i) (B.col j)=0↔
      keyEdges ns222 F.graph 2 i 1 j=false
  coverA:∀G:Finset I,CAtom S.rotate G→∃j:Fin 2,F.supports 0 j=G
  coverB:∀G:Finset I,CAtom S.rotate.rotate G→∃j:Fin 2,F.supports 1 j=G
  coverC:∀G:Finset I,CAtom S G→∃j:Fin 2,F.supports 2 j=G

noncomputable def triangleAxesOfNumbering {T:TTape} (N:PhysicalNumbering T ns222)
    (h:T.IsMinimal):TriangleAxes (K:=K) N.family:=by
  classical
  let R:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let fr:=R.val
  let F:=N.family
  let GA:Fin 2→Finset I:=fun i=>F.supports 0 i
  let GB:Fin 2→Finset I:=fun i=>F.supports 1 i
  let GC:Fin 2→Finset I:=fun i=>F.supports 2 i
  have hA:∀i,CAtom fr.T.rotate (GA i):=fun i=>fr.atomA i i.isLt
  have hB:∀i,CAtom fr.T.rotate.rotate (GB i):=fun i=>fr.atomK i i.isLt
  have hC:∀i,CAtom fr.T (GC i):=fun i=>fr.atomD i i.isLt
  let A:=axesOfAtoms fr.T.rotate GA hA
  let B:=axesOfAtoms fr.T.rotate.rotate GB hB
  let C:=axesOfAtoms fr.T GC hC
  refine ⟨fr.T,fr.minimal,A,B,C,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [station_pair_zero_iff fr.minimal.1 C A (fun k=>(hC k).1) j i]
    exact (fr.edgeMiss 0 2 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro i j
    rw [station_pair_zero_iff fr.minimal.1.rotate A B (fun k=>(hA k).1) j i]
    exact (fr.edgeMiss 1 0 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro i j
    let C':StationAxes 2 fr.T.rotate.rotate.rotate GC:=C
    have hh:=station_pair_zero_iff fr.minimal.1.rotate.rotate B C' (fun k=>(hB k).1) j i
    change dotProduct (C.row i) (B.col j)=0↔Disjoint (GC i) (GB j) at hh
    rw [hh]
    exact (fr.edgeMiss 2 1 i j (by decide) (by decide) (by decide) i.isLt j.isLt).symm
  · intro G hG
    obtain ⟨j,hj,hEq⟩:=R.property.1 G hG
    exact ⟨⟨j,hj⟩,hEq⟩
  · intro G hG
    obtain ⟨j,hj,hEq⟩:=R.property.2.1 G hG
    exact ⟨⟨j,hj⟩,hEq⟩
  · intro G hG
    obtain ⟨j,hj,hEq⟩:=R.property.2.2 G hG
    exact ⟨⟨j,hj⟩,hEq⟩

#print axioms triangleAxesOfNumbering
end M3TwoTriangle
