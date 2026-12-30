import BPlanePhysicalFamily
import PhysicalBroadPartial

/-! Canonical source body: HighPhysicalFrame -/

/-! Keep the two physical saturation witnesses on exactly the same
tape, related by reversible transpose/cyclic orientations, rather
than separately choosing unrelated physical frames. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure HighFrame (F:StationFamilies I ns222) (k d:Nat) where
  fr:AnnPhysicalFrame (K:=K) F k d
  coverA:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<ns222.size (3-k-d)∧F.supports (3-k-d) i=G
  coverB:∀G:Finset I,CAtom fr.T.rotate.rotate G→∃i,i<ns222.size k∧F.supports k i=G
  coverC:∀G:Finset I,CAtom fr.T G→∃i,i<ns222.size d∧F.supports d i=G

noncomputable def HighFrame.ofNumbering {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (k d:Nat) (hk:k<3) (hd:d<3) (hne:k≠d):HighFrame (K:=K) N.family k d:=
  ⟨(N.axisFrameWithCover h k d hk hd hne).val,
    (N.axisFrameWithCover h k d hk hd hne).property.1,
    (N.axisFrameWithCover h k d hk hd hne).property.2.1,
    (N.axisFrameWithCover h k d hk hd hne).property.2.2⟩

variable {F:StationFamilies I ns222} {k d:Nat}

noncomputable def HighFrame.rotate (C:HighFrame (K:=K) F k d):HighFrame (K:=K) F d (3-k-d):=by
  let fr:=C.fr
  have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd
  have he:3-d-(3-k-d)=k:=by omega
  let T:=fr.T.rotate
  let R:AnnPhysicalFrame (K:=K) F d (3-k-d):={
    T:=T,minimal:=minimal_rotate fr.minimal,hk:=hd,hd:=by omega,hkd:=by omega,
    atomK:=by intro i hi;change CAtom fr.T (F.supports d i);exact fr.atomD i hi,
    atomD:=by intro i hi;exact fr.atomA i hi,
    atomA:=by intro i hi;rw [he] at hi ⊢;exact fr.atomK i hi }
  refine ⟨R,?_,?_,?_⟩
  · intro G hG
    rw [he]
    exact C.coverB G hG
  · intro G hG
    exact C.coverC G hG
  · intro G hG
    exact C.coverA G hG

noncomputable def HighFrame.reverse (C:HighFrame (K:=K) F k d):HighFrame (K:=K) F k (3-k-d):=by
  let fr:=C.fr
  have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd
  have he:3-k-(3-k-d)=d:=by omega
  let R:AnnPhysicalFrame (K:=K) F k (3-k-d):={
    T:=fr.T.reverse,minimal:=minimal_reverse fr.minimal,hk:=hk,hd:=by omega,hkd:=by omega,
    atomK:=by
      intro i hi
      apply (mem_cAtoms _ _).mp
      rw [cAtoms_reverse_rotate_rotate]
      exact (mem_cAtoms _ _).mpr (fr.atomK i hi),
    atomD:=by
      intro i hi
      apply (mem_cAtoms _ _).mp
      rw [cAtoms_reverse]
      exact (mem_cAtoms _ _).mpr (fr.atomA i hi),
    atomA:=by
      intro i hi
      rw [he] at hi ⊢
      apply (mem_cAtoms _ _).mp
      rw [cAtoms_reverse_rotate]
      exact (mem_cAtoms _ _).mpr (fr.atomD i hi) }
  refine ⟨R,?_,?_,?_⟩
  · intro G hG
    rw [he]
    apply C.coverC G
    apply (mem_cAtoms _ _).mp
    rw [←cAtoms_reverse_rotate]
    exact (mem_cAtoms _ _).mpr hG
  · intro G hG
    apply C.coverB G
    apply (mem_cAtoms _ _).mp
    rw [←cAtoms_reverse_rotate_rotate]
    exact (mem_cAtoms _ _).mpr hG
  · intro G hG
    apply C.coverA G
    apply (mem_cAtoms _ _).mp
    rw [←cAtoms_reverse]
    exact (mem_cAtoms _ _).mpr hG

#print axioms HighFrame.ofNumbering
#print axioms HighFrame.rotate
#print axioms HighFrame.reverse
end M3High222
