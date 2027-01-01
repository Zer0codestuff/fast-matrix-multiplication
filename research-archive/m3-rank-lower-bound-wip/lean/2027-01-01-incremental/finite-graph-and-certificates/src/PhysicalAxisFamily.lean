import PhysicalAxisOK
import PhysicalNumbering
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace PhysicalNumbering
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {s:Counts}
noncomputable def axisFrameWithCover (N:PhysicalNumbering T s) (h:T.IsMinimal) (k d:Nat)
    (hk:k<3) (hd:d<3) (hkd:k≠d):
    {fr:AnnPhysicalFrame (K:=K) N.family k d //
      (∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧N.family.supports (3-k-d) i=G) ∧
      (∀G:Finset I,CAtom fr.T.rotate.rotate G→∃i,i<s.size k∧N.family.supports k i=G) ∧
      (∀G:Finset I,CAtom fr.T G→∃i,i<s.size d∧N.family.supports d i=G)}:=by
  classical
  have ha:3-k-d<3:=by omega
  have hak:3-k-d≠k:=by omega
  have had:3-k-d≠d:=by omega
  let hex:=N.physical_frame h (3-k-d) k d ha hk hd hak had hkd
  let S:=Classical.choose hex
  have hS:= (Classical.choose_spec hex).1
  have hA:= (Classical.choose_spec hex).2.1
  have hK:= (Classical.choose_spec hex).2.2.1
  have hD:= (Classical.choose_spec hex).2.2.2
  refine ⟨⟨S,hS,hk,hd,hkd,?_,?_,?_⟩,?_⟩
  · intro i hi
    apply (mem_cAtoms _ _).mp
    rw [←hK]
    exact N.membership k i hk hi
  · intro i hi
    apply (mem_cAtoms _ _).mp
    rw [←hD]
    exact N.membership d i hd hi
  · intro i hi
    apply (mem_cAtoms _ _).mp
    rw [←hA]
    exact N.membership (3-k-d) i ha hi
  · refine ⟨?_,?_,?_⟩
    · intro G hG
      apply N.cover (3-k-d) ha G
      rw [hA]
      exact (mem_cAtoms _ _).mpr hG
    · intro G hG
      apply N.cover k hk G
      rw [hK]
      exact (mem_cAtoms _ _).mpr hG
    · intro G hG
      apply N.cover d hd G
      rw [hD]
      exact (mem_cAtoms _ _).mpr hG

noncomputable def axisFrame (N:PhysicalNumbering T s) (h:T.IsMinimal) (k d:Nat)
    (hk:k<3) (hd:d<3) (hkd:k≠d):AnnPhysicalFrame (K:=K) N.family k d:=
  (N.axisFrameWithCover h k d hk hd hkd).val

theorem axisFrame_coverA (N:PhysicalNumbering T s) (h:T.IsMinimal) (k d:Nat)
    (hk:k<3) (hd:d<3) (hkd:k≠d):
    ∀G:Finset I,CAtom (N.axisFrame h k d hk hd hkd).T.rotate G→∃i,i<s.size (3-k-d)∧N.family.supports (3-k-d) i=G:=
  (N.axisFrameWithCover h k d hk hd hkd).property.1

noncomputable def axisWitness (N:PhysicalNumbering T s) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,s.size a≤5):AxisWitness (N.family.literal hs):=by
  refine ⟨?_,?_,?_⟩
  · intro k d hk hd hkd x
    exact (N.axisFrame h k d hk hd hkd).slotAnnOK_actual hI hs x
  · intro k d hk hd hkd j hj
    exact (N.axisFrame h k d hk hd hkd).ann_plane_cap hI hs ⟨j,hj⟩
  · intro k d hk hd hkd i hi j hj hn
    exact (N.axisFrame h k d hk hd hkd).ann_pair_cap hI hs ⟨i,hi⟩ ⟨j,hj⟩ (fun he=>hn (congrArg Fin.val he))

theorem axisOK (N:PhysicalNumbering T s) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,s.size a≤5):Signal.axisOK Ops.bool s (keyEdges s N.family.graph)=true:=
  (N.axisWitness h hI hs).axisOK_true N.family.graph_bounded hs

end PhysicalNumbering

noncomputable def axisFrame_actual {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21) (k d:Nat)
    (hk:k<3) (hd:d<3) (hkd:k≠d):AnnPhysicalFrame (K:=K) (actualStationFamilies h hI) k d:=
  (standardNumbering h hI).axisFrame h k d hk hd hkd

noncomputable def actualAxisWitness {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,(⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩:Counts).size a≤5):
    AxisWitness ((actualStationFamilies h hI).literal hs):=by
  refine ⟨?_,?_,?_⟩
  · intro k d hk hd hkd x
    exact (axisFrame_actual h hI k d hk hd hkd).slotAnnOK_actual hI hs x
  · intro k d hk hd hkd j hj
    exact (axisFrame_actual h hI k d hk hd hkd).ann_plane_cap hI hs ⟨j,hj⟩
  · intro k d hk hd hkd i hi j hj hn
    exact (axisFrame_actual h hI k d hk hd hkd).ann_pair_cap hI hs ⟨i,hi⟩ ⟨j,hj⟩ (fun he=>hn (congrArg Fin.val he))

theorem actual_axisOK {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,(⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩:Counts).size a≤5):
    Signal.axisOK Ops.bool ⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩ (keyEdges ⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩ (actualStationFamilies h hI).graph)=true:=
  (actualAxisWitness h hI hs).axisOK_true (actualStationFamilies h hI).graph_bounded hs

#print axioms actual_axisOK
end M3Graph
