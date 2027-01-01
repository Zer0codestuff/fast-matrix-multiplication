import PhysicalSetFamily
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- A numbering of *all* actual atom supports, allowing any of the six
physical cyclic/reflected orientations. The last field ensures that a
newly found atom really gives a new graph station, not an unlisted one. -/
structure PhysicalNumbering (T:Tape) (s:Counts) where
  family:StationFamilies I s
  tau:Nat→Nat
  valid:∀a<3,tau a<3
  injective:∀a b,a<3→b<3→tau a=tau b→a=b
  membership:∀a i,a<3→i<s.size a→family.supports a i∈physicalBanks T (tau a)
  cover:∀a<3,∀G∈physicalBanks T (tau a),∃i,i<s.size a∧family.supports a i=G

noncomputable def standardNumbering {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21):
    PhysicalNumbering T ⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩:=by
  refine ⟨actualStationFamilies h hI,id,fun a ha=>ha,fun a b ha hb he=>he,?_,?_⟩
  · intro a i ha hi
    exact (actualSetFamilies h hI).supports_mem a i ha hi
  · intro a ha G hG
    let F:=actualSetFamilies h hI
    change G∈F.banks a at hG
    have hm:G∈(List.range (F.banks a).card).map (fun i=>enumSet (F.banks a) i ∅):=by
      rw [enumSet_range]
      exact Finset.mem_toList.mpr hG
    obtain ⟨i,hi,he⟩:=List.mem_map.mp hm
    refine ⟨i,?_,he⟩
    change i<F.counts.size a
    rw [F.count_eq a ha]
    exact List.mem_range.mp hi

#print axioms standardNumbering
#check @PhysicalNumbering
#check @PhysicalNumbering.family
end M3Graph
