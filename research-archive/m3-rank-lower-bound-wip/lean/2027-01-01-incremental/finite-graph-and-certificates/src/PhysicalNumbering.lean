import PhysicalNumberingBase
set_option warningAsError true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace PhysicalNumbering
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {s:Counts}

noncomputable def relabel (N:PhysicalNumbering (K:=K) (I:=I) T s) (ax:List Nat) (ps:List Nat×List Nat×List Nat)
    (hax:ax∈axisPerms s) (hps:ps∈permutations s):PhysicalNumbering (K:=K) (I:=I) T s:=by
  exact {
    family:=N.family.relabel ax ps hax hps
    tau:=N.tau ∘ permAxis ax
    valid:=fun a ha=>N.valid _ (StationFamilies.axis_valid s ax hax a ha)
    injective:=fun a b ha hb he=>StationFamilies.axis_inj s ax hax a b ha hb
      (N.injective _ _ (StationFamilies.axis_valid s ax hax a ha) (StationFamilies.axis_valid s ax hax b hb) he)
    membership:=fun a i ha hi=>N.membership _ _ (StationFamilies.axis_valid s ax hax a ha)
      (StationFamilies.relabel_index_valid s ax ps hax hps a i ha hi)
    cover:=by
      intro a ha G hG
      obtain ⟨i,hi,he⟩:=N.cover (permAxis ax a) (StationFamilies.axis_valid s ax hax a ha) G hG
      have hi':i<s.size a:=by rw [←StationFamilies.axis_size s ax hax a ha];exact hi
      have hm:i∈(vertices s a).map (permAt ps a):=by
        rw [StationFamilies.permAt_range_map s ps hps a ha]
        exact (permBank_sound s ps hps a ha).mem_iff.mpr (List.mem_range.mpr hi')
      obtain ⟨j,hj,hje⟩:=List.mem_map.mp hm
      refine ⟨j,List.mem_range.mp hj,?_⟩
      change N.family.supports (permAxis ax a) (permAt ps a j)=G
      rw [hje,he]
  }

theorem orbit_has_numbering (N:PhysicalNumbering (K:=K) (I:=I) T s) (g:Graph) (hg:g∈(Graph.orbit s N.family.graph)):
    ∃N':PhysicalNumbering (K:=K) (I:=I) T s,N'.family.graph=g:=by
  obtain ⟨ax,hax,hg⟩:=List.mem_flatMap.mp hg
  obtain ⟨ps,hps,he⟩:=List.mem_map.mp hg
  exact ⟨N.relabel ax ps hax hps,(N.family.relabel_graph ax ps hax hps).trans he⟩

theorem physical_frame (N:PhysicalNumbering (K:=K) (I:=I) T s) (h:T.IsMinimal) (a b c:Nat) (ha:a<3) (hb:b<3) (hc:c<3)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c):∃S:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I,S.IsMinimal ∧
      physicalBanks T (N.tau a)=cAtoms S.rotate ∧ physicalBanks T (N.tau b)=cAtoms S.rotate.rotate ∧ physicalBanks T (N.tau c)=cAtoms S:=
  physicalBanks_frame h _ _ _ (N.valid a ha) (N.valid b hb) (N.valid c hc)
    (fun he=>hab (N.injective a b ha hb he)) (fun he=>hac (N.injective a c ha hc he)) (fun he=>hbc (N.injective b c hb hc he))

end PhysicalNumbering
#print axioms standardNumbering
#print axioms PhysicalNumbering.orbit_has_numbering
end M3Graph
