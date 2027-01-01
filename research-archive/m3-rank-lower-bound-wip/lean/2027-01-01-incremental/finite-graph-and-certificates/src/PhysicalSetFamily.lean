import PhysicalSetLemmas
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

noncomputable def physicalBanks (T:Tape) (a:Nat):Finset (Finset I) :=
  if a=0 then cAtoms T.rotate else if a=1 then cAtoms T.rotate.rotate else cAtoms T

theorem physicalBanks_frame {T:Tape} (h:T.IsMinimal) (a b c:Nat) (ha:a<3) (hb:b<3) (hc:c<3)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c):∃ S:Tape,S.IsMinimal ∧
      physicalBanks T a=cAtoms S.rotate ∧ physicalBanks T b=cAtoms S.rotate.rotate ∧ physicalBanks T c=cAtoms S:=by
  have ha':a=0∨a=1∨a=2:=by omega
  have hb':b=0∨b=1∨b=2:=by omega
  have hc':c=0∨c=1∨c=2:=by omega
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;> rcases hc' with rfl|rfl|rfl <;> try contradiction
  · exact ⟨T,h,rfl,rfl,rfl⟩
  · exact ⟨T.reverse.rotate.rotate,minimal_rotate (minimal_rotate (minimal_reverse h)),by simp [physicalBanks,rotate_three,cAtoms_reverse],by simp [physicalBanks,rotate_three,cAtoms_reverse_rotate],by simp [physicalBanks,cAtoms_reverse_rotate_rotate]⟩
  · exact ⟨T.reverse.rotate,minimal_rotate (minimal_reverse h),by simp [physicalBanks,cAtoms_reverse_rotate_rotate],by simp [physicalBanks,rotate_three,cAtoms_reverse],by simp [physicalBanks,cAtoms_reverse_rotate]⟩
  · exact ⟨T.rotate,minimal_rotate h,by simp [physicalBanks],by simp [physicalBanks,rotate_three],by simp [physicalBanks]⟩
  · exact ⟨T.rotate.rotate,minimal_rotate (minimal_rotate h),by simp [physicalBanks,rotate_three],by simp [physicalBanks,rotate_three],by simp [physicalBanks]⟩
  · exact ⟨T.reverse,minimal_reverse h,by simp [physicalBanks,cAtoms_reverse_rotate],by simp [physicalBanks,cAtoms_reverse_rotate_rotate],by simp [physicalBanks,cAtoms_reverse]⟩

theorem physicalBanks_pair {T:Tape} (h:T.IsMinimal) (a b:Nat) (ha:a<3) (hb:b<3) (hab:a≠b):
    ∃ S:Tape,S.IsMinimal ∧ physicalBanks T a=cAtoms S.rotate ∧ physicalBanks T b=cAtoms S:=by
  have hsum:a+b≤3:=by omega
  obtain ⟨S,hS,hA,hB,hC⟩:=physicalBanks_frame h a (3-a-b) b ha (by omega) hb (by omega) hab (by omega)
  exact ⟨S,hS,hA,hC⟩

noncomputable def actualSetFamilies {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21):SetFamilies I := by
  classical
  refine ⟨physicalBanks T,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha G hG
    have ha':a=0∨a=1∨a=2:=by omega
    rcases ha' with rfl|rfl|rfl <;> exact ((mem_cAtoms _ _).mp hG).1
  · intro a ha G hG H hH hn
    have h':a=0∨a=1∨a=2:=by omega
    rcases h' with rfl|rfl|rfl
    · exact distinct_atoms_disjoint (minimal_rotate h) (by simp) (strong_pointCapacity h.1.rotate (by simp) (by simp) (by simp) hI) ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hH) hn
    · exact distinct_atoms_disjoint (minimal_rotate (minimal_rotate h)) (by simp) (strong_pointCapacity h.1.rotate.rotate (by simp) (by simp) (by simp) hI) ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hH) hn
    · exact distinct_atoms_disjoint h (by simp) (strong_pointCapacity h.1 (by simp) (by simp) (by simp) hI) ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hH) hn
  · intro a b ha hb hab G hG H hH
    obtain ⟨S,hS,hA,hB⟩:=physicalBanks_pair h a b ha hb hab
    rw [hA] at hG; rw [hB] at hH
    rw [Finset.inter_comm]
    exact opposite_atom_inter_card_le_one hS.1 (by simp) (by simp) ((mem_cAtoms _ _).mp hH) ((mem_cAtoms _ _).mp hG)
  · intro a b c ha hb hc hab hac hbc G hG H hH J hJ gh gj hj
    obtain ⟨S,hS,hA,hB,hC⟩:=physicalBanks_frame h a b c ha hb hc hab hac hbc
    rw [hA] at hG;rw [hB] at hH;rw [hC] at hJ
    exact atomTriangle_sets hS.1 ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hH) ((mem_cAtoms _ _).mp hJ) gh gj hj
  · intro a b ha hb hab G hG
    obtain ⟨S,hS,hA,hB⟩:=physicalBanks_pair h a b ha hb hab
    rw [hA] at hG;rw [hB]
    have hp:=strong_pointCapacity hS.1 (by simp) (by simp) (by simp) hI
    have hpl:=sharp_planeCapacity hS.1 (by simp) (by simp) (by simp) hI
    have hh:=atom_missed_count_le_two hS (by simp) (by simp) hp hpl ((mem_cAtoms _ _).mp hG)
    simpa [disjoint_comm] using hh
  · intro a b ha hb hab G hG G' hG' H hH H' hH' hn hh1 hh2 hh3 hh4
    obtain ⟨S,hS,hA,hB⟩:=physicalBanks_pair h a b ha hb hab
    rw [hA] at hG hG';rw [hB] at hH hH'
    exact twoMiss_sets hS hI ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hG') ((mem_cAtoms _ _).mp hH) ((mem_cAtoms _ _).mp hH') hn hh1 hh2 hh3 hh4
  · intro a b c ha hb hc hab hac hbc G hG H hH hcommon hfull
    rcases hfull with hfull|hfull
    · obtain ⟨S,hS,hA,hB,hC⟩:=physicalBanks_frame h a b c ha hb hc hab hac hbc
      rw [hA] at hG;rw [hB] at hH;rw [hC] at hcommon hfull
      exact fullForce_sets hS hI ((mem_cAtoms _ _).mp hG) ((mem_cAtoms _ _).mp hH) hcommon hfull
    · obtain ⟨S,hS,hA,hB,hC⟩:=physicalBanks_frame h b a c hb ha hc hab.symm hbc hac
      rw [hB] at hG;rw [hA] at hH;rw [hC] at hcommon hfull
      rw [Finset.inter_comm]
      exact fullForce_sets hS hI ((mem_cAtoms _ _).mp hH) ((mem_cAtoms _ _).mp hG) (by simpa [and_comm] using hcommon) hfull

noncomputable def actualStationFamilies {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21):
    StationFamilies I ⟨(cAtoms T.rotate).card,(cAtoms T.rotate.rotate).card,(cAtoms T).card⟩ :=
  (actualSetFamilies h hI).numbered

#print axioms actualStationFamilies
end M3Graph
