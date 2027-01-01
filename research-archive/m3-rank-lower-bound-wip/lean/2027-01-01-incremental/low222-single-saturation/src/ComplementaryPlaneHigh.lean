import SingleSaturationFrame

open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Integration M3High222 M3Weighted233
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}

theorem complementary15_data0 :
    (∀i:Fin 2,keyEdges ns222 ⟨15,10,3⟩ 0 i 2 0=true)∧
    (∀i:Fin 2,keyEdges ns222 ⟨15,10,3⟩ 1 i 2 0=false):=by decide

theorem complementary15_data1 :
    (∀i:Fin 2,keyEdges ns222 ⟨15,10,3⟩ 1 i 2 1=true)∧
    (∀i:Fin 2,keyEdges ns222 ⟨15,10,3⟩ 0 i 2 1=false):=by decide

theorem complementary15_plane0_not_eight (C:HighFrame (K:=K) F 1 2)
    (hI:Fintype.card I=21) (hg:F.graph=⟨15,10,3⟩): (C.fr.Wplane ⟨0,by decide⟩).card≠8:=by
  intro h8
  apply single_frame_impossible C hI (by decide) (by decide) ⟨0,by decide⟩ h8
  · intro i;rw [hg];exact complementary15_data0.1 i
  · intro i;rw [hg];exact complementary15_data0.2 i

theorem complementary15_plane1_not_eight (C:HighFrame (K:=K) F 0 2)
    (hI:Fintype.card I=21) (hg:F.graph=⟨15,10,3⟩): (C.fr.Wplane ⟨1,by decide⟩).card≠8:=by
  intro h8
  apply single_frame_impossible C hI (by decide) (by decide) ⟨1,by decide⟩ h8
  · intro i;rw [hg];exact complementary15_data1.1 i
  · intro i;rw [hg];exact complementary15_data1.2 i

#print axioms complementary15_data0
#print axioms complementary15_data1
#print axioms complementary15_plane0_not_eight
#print axioms complementary15_plane1_not_eight
end M3Single222
