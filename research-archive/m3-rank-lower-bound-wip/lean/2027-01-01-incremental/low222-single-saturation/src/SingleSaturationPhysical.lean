import SingleSaturationFrame

open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Native M3Atoms M3High222
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}

theorem single_data11 :planeEightForced ⟨11,11,3⟩ 0 2 1=true∧
    (∀i:Fin 2,keyEdges ns222 ⟨11,11,3⟩ 1 i 2 1=true)∧
    (∀i:Fin 2,keyEdges ns222 ⟨11,11,3⟩ 0 i 2 1=false):=by decide

theorem single_data15 :planeEightForced ⟨15,11,1⟩ 2 0 1=true∧
    (∀i:Fin 2,keyEdges ns222 ⟨15,11,1⟩ 1 i 0 1=true)∧
    (∀i:Fin 2,keyEdges ns222 ⟨15,11,1⟩ 2 i 0 1=false):=by decide

set_option maxHeartbeats 1000000 in
theorem physical11_11_3_impossible (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨11,11,3⟩):False:=by
  classical
  let C:HighFrame (K:=K) N.family 0 2:=HighFrame.ofNumbering N h 0 2 (by decide) (by decide) (by decide)
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  let j:Fin (ns222.size 2):=⟨1,by decide⟩
  have hf:planeEightForced N.family.graph 0 2 j=true:=by rw [hg];exact single_data11.1
  obtain ⟨h8,_⟩:=plane8_actual C hI j (Or.inr hf)
  apply single_frame_impossible C hI21 (by decide) (by decide) j h8
  · intro i;rw [hg];exact single_data11.2.1 i
  · intro i;rw [hg];exact single_data11.2.2 i

set_option maxHeartbeats 1000000 in
theorem physical15_11_1_impossible (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨15,11,1⟩):False:=by
  classical
  let C:HighFrame (K:=K) N.family 2 0:=HighFrame.ofNumbering N h 2 0 (by decide) (by decide) (by decide)
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  let j:Fin (ns222.size 0):=⟨1,by decide⟩
  have hf:planeEightForced N.family.graph 2 0 j=true:=by rw [hg];exact single_data15.1
  obtain ⟨h8,_⟩:=plane8_actual C hI j (Or.inr hf)
  apply single_frame_impossible C hI21 (by decide) (by decide) j h8
  · intro i;rw [hg];exact single_data15.2.1 i
  · intro i;rw [hg];exact single_data15.2.2 i

#print axioms physical11_11_3_impossible
#print axioms physical15_11_1_impossible
end M3Single222
