import CHigh222Proof05
import CHigh222Proof19

/-! Canonical source body: High222Physical -/

/-! Three exact physical high222 residual exclusions. Each finite
witness is checked from the actual physical numbering; the two
saturated splits are taken on related orientations of one tape. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

variable {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)}

set_option maxHeartbeats 1000000 in
theorem physical14_11_1_impossible (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨14,11,1⟩):False:=by
  classical
  let F:=N.family
  let C:HighFrame (K:=K) F 2 0:=HighFrame.ofNumbering N h 2 0 (by decide) (by decide) (by decide)
  let D:HighFrame (K:=K) F 0 2:=C.reverse.rotate.rotate
  let S:=C.fr.T.rotate.rotate
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  have hAssigned:(assignedLabels F).card=11:=assigned_card F (by rw [show F.graph=⟨14,11,1⟩ from hg];exact data14.1)
  let i:Fin (ns222.size 0):=⟨1,by decide⟩
  let j:Fin (ns222.size 2):=⟨1,by decide⟩
  have hCondC:planeEightForced F.graph 2 0 i=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨14,11,1⟩ from hg];exact data14.2.1
  have hCondD:planeEightForced F.graph 0 2 j=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨14,11,1⟩ from hg];exact data14.2.2.1
  obtain ⟨h8C,hAssC⟩:=plane8_actual C hI i (Or.inr hCondC)
  obtain ⟨h8D,hAssD⟩:=plane8_actual D hI j (Or.inr hCondD)
  have hPartC:=plane_station_partition C i hAssigned h8C hAssC
  have hPartD:=plane_station_partition D j hAssigned h8D hAssD
  let PC:=highSplit C hI21 i h8C
  let PD:=highSplit D hI21 j h8D
  have hSame:PC.group 0∪PC.group 1=PD.group 0∪PD.group 1:=by
    ext x
    exact (highSplit_exterior C i hI21 h8C hPartC x).trans (highSplit_exterior D j hI21 h8D hPartD x).symm
  let q:=C.fr.dcol i
  let p:=C.fr.drow i
  let s:=D.fr.dcol j
  let a:=D.fr.drow j
  have hCf:=C.fr.d_facts i
  have hDf:=D.fr.d_facts j
  have hA3:(activeSlice S.rotate (Matrix.vecMulVec q p)).card=3:=by
    change (activeSlice C.fr.T (Matrix.vecMulVec q p)).card=3
    rw [hCf.2.2];exact F.size3 0 i (by decide) i.isLt
  have hC3:(activeSlice S.reverse.rotate (Matrix.vecMulVec s a)).card=3:=by
    change (activeSlice D.fr.T (Matrix.vecMulVec s a)).card=3
    rw [hDf.2.2];exact F.size3 2 j (by decide) j.isLt
  have hdisA:Disjoint (F.supports 0 i) (F.supports 2 j):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hhit: keyEdges ns222 F.graph 0 i 2 j=true:=(C.fr.edgeHit 0 2 i j (by decide) (by decide) (by decide) i.isLt j.isLt).mpr
      ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩
    rw [show F.graph=⟨14,11,1⟩ from hg] at hhit
    exact Bool.false_ne_true (data14.2.2.2.symm.trans hhit)
  have hdis:Disjoint (activeSlice S.rotate (Matrix.vecMulVec q p)) (activeSlice S.reverse.rotate (Matrix.vecMulVec s a)):=by
    change Disjoint (activeSlice C.fr.T (Matrix.vecMulVec q p)) (activeSlice D.fr.T (Matrix.vecMulVec s a))
    rwa [hCf.2.2,hDf.2.2]
  have hdis0:Disjoint (activeSlice S.rotate (Matrix.vecMulVec q p)) (activeSlice S (Matrix.vecMulVec a s)):=by
    rw [←activeSlice_reverse_rotate_outer S a s];exact hdis
  have hC03:(activeSlice S (Matrix.vecMulVec a s)).card=3:=by
    rw [←activeSlice_reverse_rotate_outer S a s];exact hC3
  have hpa:dotProduct p a=0:=(opposite_pairing_zero_iff_disjoint C.fr.minimal.1.rotate.rotate q p a s
    hCf.1 hDf.2.1 hDf.1 (by simp) hC03).mpr hdis0
  exact zero_double_split_impossible (minimal_rotate (minimal_rotate C.fr.minimal)) hI q p a s hCf.1 hCf.2.1 hDf.2.1 hDf.1 hpa
    (C.fr.Wplane i) (D.fr.Wplane j) h8C (fun x hx=>(C.fr.Wplane_mem x i).mp hx)
    (fun x hx=>(D.fr.Wplane_mem x j).mp hx) hA3 hC3 hdis PC PD hSame

set_option maxHeartbeats 1000000 in
theorem physical7_10_3_impossible (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨7,10,3⟩):False:=by
  classical
  let F:=N.family
  let C:HighFrame (K:=K) F 1 2:=HighFrame.ofNumbering N h 1 2 (by decide) (by decide) (by decide)
  let D:HighFrame (K:=K) F 0 2:=C.reverse.rotate
  let S:=C.fr.T
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  have hAssigned:(assignedLabels F).card=11:=assigned_card F (by rw [show F.graph=⟨7,10,3⟩ from hg];exact data7.1)
  let i:Fin (ns222.size 2):=⟨0,by decide⟩
  let j:Fin (ns222.size 2):=⟨1,by decide⟩
  have hCondC:planeEightForced F.graph 1 2 i=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨7,10,3⟩ from hg];exact data7.2.1
  have hCondD:planeEightForced F.graph 0 2 j=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨7,10,3⟩ from hg];exact data7.2.2
  obtain ⟨h8C,hAssC⟩:=plane8_actual C hI i (Or.inr hCondC)
  obtain ⟨h8D,hAssD⟩:=plane8_actual D hI j (Or.inr hCondD)
  have hPartC:=plane_station_partition C i hAssigned h8C hAssC
  have hPartD:=plane_station_partition D j hAssigned h8D hAssD
  let PC:=highSplit C hI21 i h8C
  let PD:=highSplit D hI21 j h8D
  have hSame:PC.group 0∪PC.group 1=PD.group 0∪PD.group 1:=by
    ext x;exact (highSplit_exterior C i hI21 h8C hPartC x).trans (highSplit_exterior D j hI21 h8D hPartD x).symm
  let a₀:=C.fr.dcol i
  let r₀:=C.fr.drow i
  let r₁:=D.fr.dcol j
  let a₁:=D.fr.drow j
  have hCf:=C.fr.d_facts i
  have hDf:=D.fr.d_facts j
  have h3:(activeSlice S (Matrix.vecMulVec a₀ r₀)).card=3:=by
    rw [hCf.2.2];exact F.size3 2 i (by decide) i.isLt
  have h3':(activeSlice S (Matrix.vecMulVec a₁ r₁)).card=3:=by
    rw [←activeSlice_reverse_rotate_outer S a₁ r₁]
    change (activeSlice D.fr.T (Matrix.vecMulVec r₁ a₁)).card=3
    rw [hDf.2.2];exact F.size3 2 j (by decide) j.isLt
  have hdis:Disjoint (activeSlice S (Matrix.vecMulVec a₀ r₀)) (activeSlice S (Matrix.vecMulVec a₁ r₁)):=by
    rw [←activeSlice_reverse_rotate_outer S a₁ r₁]
    change Disjoint (activeSlice C.fr.T (Matrix.vecMulVec a₀ r₀)) (activeSlice D.fr.T (Matrix.vecMulVec r₁ a₁))
    rw [hCf.2.2,hDf.2.2]
    exact F.disjoint 2 i j (by decide) i.isLt j.isLt (by decide)
  exact four_double_split_impossible C.fr.minimal.1 hI a₀ r₀ a₁ r₁ hCf.1 hCf.2.1 hDf.2.1 hDf.1
    (C.fr.Wplane i) (D.fr.Wplane j) (fun x hx=>(C.fr.Wplane_mem x i).mp hx)
    (fun x hx=>(D.fr.Wplane_mem x j).mp hx) h3 h3' hdis PC PD hSame

set_option maxHeartbeats 1000000 in
theorem physical10_11_3_impossible (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨10,11,3⟩):False:=by
  classical
  let F:=N.family
  let C:HighFrame (K:=K) F 0 1:=HighFrame.ofNumbering N h 0 1 (by decide) (by decide) (by decide)
  let D:HighFrame (K:=K) F 0 2:=C.reverse
  let S:=C.fr.T.rotate
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  have hAssigned:(assignedLabels F).card=11:=assigned_card F (by rw [show F.graph=⟨10,11,3⟩ from hg];exact data10.1)
  let i:Fin (ns222.size 1):=⟨0,by decide⟩
  let j:Fin (ns222.size 2):=⟨1,by decide⟩
  have hCondC:planeEightKnown F.graph 0 1 i=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨10,11,3⟩ from hg];exact data10.2.1
  have hCondD:planeEightKnown F.graph 0 2 j=true:=by
    dsimp only [i,j]
    rw [show F.graph=⟨10,11,3⟩ from hg];exact data10.2.2.1
  obtain ⟨h8C,hAssC⟩:=plane8_actual C hI i (Or.inl hCondC)
  obtain ⟨h8D,hAssD⟩:=plane8_actual D hI j (Or.inl hCondD)
  have hPartC:=plane_station_partition C i hAssigned h8C hAssC
  have hPartD:=plane_station_partition D j hAssigned h8D hAssD
  let PC:=highSplit C hI21 i h8C
  let PD:=highSplit D hI21 j h8D
  have hSame:PC.group 0∪PC.group 1=PD.group 0∪PD.group 1:=by
    ext x;exact (highSplit_exterior C i hI21 h8C hPartC x).trans (highSplit_exterior D j hI21 h8D hPartD x).symm
  let t:=C.fr.dcol i
  let r:=C.fr.drow i
  let s:=D.fr.dcol j
  let a:=D.fr.drow j
  have hCf:=C.fr.d_facts i
  have hDf:=D.fr.d_facts j
  have h3:(activeSlice S.rotate.rotate (Matrix.vecMulVec t r)).card=3:=by
    change (activeSlice C.fr.T (Matrix.vecMulVec t r)).card=3
    rw [hCf.2.2];exact F.size3 1 i (by decide) i.isLt
  have h3':(activeSlice S.reverse.rotate (Matrix.vecMulVec s a)).card=3:=by
    change (activeSlice D.fr.T (Matrix.vecMulVec s a)).card=3
    rw [hDf.2.2];exact F.size3 2 j (by decide) j.isLt
  exact point_double_split_impossible C.fr.minimal.1.rotate hI t r s a hCf.1 hCf.2.1 hDf.1 hDf.2.1
    (C.fr.Wplane i) (D.fr.Wplane j) (fun x hx=>(C.fr.Wplane_mem x i).mp hx)
    (fun x hx=>(D.fr.Wplane_mem x j).mp hx) h3 h3' PC PD hSame

#print axioms physical14_11_1_impossible
#print axioms physical7_10_3_impossible
#print axioms physical10_11_3_impossible
end M3High222
