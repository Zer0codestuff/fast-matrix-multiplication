import TwinGraphLabels
import TwinTerminal
import Mathlib.Tactic.Tauto

/-! Transfer exact finite predicates to the physical tape, using the
proved AnnPhysicalFrame annihilator directions in both orientations. -/
open scoped Matrix BigOperators
namespace M3Twin
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

noncomputable def reverse_ann_frame
    {F:StationFamilies I ns223} {k d:Nat}
    (fr:AnnPhysicalFrame (K:=K) F k d) :
    AnnPhysicalFrame (K:=K) F k (3-k-d) := by
  have hk:=fr.hk
  have hd:=fr.hd
  have hkd:=fr.hkd
  refine ⟨fr.T.reverse,minimal_reverse fr.minimal,hk,by omega,by omega,?_,?_,?_⟩
  · intro j hj
    apply (mem_cAtoms _ _).mp
    rw [cAtoms_reverse_rotate_rotate]
    exact (mem_cAtoms _ _).mpr (fr.atomK j hj)
  · intro j hj
    apply (mem_cAtoms _ _).mp
    rw [cAtoms_reverse]
    exact (mem_cAtoms _ _).mpr (fr.atomA j hj)
  · intro j hj
    have he:3-k-(3-k-d)=d:=by omega
    rw [he] at hj ⊢
    apply (mem_cAtoms _ _).mp
    rw [cAtoms_reverse_rotate]
    exact (mem_cAtoms _ _).mpr (fr.atomD j hj)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem twin_numbering_impossible
    {T:Tape} (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I=21)
    (k d:Nat) (hk:k<3) (hd:d<3) (hkd:k≠d)
    (cidx:Fin (ns223.size d)) (aidx:Fin (ns223.size (3-k-d)))
    (bidx:Fin 2→Fin (ns223.size k))
    (hHit:keyEdges ns223 N.family.graph (3-k-d) aidx d cidx=true)
    (hC:((baseLabels ns223 N.family.graph++singleCompletion ns223 N.family.graph).filter
      (fun l=>annTest ns223 N.family.graph l k d cidx)).length=8)
    (hA:((baseLabels ns223 N.family.graph++singleCompletion ns223 N.family.graph).filter
      (fun l=>annTest ns223 N.family.graph l k (3-k-d) aidx)).length=8)
    (hOK:(twinLabelList N.family.graph).all
      (twinLabelOK N.family.graph k d (3-k-d) cidx aidx (bidx 0) (bidx 1))=true) : False := by
  classical
  let F:=N.family
  let cfr:=N.axisFrame h k d hk hd hkd
  let afr:=reverse_ann_frame cfr
  let S:=cfr.T
  let a:=cfr.dcol cidx
  let r:=cfr.drow cidx
  let p:=afr.dcol aidx
  let q:=afr.drow aidx
  let t:=fun j=>cfr.kcol (bidx j)
  let b:=fun j=>cfr.krow (bidx j)
  let IC:=actualAnnLabels (F.literal sizes223) k d cidx
  let IA:=actualAnnLabels (F.literal sizes223) k (3-k-d) aidx
  have hCf:=cfr.d_facts cidx
  have hAf:=afr.d_facts aidx
  have hAeq:activeSlice S.rotate (Matrix.vecMulVec q p)=F.supports (3-k-d) aidx:=by
    rw [←reverse_outer_slice];exact hAf.2.2
  have hCeq:activeSlice S (Matrix.vecMulVec a r)=F.supports d cidx:=hCf.2.2
  have hBeq (j:Fin 2):activeSlice S.rotate.rotate (Matrix.vecMulVec (t j) (b j))=F.supports k (bidx j):=
    (cfr.k_facts (bidx j)).2.2
  have hOKi (i:I):twinLabelOK F.graph k d (3-k-d) cidx aidx (bidx 0) (bidx 1) (F.label i)=true :=
    List.all_eq_true.mp hOK _ (label_in_twinList F i)
  have hc_assigned (i:I) (hi:annTest ns223 F.graph (F.label i) k d cidx=true):assigned ns223 (F.label i)=true:=by
    have hh:=hOKi i
    simpa [twinLabelOK,hi] using (show (!annTest ns223 F.graph (F.label i) k d cidx ||
      assigned ns223 (F.label i))=true from by
        unfold twinLabelOK at hh
        simp only [Bool.and_eq_true] at hh
        tauto)
  have ha_assigned (i:I) (hi:annTest ns223 F.graph (F.label i) k (3-k-d) aidx=true):assigned ns223 (F.label i)=true:=by
    have hh:=hOKi i
    simpa [hi] using (show (!annTest ns223 F.graph (F.label i) k (3-k-d) aidx ||
      assigned ns223 (F.label i))=true from by
        unfold twinLabelOK at hh
        simp only [Bool.and_eq_true] at hh
        tauto)
  have hIC8:IC.card=8:=(count_predicate_actual F _ hc_assigned).trans hC
  have hIA8:IA.card=8:=(count_predicate_actual F _ ha_assigned).trans hA
  have hCmem(i:I):i∈activeSlice S (Matrix.vecMulVec a r)↔labAt (F.label i) d=cidx:=by
    rw [hCeq];exact (F.label_mem sizes223 d cidx i hd cidx.isLt).symm
  have hAmem(i:I):i∈activeSlice S.rotate (Matrix.vecMulVec q p)↔labAt (F.label i) (3-k-d)=aidx:=by
    rw [hAeq];exact (F.label_mem sizes223 (3-k-d) aidx i (by omega) aidx.isLt).symm
  have hBmem(i:I)(j:Fin 2):i∈activeSlice S.rotate.rotate (Matrix.vecMulVec (t j) (b j))↔
      labAt (F.label i) k=bidx j:=by
    rw [hBeq];exact (F.label_mem sizes223 k (bidx j) i hk (bidx j).isLt).symm
  have hICmem(i:I):i∈IC↔annTest ns223 F.graph (F.label i) k d cidx=true:=by
    change i∈Finset.univ.filter (fun x:I=>annTest ns223 F.graph (F.label x) k d cidx=true)↔_
    simp
  have hIAmem(i:I):i∈IA↔annTest ns223 F.graph (F.label i) k (3-k-d) aidx=true:=by
    change i∈Finset.univ.filter (fun x:I=>annTest ns223 F.graph (F.label x) k (3-k-d) aidx=true)↔_
    simp
  have hOutsideC(i:I):twinExterior F.graph k d cidx (F.label i)=true↔
      i∉IC∧i∉activeSlice S (Matrix.vecMulVec a r):=by
    simp [twinExterior,hICmem,hCmem]
  have hOutsideA(i:I):twinExterior F.graph k (3-k-d) aidx (F.label i)=true↔
      i∉IA∧i∉activeSlice S.rotate (Matrix.vecMulVec q p):=by
    simp [twinExterior,hIAmem,hAmem]
  let D:TwinSetup S:={
    a:=a,r:=r,q:=q,p:=p,t:=t,b:=b
    ha:=hCf.1,hr:=hCf.2.1,hq:=hAf.2.1,hp:=hAf.1
    ht:=fun j=>(cfr.k_facts (bidx j)).1
    hb:=fun j=>(cfr.k_facts (bidx j)).2.1
    C3:=by rw [hCeq];exact (cfr.atomD cidx cidx.isLt).1
    A3:=by rw [hAeq];exact (cfr.atomA aidx aidx.isLt).1
    B3:=fun j=>by rw [hBeq];exact (cfr.atomK (bidx j) (bidx j).isLt).1
    hit:=by rw [hAeq,hCeq]; exact (cfr.edgeHit _ d aidx cidx (by omega) hd (by omega) aidx.isLt cidx.isLt).mp hHit
    IC:=IC,IA:=IA,IC8:=hIC8,IA8:=hIA8
    ICzero:=fun i hi=>cfr.ann_zero sizes223 i cidx (Finset.mem_filter.mp hi).2
    IAzero:=fun i hi=>afr.ann_zero sizes223 i aidx (Finset.mem_filter.mp hi).2
    commonExterior:=by
      intro i
      rw [←hOutsideC,←hOutsideA]
      have hh:=hOKi i
      unfold twinLabelOK at hh
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      have he:twinExterior F.graph k d cidx (F.label i)=twinExterior F.graph k (3-k-d) aidx (F.label i):=by tauto
      rw [he]
    cover:=by
      intro i
      rw [←hOutsideC,hCmem,hAmem]
      have hh:=hOKi i
      unfold twinLabelOK at hh
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
      have he:twinExterior F.graph k d cidx (F.label i)=true ∨
        labAt (F.label i) d=cidx ∨ labAt (F.label i) (3-k-d)=aidx ∨
        labAt (F.label i) k=bidx 0 ∨ labAt (F.label i) k=bidx 1:=by tauto
      rcases he with h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨0,(hBmem i 0).mpr h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨1,(hBmem i 1).mpr h⟩)) }
  exact twin_saturated_impossible cfr.minimal hI D

theorem twin14_physical_impossible {T:Tape} (N:PhysicalNumbering T ns223)
    (h:T.IsMinimal) (hI:Fintype.card I=21) (hg:N.family.graph=⟨14,14,22⟩):False:=by
  apply twin_numbering_impossible N h hI 2 1 (by decide) (by decide) (by decide)
    (1:Fin 2) (1:Fin 2) (![1,2]:Fin 2→Fin 3)
  · rw [hg];exact twinGraph14_data.2.2.1
  · rw [hg];exact twinGraph14_data.1
  · rw [hg];exact twinGraph14_data.2.1
  · rw [hg];exact twinGraph14_data.2.2.2

theorem twin10_physical_impossible {T:Tape} (N:PhysicalNumbering T ns223)
    (h:T.IsMinimal) (hI:Fintype.card I=21) (hg:N.family.graph=⟨10,39,15⟩):False:=by
  apply twin_numbering_impossible N h hI 0 2 (by decide) (by decide) (by decide)
    (2:Fin 3) (0:Fin 2) (![0,1]:Fin 2→Fin 2)
  · rw [hg];exact twinGraph10_data.2.2.1
  · rw [hg];exact twinGraph10_data.1
  · rw [hg];exact twinGraph10_data.2.1
  · rw [hg];exact twinGraph10_data.2.2.2

#print axioms twin_numbering_impossible
#print axioms twin14_physical_impossible
#print axioms twin10_physical_impossible
end M3Twin
