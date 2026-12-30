import OneMissReindex
import OneMissGraphData
import Weighted233StationAxes
import Mathlib.Tactic.Tauto

/-! Exact physical graph bridge: data are only literal labels from the
verified reconstruction of the canonical residual representative. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223 M3Integration M3Weighted233
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def swap2 : Fin 2→Fin 2:=![1,0]

theorem swap2_injective : Function.Injective swap2:=by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [swap2]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem one_miss_numbering_impossible {T:Tape}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I=21)
    (Q:OneMissGraphData N.family.graph):False := by
  classical
  let fr0:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let fr:=fr0.val
  let F:=N.family
  let S:=fr.T
  let GA:Fin 2→Finset I:=fun j=>F.supports 0 (swap2 j)
  let GB:Fin 2→Finset I:=fun j=>F.supports 1 (swap2 j)
  let GC:Fin 3→Finset I:=fun j=>F.supports 2 j
  have hA (j:Fin 2):CAtom S.rotate (GA j):=fr.atomA (swap2 j) (swap2 j).isLt
  have hB (j:Fin 2):CAtom S.rotate.rotate (GB j):=fr.atomK (swap2 j) (swap2 j).isLt
  have hC (j:Fin 3):CAtom S (GC j):=fr.atomD j j.isLt
  let A:=axesOfAtoms S.rotate GA hA
  have hinj:Function.Injective GA:=by
    intro i j he
    exact swap2_injective (fr.station_inj 0 (by decide) (swap2 i) (swap2 j) he)
  have hRows:LinearIndependent K A.row:=two_atom_rows_independent (minimal_rotate fr.minimal)
    (by simp) (exact_point_capacity3 fr.minimal.1.rotate.reverse.rotate hI.le)
    GA hinj A.col A.row A.colNZ A.rowNZ (fun j=>(hA j).1) A.support
  let D:OneMissStations S:={
    q:=A.col,p:=A.row,t:=fun j=>fr.kcol (swap2 j),b:=fun j=>fr.krow (swap2 j),
    a:=fun j=>fr.dcol j,r:=fun j=>fr.drow j,
    A:=GA,B:=GB,C:=GC
    qNZ:=A.colNZ,pNZ:=A.rowNZ
    tNZ:=fun j=>(fr.k_facts (swap2 j)).1
    bNZ:=fun j=>(fr.k_facts (swap2 j)).2.1
    aNZ:=fun j=>(fr.d_facts j).1
    rNZ:=fun j=>(fr.d_facts j).2.1
    Aeq:=A.support
    Beq:=fun j=>(fr.k_facts (swap2 j)).2.2
    Ceq:=fun j=>(fr.d_facts j).2.2
    Acard:=fun j=>(hA j).1
    Bcard:=fun j=>(hB j).1
    Ccard:=fun j=>(hC j).1
    Acover:=by
      intro G hG
      obtain ⟨i,hi,he⟩:=fr0.property.1 G hG
      change i<2 at hi
      have hh:i=0∨i=1:=by omega
      rcases hh with rfl|rfl
      · exact Or.inr he.symm
      · exact Or.inl he.symm
    Bcover:=by
      intro G hG
      obtain ⟨i,hi,he⟩:=fr0.property.2.1 G hG
      change i<2 at hi
      have hh:i=0∨i=1:=by omega
      rcases hh with rfl|rfl
      · exact Or.inr he.symm
      · exact Or.inl he.symm
    Cdisjoint:=fun j k hne=>F.disjoint 2 j k (by decide) j.isLt k.isLt
      (fun he=>hne (Fin.ext he))
    Arows:=by
      have he:(![A.row 0,A.row 1]:Fin 2→Fin 3→K)=A.row:=by funext j;fin_cases j <;>rfl
      rw [he];exact hRows }
  let I₆:=actualAnnLabels (F.literal sizes223) 1 2 Q.c
  have hOK (i:I):oneMissLabelOK F.graph Q.c (F.label i)=true:=
    List.all_eq_true.mp Q.allOK _ (label_in_twinList F i)
  have hIC (i:I):i∈I₆↔oneMissAnn F.graph Q.c (F.label i)=true:=by
    change i∈Finset.univ.filter (fun x:I=>oneMissAnn F.graph Q.c (F.label x)=true)↔_
    simp
  have hAm (i:I) (j:Fin 2):i∈D.A j↔labAt (F.label i) 0=swap2 j:=
    (F.label_mem sizes223 0 (swap2 j) i (by decide) (swap2 j).isLt).symm
  have hBm (i:I) (j:Fin 2):i∈D.B j↔labAt (F.label i) 1=swap2 j:=
    (F.label_mem sizes223 1 (swap2 j) i (by decide) (swap2 j).isLt).symm
  have hCm (i:I) (j:Fin 3):i∈D.C j↔labAt (F.label i) 2=j:=
    (F.label_mem sizes223 2 j i (by decide) j.isLt).symm
  have hassigned(i:I) (hi:oneMissAnn F.graph Q.c (F.label i)=true):
      assigned ns223 (F.label i)=true:=by
    have hh:=hOK i
    unfold oneMissLabelOK at hh
    simp only [Bool.and_eq_true] at hh
    have he:(!oneMissAnn F.graph Q.c (F.label i)||assigned ns223 (F.label i))=true:=by tauto
    simpa [hi] using he
  have h6:I₆.card=6:=(count_predicate_actual F _ hassigned).trans Q.count6
  obtain ⟨e,he⟩:=actual_label_exists F Q.e Q.eKnown
  obtain ⟨f,hf⟩:=actual_label_exists F Q.f Q.fKnown
  obtain ⟨X,hX⟩:=actual_label_exists F Q.X Q.XKnown
  choose y hy using fun j=>actual_label_exists F (Q.y j) (Q.yKnown j)
  choose z hz using fun j=>actual_label_exists F (Q.z j) (Q.zKnown j)
  let J:OneMissIncidence D:={
    c:=Q.c,I₆:=I₆,I₆card:=h6
    I₆zero:=fun i hi=>fr.ann_zero sizes223 i Q.c (Finset.mem_filter.mp hi).2
    missed:=by
      intro i hi
      have hm:= (hBm i 0).mp hi
      change labAt (F.label i) 1=1 at hm
      apply (hIC i).mpr
      have hh:=hOK i
      unfold oneMissLabelOK at hh
      simp only [Bool.and_eq_true] at hh
      have hh':(labAt (F.label i) 1!=1||oneMissAnn F.graph Q.c (F.label i))=true:=by tauto
      simpa [hm] using hh'
    missDisjoint:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hm:labAt (F.label i) 1=1:=(hBm i 0).mp hi
      have hc:labAt (F.label i) 2=Q.c:=(hCm i Q.c).mp hj
      have hh:=hOK i
      unfold oneMissLabelOK at hh
      simp only [Bool.and_eq_true] at hh
      have he:(labAt (F.label i) 1!=1||labAt (F.label i) 2!=Q.c.val)=true:=by tauto
      simp [hm,hc] at he
    otherHit:=by
      have hh:=(fr.edgeHit 1 2 0 Q.c (by decide) (by decide) (by decide) (by decide) Q.c.isLt).mp Q.otherHit
      rw [Finset.inter_comm] at hh
      exact hh
    missA1:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hm:labAt (F.label i) 1=1:=(hBm i 0).mp hi
      have ha:labAt (F.label i) 0=0:=(hAm i 1).mp hj
      have hh:=hOK i
      unfold oneMissLabelOK at hh
      simp only [Bool.and_eq_true] at hh
      have he:(labAt (F.label i) 0!=0||labAt (F.label i) 1!=1)=true:=by tauto
      simp [hm,ha] at he
    extras:=by
      intro i hi
      have hp:oneMissAnn F.graph Q.c (F.label i)=true:=(hIC i).mp (Finset.mem_sdiff.mp hi).1
      have hm:labAt (F.label i) 1≠1:=fun he=>(Finset.mem_sdiff.mp hi).2 ((hBm i 0).mpr he)
      have hh:=hOK i
      unfold oneMissLabelOK at hh
      simp only [Bool.and_eq_true] at hh
      have he:( !oneMissAnn F.graph Q.c (F.label i)||labAt (F.label i) 1==1||
          labAt (F.label i) 0==0||labAt (F.label i) 0==1)=true:=by tauto
      have hh':labAt (F.label i) 0=0∨labAt (F.label i) 0=1:=by simpa [hp,hm] using he
      rcases hh' with h|h
      · exact Or.inr ((hAm i 1).mpr h)
      · exact Or.inl ((hAm i 0).mpr h)
    e:=e,f:=f,efNe:=fun h=>Q.efNe (he.symm.trans ((congrArg F.label h).trans hf))
    ePlane:=by
      apply Finset.mem_sdiff.mpr
      refine ⟨(hIC e).mpr (by rw [he];exact Q.ePlane.1),?_⟩
      intro h
      have hh:labAt (F.label e) 1=1:=(hBm e 0).mp h
      exact Q.ePlane.2.1 (he ▸ hh)
    fPlane:=by
      apply Finset.mem_sdiff.mpr
      refine ⟨(hIC f).mpr (by rw [hf];exact Q.fPlane.1),?_⟩
      intro h
      have hh:labAt (F.label f) 1=1:=(hBm f 0).mp h
      exact Q.fPlane.2.1 (hf ▸ hh)
    eA1:=(hAm e 1).mpr (by rw [he];exact Q.ePlane.2.2)
    fA1:=(hAm f 1).mpr (by rw [hf];exact Q.fPlane.2.2)
    X:=X,Xold:=(hCm X Q.c).mpr (by rw [hX];exact Q.Xold)
    XnotA0:=by
      intro h
      have hh:labAt (F.label X) 0=1:=(hAm X 0).mp h
      rw [hX,Q.XnotA] at hh
      contradiction
    XnotA1:=by
      intro h
      have hh:labAt (F.label X) 0=0:=(hAm X 1).mp h
      rw [hX,Q.XnotA] at hh
      contradiction
    y:=y,cy:=Q.cy,yNe:=fun h=>Q.yNe ((hy 0).symm.trans ((congrArg F.label h).trans (hy 1)))
    yOther:=fun j=>(hBm (y j) 1).mpr (by rw [hy];exact Q.yOther j)
    yC:=fun j=>(hCm (y j) (Q.cy j)).mpr (by rw [hy];exact Q.yC j)
    cyNe:=Q.cyNe
    yOutside:=by
      intro j
      constructor
      · intro h
        have hh:oneMissAnn F.graph Q.c (F.label (y j))=true:=(hIC _).mp h
        rw [hy,Q.yOutside] at hh
        contradiction
      · intro h
        have hh:= (hCm (y j) Q.c).mp h
        rw [hy,Q.yC] at hh
        exact Q.cyNe j (Fin.ext hh)
    Cinside:=by
      intro j
      exact ⟨z j,Finset.mem_inter.mpr ⟨(hCm (z j) (Q.cy j)).mpr (by rw [hz];exact (Q.zInside j).2),
        (hIC (z j)).mpr (by rw [hz];exact (Q.zInside j).1)⟩⟩ }
  exact one_miss_any_index_impossible fr.minimal.1 hI J

theorem oneMiss8_physical_impossible {T:Tape} (N:PhysicalNumbering T ns223)
    (h:T.IsMinimal) (hI:Fintype.card I=21) (hg:N.family.graph=⟨8,47,31⟩):False:=
  one_miss_numbering_impossible N h hI (hg.symm ▸ oneMissGraph8)

theorem oneMiss12_physical_impossible {T:Tape} (N:PhysicalNumbering T ns223)
    (h:T.IsMinimal) (hI:Fintype.card I=21) (hg:N.family.graph=⟨12,55,23⟩):False:=
  one_miss_numbering_impossible N h hI (hg.symm ▸ oneMissGraph12)

#print axioms swap2_injective
#print axioms one_miss_numbering_impossible
#print axioms oneMiss8_physical_impossible
#print axioms oneMiss12_physical_impossible
end M3OneMiss
