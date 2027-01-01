import OneMiss222Frame

/-! General two-station frame without the six-label one-miss record.
The 776 five-label incidence uses the same proven station axes but
neither A station is missed by the old missed B station. -/
noncomputable section
namespace M3Critical776
open M3Single222 M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Integration M3High222 M3Weighted233
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem frame_stations776 {F:StationFamilies I ns222} {k d:Nat}
    (C:HighFrame (K:=K) F k d) (hI:Fintype.card I=21):
    ∃P:OneMiss222Stations C.fr.T,
      (∀i j,i∈P.A j↔labAt (F.label i) (3-k-d)=j)∧
      (∀i j,i∈P.B j↔labAt (F.label i) k=j)∧
      (∀i,i∈P.C↔labAt (F.label i) d=0)∧
      (∀i,oneMissAnn222 F.graph k d (F.label i)=true→wRow C.fr.T P.r i=0)∧
      P.r=C.fr.drow ⟨0,by rw [size222_eq_two];decide⟩:=by
  classical
  let fr:=C.fr
  let S:=fr.T
  let c:Fin (ns222.size d):=⟨0,by rw [size222_eq_two];decide⟩
  let pa:Fin 2→Fin 2:=id
  let pb:Fin 2→Fin 2:=id
  let ia:Fin 2→Fin (ns222.size (3-k-d)):=fun j=>⟨pa j,by rw [size222_eq_two];exact (pa j).isLt⟩
  let ib:Fin 2→Fin (ns222.size k):=fun j=>⟨pb j,by rw [size222_eq_two];exact (pb j).isLt⟩
  let GA:Fin 2→Finset I:=fun j=>F.supports (3-k-d) (ia j)
  let GB:Fin 2→Finset I:=fun j=>F.supports k (ib j)
  let GC:Finset I:=F.supports d c
  have hA (j:Fin 2):CAtom S.rotate (GA j):=fr.atomA (ia j) (ia j).isLt
  have hB (j:Fin 2):CAtom S.rotate.rotate (GB j):=fr.atomK (ib j) (ib j).isLt
  have hC:CAtom S GC:=fr.atomD c c.isLt
  have hpa:Function.Injective pa:=fun _ _ h=>h
  have hpb:Function.Injective pb:=fun _ _ h=>h
  have hia:Function.Injective ia:=by
    intro i j he
    apply hpa
    apply Fin.ext
    change (ia i).val=(ia j).val
    exact congrArg (fun x:Fin (ns222.size (3-k-d))=>x.val) he
  have hib:Function.Injective ib:=by
    intro i j he
    apply hpb
    apply Fin.ext
    change (ib i).val=(ib j).val
    exact congrArg (fun x:Fin (ns222.size k)=>x.val) he
  let A:=axesOfAtoms S.rotate GA hA
  have hinj:Function.Injective GA:=by
    intro i j he
    exact hia (fr.station_inj (3-k-d) fr.other_lt (ia i) (ia j) he)
  have hRows:LinearIndependent K A.row:=two_atom_rows_independent (minimal_rotate fr.minimal)
    (by simp) (exact_point_capacity3 fr.minimal.1.rotate.reverse.rotate hI.le)
    GA hinj A.col A.row A.colNZ A.rowNZ (fun j=>(hA j).1) A.support
  have hAm (i:I) (j:Fin 2):i∈GA j↔labAt (F.label i) (3-k-d)=pa j:=
    (F.label_mem sizes222 _ (ia j) i fr.other_lt (ia j).isLt).symm
  have hBm (i:I) (j:Fin 2):i∈GB j↔labAt (F.label i) k=pb j:=
    (F.label_mem sizes222 _ (ib j) i fr.hk (ib j).isLt).symm
  have hCm (i:I):i∈GC↔labAt (F.label i) d=0:=
    (F.label_mem sizes222 d c i fr.hd c.isLt).symm
  have hpaSurj:Function.Surjective pa:=(Finite.injective_iff_surjective).mp hpa
  have hpbSurj:Function.Surjective pb:=(Finite.injective_iff_surjective).mp hpb
  have hAcover (G:Finset I) (hG:CAtom S.rotate G):G=GA 0∨G=GA 1:=by
    obtain ⟨i,hi,he⟩:=C.coverA G hG
    have hi':i<2:=by rwa [size222_eq_two] at hi
    obtain ⟨j,hj⟩:=hpaSurj ⟨i,hi'⟩
    have hh:GA j=G:=by
      change F.supports (3-k-d) (pa j) = G
      rw [hj];exact he
    fin_cases j
    · exact Or.inl hh.symm
    · exact Or.inr hh.symm
  have hBcover (G:Finset I) (hG:CAtom S.rotate.rotate G):G=GB 0∨G=GB 1:=by
    obtain ⟨i,hi,he⟩:=C.coverB G hG
    have hi':i<2:=by rwa [size222_eq_two] at hi
    obtain ⟨j,hj⟩:=hpbSurj ⟨i,hi'⟩
    have hh:GB j=G:=by
      change F.supports k (pb j) = G
      rw [hj];exact he
    fin_cases j
    · exact Or.inl hh.symm
    · exact Or.inr hh.symm
  let P:OneMiss222Stations S:={
    q:=A.col,p:=A.row,t:=fun j=>fr.kcol (ib j),b:=fun j=>fr.krow (ib j)
    a:=fr.dcol c,r:=fr.drow c,A:=GA,B:=GB,C:=GC
    qNZ:=A.colNZ,pNZ:=A.rowNZ
    tNZ:=fun j=>(fr.k_facts (ib j)).1
    bNZ:=fun j=>(fr.k_facts (ib j)).2.1
    aNZ:=(fr.d_facts c).1,rNZ:=(fr.d_facts c).2.1
    Aeq:=A.support,Beq:=fun j=>(fr.k_facts (ib j)).2.2,Ceq:=(fr.d_facts c).2.2
    Acard:=fun j=>(hA j).1,Bcard:=fun j=>(hB j).1,Ccard:=hC.1
    Acover:=hAcover,Bcover:=hBcover
    Adisjoint:=F.disjoint _ _ _ fr.other_lt (ia 0).isLt (ia 1).isLt
      (fun he=>(by decide : (0:Fin 2)≠1) (hia (Fin.ext he)))
    Bdisjoint:=F.disjoint _ _ _ fr.hk (ib 0).isLt (ib 1).isLt
      (fun he=>(by decide : (0:Fin 2)≠1) (hib (Fin.ext he)))
    Arows:=by
      have hh:(![A.row 0,A.row 1]:Fin 2→Fin 3→K)=A.row:=by funext j;fin_cases j <;>rfl
      rw [hh];exact hRows }
  refine ⟨P,hAm,hBm,hCm,?_,rfl⟩
  intro i hi
  exact fr.ann_zero sizes222 i c hi

#print axioms frame_stations776
end M3Critical776
