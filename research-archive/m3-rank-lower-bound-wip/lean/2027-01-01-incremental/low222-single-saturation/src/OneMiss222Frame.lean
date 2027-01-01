import OneMiss222Stations
import OneMiss222GraphData
import Mathlib.Tactic.Tauto

open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Integration M3High222 M3Weighted233 
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem size222_eq_two (x:Nat):ns222.size x=2:=by
  simp [ns222,Counts.size]

theorem permA222_inj (x:Fin 2):Function.Injective (![1-x,x]:Fin 2→Fin 2):=by
  intro i j he
  fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all

theorem permB222_inj (x:Fin 2):Function.Injective (![x,1-x]:Fin 2→Fin 2):=by
  intro i j he
  fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem one_miss222_frame_stations {F:StationFamilies I ns222} {k d:Nat}
    (C:HighFrame (K:=K) F k d) (hI:Fintype.card I=21)
    (Q:OneMissGraph222 F.graph k d):
    ∃ P:OneMiss222Stations C.fr.T,
      (∀i j,i∈P.A j↔labAt (F.label i) (3-k-d)=(![1-Q.a₁,Q.a₁]:Fin 2→Fin 2) j)∧
      (∀i j,i∈P.B j↔labAt (F.label i) k=(![Q.b₀,1-Q.b₀]:Fin 2→Fin 2) j)∧
      (∀i,i∈P.C↔labAt (F.label i) d=0)∧
      (∀i,oneMissAnn222 F.graph k d (F.label i)=true→wRow C.fr.T P.r i=0)∧
      (P.C∩P.B 1).Nonempty:=by
  classical
  let fr:=C.fr
  let S:=fr.T
  let c:Fin (ns222.size d):=⟨0,by rw [size222_eq_two];decide⟩
  let pa:Fin 2→Fin 2:=![1-Q.a₁,Q.a₁]
  let pb:Fin 2→Fin 2:=![Q.b₀,1-Q.b₀]
  let ia:Fin 2→Fin (ns222.size (3-k-d)):=fun j=>⟨pa j,by rw [size222_eq_two];exact (pa j).isLt⟩
  let ib:Fin 2→Fin (ns222.size k):=fun j=>⟨pb j,by rw [size222_eq_two];exact (pb j).isLt⟩
  let GA:Fin 2→Finset I:=fun j=>F.supports (3-k-d) (ia j)
  let GB:Fin 2→Finset I:=fun j=>F.supports k (ib j)
  let GC:Finset I:=F.supports d c
  have hA (j:Fin 2):CAtom S.rotate (GA j):=fr.atomA (ia j) (ia j).isLt
  have hB (j:Fin 2):CAtom S.rotate.rotate (GB j):=fr.atomK (ib j) (ib j).isLt
  have hC:CAtom S GC:=fr.atomD c c.isLt
  have hpa:Function.Injective pa:=permA222_inj Q.a₁
  have hpb:Function.Injective pb:=permB222_inj Q.b₀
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
  refine ⟨P,hAm,hBm,hCm,?_,?_⟩
  · intro i hi
    exact fr.ann_zero sizes222 i c hi
  · have hh:=(fr.edgeHit k d (ib 1) c fr.hk fr.hd fr.hkd (ib 1).isLt c.isLt).mp Q.otherHit
    rw [Finset.inter_comm] at hh
    exact hh

#print axioms size222_eq_two
#print axioms permA222_inj
#print axioms permB222_inj
#print axioms one_miss222_frame_stations
end M3Single222
