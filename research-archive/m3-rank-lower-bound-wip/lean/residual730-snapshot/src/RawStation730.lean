import Labeling730Reindex
import Weighted233StationAxes
import PhysicalAxisFamily
import Floor21Bridge
/-! Full physical support normalization before choosing any physical
coordinate bases or rescaling the literal factors. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def setsA730 : Fin 2→Finset (Fin 21):=![A0set,A1set]
def setsB730 : Fin 2→Finset (Fin 21):=![B0set,B1set]
def setsC730 : Fin 3→Finset (Fin 21):=![C0set,C1set,C2set]

theorem slot730A (i:Fin 2):slotSet730 0 i.val=setsA730 i:=by fin_cases i <;> decide
theorem slot730B (i:Fin 2):slotSet730 1 i.val=setsB730 i:=by fin_cases i <;> decide
theorem slot730C (i:Fin 3):slotSet730 2 i.val=setsC730 i:=by fin_cases i <;> decide

theorem reindex730_atom_forward (e:Fin 21≃I)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (F:Finset I) (h:CAtom T F):
    CAtom (reindex730 e T) (F.map e.symm.toEmbedding):=by
  obtain ⟨h3,a,r,ha,hr,hF⟩:=h
  exact ⟨by simpa using h3,a,r,ha,hr,by rw [reindex730_activeSlice,hF]⟩

theorem reindex730_atom_backward (e:Fin 21≃I)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset (Fin 21))
    (h:CAtom (reindex730 e T) H):
    ∃F:Finset I,CAtom T F ∧ H=F.map e.symm.toEmbedding:=by
  obtain ⟨h3,a,r,ha,hr,hH⟩:=h
  rw [reindex730_activeSlice] at hH
  let F:=activeSlice T (Matrix.vecMulVec a r)
  have he:F.map e.symm.toEmbedding=H:=hH
  have hc:=congrArg Finset.card he
  rw [Finset.card_map,h3] at hc
  exact ⟨F,⟨hc,a,r,ha,hr,rfl⟩,he.symm⟩

theorem reindex730_bank {F:StationFamilies I ns223}
    (D:Labeling730 F) (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a n:Nat) (ha:a<3) (hn:n=ns223.size a)
    (G:Fin n→Finset (Fin 21)) (hG:∀j,slotSet730 a j.val=G j)
    (hm:∀i,i<ns223.size a→CAtom T (F.supports a i))
    (hc:∀H,CAtom T H→∃i,i<ns223.size a∧F.supports a i=H):
    (∀j,CAtom (reindex730 e T) (G j)) ∧
      ∀H,CAtom (reindex730 e T) H→∃j,G j=H:=by
  constructor
  · intro j
    have hj:j.val<ns223.size a:=hn ▸ j.isLt
    have hh:=reindex730_atom_forward e T _ (hm j.val hj)
    rw [support_reindex730 D e he a j.val ha hj,hG j] at hh
    exact hh
  · intro H hH
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T H hH
    obtain ⟨i,hi,hF⟩:=hc J hJ
    let j:Fin n:=⟨i,by rwa [hn]⟩
    refine ⟨j,?_⟩
    rw [←hG j,hje,←hF, support_reindex730 D e he a i ha hi]

structure Raw730 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  A : StationAxes 2 T.rotate setsA730
  B : StationAxes 2 T.rotate.rotate setsB730
  C : StationAxes 3 T setsC730
  coverA : ∀H,CAtom T.rotate H→∃j,setsA730 j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,setsB730 j=H
  coverC : ∀H,CAtom T H→∃j,setsC730 j=H

theorem raw730OfNumbering
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=graph730):Nonempty (Raw730 K):=by
  classical
  have hcard:Fintype.card I=21:=by have hc:=h.1.length_ge_twenty_one;omega
  let D:=Classical.choice (Labeling730.ofGraph N.family hg)
  obtain ⟨e,he⟩:=extend_designated730 D hcard
  let fr:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let S:=reindex730 e fr.val.T
  obtain ⟨hA,hAc⟩:=reindex730_bank D e he fr.val.T.rotate 0 2 (by decide) rfl
    setsA730 slot730A (fun i hi=>fr.val.atomA i hi) fr.property.1
  obtain ⟨hB,hBc⟩:=reindex730_bank D e he fr.val.T.rotate.rotate 1 2 (by decide) rfl
    setsB730 slot730B (fun i hi=>fr.val.atomK i hi) fr.property.2.1
  obtain ⟨hC,hCc⟩:=reindex730_bank D e he fr.val.T 2 3 (by decide) rfl
    setsC730 slot730C (fun i hi=>fr.val.atomD i hi) fr.property.2.2
  exact ⟨⟨S,reindex730_exact fr.val.minimal.1 e,axesOfAtoms S.rotate setsA730 hA,
    axesOfAtoms S.rotate.rotate setsB730 hB,axesOfAtoms S setsC730 hC,hAc,hBc,hCc⟩⟩

theorem raw730_of_canonical
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨7,30,27⟩):Nonempty (Raw730 K):=by
  have hm:graph730∈Graph.orbit ns223 N.family.graph:=by rw [hg]; decide
  obtain ⟨N',hN'⟩:=N.orbit_has_numbering graph730 hm
  exact raw730OfNumbering N' h hI hN'

#print axioms reindex730_atom_forward
#print axioms reindex730_atom_backward
#print axioms reindex730_bank
#print axioms raw730OfNumbering
#print axioms raw730_of_canonical
end M3Low223
