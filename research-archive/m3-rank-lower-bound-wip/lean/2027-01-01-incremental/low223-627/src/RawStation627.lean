import Labeling627Reindex
import RawStation730
import Weighted233StationAxes
import PhysicalAxisFamily
import Floor21Bridge
/-! Full physical support normalization before choosing any physical
coordinate bases or rescaling the literal factors. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233 M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def setsA627 : Fin 2→Finset (Fin 21):=![A0set627,A1set627]
def setsB627 : Fin 2→Finset (Fin 21):=![B0set627,B1set627]
def setsC627 : Fin 3→Finset (Fin 21):=![C0set627,C1set627,C2set627]

theorem slot627A (i:Fin 2):slotSet627 0 i.val=setsA627 i:=by fin_cases i <;> decide
theorem slot627B (i:Fin 2):slotSet627 1 i.val=setsB627 i:=by fin_cases i <;> decide
theorem slot627C (i:Fin 3):slotSet627 2 i.val=setsC627 i:=by fin_cases i <;> decide

theorem reindex627_bank {F:StationFamilies I ns223}
    (D:Labeling627 F) (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a n:Nat) (ha:a<3) (hn:n=ns223.size a)
    (G:Fin n→Finset (Fin 21)) (hG:∀j,slotSet627 a j.val=G j)
    (hm:∀i,i<ns223.size a→CAtom T (F.supports a i))
    (hc:∀H,CAtom T H→∃i,i<ns223.size a∧F.supports a i=H):
    (∀j,CAtom (reindex730 e T) (G j)) ∧
      ∀H,CAtom (reindex730 e T) H→∃j,G j=H:=by
  constructor
  · intro j
    have hj:j.val<ns223.size a:=hn ▸ j.isLt
    have hh:=reindex730_atom_forward e T _ (hm j.val hj)
    rw [support_reindex627 D e he a j.val ha hj,hG j] at hh
    exact hh
  · intro H hH
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T H hH
    obtain ⟨i,hi,hF⟩:=hc J hJ
    let j:Fin n:=⟨i,by rwa [hn]⟩
    refine ⟨j,?_⟩
    rw [←hG j,hje,←hF, support_reindex627 D e he a i ha hi]

structure Raw627 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  A : StationAxes 2 T.rotate setsA627
  B : StationAxes 2 T.rotate.rotate setsB627
  C : StationAxes 3 T setsC627
  coverA : ∀H,CAtom T.rotate H→∃j,setsA627 j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,setsB627 j=H
  coverC : ∀H,CAtom T H→∃j,setsC627 j=H

theorem raw627OfNumbering
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=graph627):Nonempty (Raw627 K):=by
  classical
  have hcard:Fintype.card I=21:=by have hc:=h.1.length_ge_twenty_one;omega
  let D:=Classical.choice (Labeling627.ofGraph N.family hg)
  obtain ⟨e,he⟩:=extend_designated627 D hcard
  let fr:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let S:=reindex730 e fr.val.T
  obtain ⟨hA,hAc⟩:=reindex627_bank D e he fr.val.T.rotate 0 2 (by decide) rfl
    setsA627 slot627A (fun i hi=>fr.val.atomA i hi) fr.property.1
  obtain ⟨hB,hBc⟩:=reindex627_bank D e he fr.val.T.rotate.rotate 1 2 (by decide) rfl
    setsB627 slot627B (fun i hi=>fr.val.atomK i hi) fr.property.2.1
  obtain ⟨hC,hCc⟩:=reindex627_bank D e he fr.val.T 2 3 (by decide) rfl
    setsC627 slot627C (fun i hi=>fr.val.atomD i hi) fr.property.2.2
  exact ⟨⟨S,reindex730_exact fr.val.minimal.1 e,axesOfAtoms S.rotate setsA627 hA,
    axesOfAtoms S.rotate.rotate setsB627 hB,axesOfAtoms S setsC627 hC,hAc,hBc,hCc⟩⟩


#print axioms raw627OfNumbering
end M3Low627
