import OddLabels
import RawStation730
import OddCrossFrame
import AtomCountTransport

/-! Lift the physical numbered odd matching graph into the exact
12-known + 9-unassigned chart. All six CAtoms and coverage are
transported literally through an actual index equivalence. -/
open scoped BigOperators Matrix
namespace M3Odd222
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233 M3Low223 M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddSetsA : Fin 2→Finset (Fin 21):=![{0,1,6},{2,3,7}]
def oddSetsB : Fin 2→Finset (Fin 21):=![{2,4,8},{0,5,9}]
def oddSetsC : Fin 2→Finset (Fin 21):=![{3,5,10},{1,4,11}]

theorem oddSlotA (i:Fin 2):oddSlot666 0 i.val=oddSetsA i:=by fin_cases i <;> decide
theorem oddSlotB (i:Fin 2):oddSlot666 1 i.val=oddSetsB i:=by fin_cases i <;> decide
theorem oddSlotC (i:Fin 2):oddSlot666 2 i.val=oddSetsC i:=by fin_cases i <;> decide

theorem oddSetsA_card (j:Fin 2):(oddSetsA j).card=3:=by fin_cases j <;> decide
theorem oddSetsB_card (j:Fin 2):(oddSetsB j).card=3:=by fin_cases j <;> decide
theorem oddSetsC_card (j:Fin 2):(oddSetsC j).card=3:=by fin_cases j <;> decide
theorem odd_reindex_bank666 {F:StationFamilies I ns222}
    (D:OddLabeling666 F) (e:Fin 21≃I) (he:∀j:Fin 12,e (Fin.castAdd 9 j)=D.designated j)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a n:Nat) (ha:a<3) (hn:n=ns222.size a)
    (G:Fin n→Finset (Fin 21)) (hG:∀j,oddSlot666 a j.val=G j)
    (hm:∀i,i<ns222.size a→CAtom T (F.supports a i))
    (hc:∀H,CAtom T H→∃i,i<ns222.size a∧F.supports a i=H):
    (∀j,CAtom (reindex730 e T) (G j)) ∧
      ∀H,CAtom (reindex730 e T) H→∃j,G j=H:=by
  constructor
  · intro j
    have hj:j.val<ns222.size a:=hn ▸ j.isLt
    have hh:=reindex730_atom_forward e T _ (hm j.val hj)
    rw [odd_support_reindex666 D e he a j.val ha hj,hG j] at hh
    exact hh
  · intro H hH
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T H hH
    obtain ⟨i,hi,hF⟩:=hc J hJ
    let j:Fin n:=⟨i,by rwa [hn]⟩
    refine ⟨j,?_⟩
    rw [←hG j,hje,←hF, odd_support_reindex666 D e he a i ha hi]

structure RawOdd666 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  A : StationAxes 2 T.rotate oddSetsA
  B : StationAxes 2 T.rotate.rotate oddSetsB
  C : StationAxes 2 T oddSetsC
  coverA : ∀H,CAtom T.rotate H→∃j,oddSetsA j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,oddSetsB j=H
  coverC : ∀H,CAtom T H→∃j,oddSetsC j=H

theorem rawOddOfNumbering666
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns222) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=oddGraph666):Nonempty (RawOdd666 K):=by
  classical
  have hcard:Fintype.card I=21:=by have hc:=h.1.length_ge_twenty_one;omega
  let D:=OddLabeling666.ofGraph N.family hg
  obtain ⟨e,he⟩:=extend_odd_designated666 D hcard
  let fr:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let S:=reindex730 e fr.val.T
  obtain ⟨hA,hAc⟩:=odd_reindex_bank666 D e he fr.val.T.rotate 0 2 (by decide) rfl
    oddSetsA oddSlotA (fun i hi=>fr.val.atomA i hi) fr.property.1
  obtain ⟨hB,hBc⟩:=odd_reindex_bank666 D e he fr.val.T.rotate.rotate 1 2 (by decide) rfl
    oddSetsB oddSlotB (fun i hi=>fr.val.atomK i hi) fr.property.2.1
  obtain ⟨hC,hCc⟩:=odd_reindex_bank666 D e he fr.val.T 2 2 (by decide) rfl
    oddSetsC oddSlotC (fun i hi=>fr.val.atomD i hi) fr.property.2.2
  exact ⟨⟨S,reindex730_exact fr.val.minimal.1 e,axesOfAtoms S.rotate oddSetsA hA,
    axesOfAtoms S.rotate.rotate oddSetsB hB,axesOfAtoms S oddSetsC hC,hAc,hBc,hCc⟩⟩


#print axioms odd_reindex_bank666
#print axioms rawOddOfNumbering666
end M3Odd222
