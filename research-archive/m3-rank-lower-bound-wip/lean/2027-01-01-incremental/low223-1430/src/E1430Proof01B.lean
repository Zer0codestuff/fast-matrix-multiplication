import E1430Proof01A
import Labeling730Reindex
import PhysicalNumbering
import Mathlib.Logic.Equiv.Fin.Basic
import RawStation730
import Weighted233StationAxes
import PhysicalAxisFamily
import Floor21Bridge


/- Exact body of Labeling1430Reindex.lean; imports hoisted. -/
/-! Extend the exact thirteen assigned labels to all twenty-one indices.
The remaining eight labels are the exact complement, not guessed slots. -/
open scoped BigOperators Matrix
namespace M3Low1430
open M3Graph M3Foundation M3Native M3Atoms M3Low223
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem extend_designated1430 {F:StationFamilies I ns223} (D:Labeling1430 F)
    (hI:Fintype.card I=21):
    ∃ e:Fin 21≃I,∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j := by
  classical
  let R:Set I:=Set.range D.designated
  let eA:Fin 13≃R:=Equiv.ofInjective _ D.injective
  let eS:R⊕(Rᶜ:Set I)≃I:=Equiv.Set.sumCompl R
  have hc:=Fintype.card_congr eS
  have hR:=Fintype.card_congr eA
  rw [Fintype.card_fin] at hR
  rw [Fintype.card_sum,←hR,hI] at hc
  have hC:Fintype.card (Rᶜ:Set I)=8:=by omega
  let eC:Fin 8≃(Rᶜ:Set I):=Fintype.equivOfCardEq (by simpa using hC.symm)
  let e:Fin 21≃I:=finSumFinEquiv.symm.trans ((eA.sumCongr eC).trans eS)
  refine ⟨e,?_⟩
  intro j
  change eS ((eA.sumCongr eC) (finSumFinEquiv.symm (Fin.castAdd 8 j)))=D.designated j
  have hpos:(finSumFinEquiv : Fin 13⊕Fin 8 ≃ Fin (13+8)).symm (Fin.castAdd 8 j)=Sum.inl j:=
    finSumFinEquiv_symm_apply_castAdd j
  rw [hpos]
  rfl

def slotSet1430 (a i:Nat):Finset (Fin 21):=
  Finset.univ.filter fun j=>if h:j.val<13 then labAt (label1430 ⟨j.val,h⟩) a=i else False

theorem slot1430A0:slotSet1430 0 0=A0set1430:=by decide
theorem slot1430A1:slotSet1430 0 1=A1set1430:=by decide
theorem slot1430B0:slotSet1430 1 0=B0set1430:=by decide
theorem slot1430B1:slotSet1430 1 1=B1set1430:=by decide
theorem slot1430C0:slotSet1430 2 0=C0set1430:=by decide
theorem slot1430C1:slotSet1430 2 1=C1set1430:=by decide
theorem slot1430C2:slotSet1430 2 2=C2set1430:=by decide

theorem support_reindex1430 {F:StationFamilies I ns223} (D:Labeling1430 F)
    (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (a i:Nat) (ha:a<3) (hi:i<ns223.size a):
    (F.supports a i).map e.symm.toEmbedding=slotSet1430 a i:=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro b hb
    have hh:b=0∨b=1∨b=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  ext j
  have hMap:j∈(F.supports a i).map e.symm.toEmbedding↔e j∈F.supports a i:=by
    constructor
    · intro hm
      obtain ⟨x,hx,hxe⟩:=Finset.mem_map.mp hm
      have hh:e.symm x=j:=hxe
      rw [←hh]; simpa using hx
    · intro hj
      exact Finset.mem_map.mpr ⟨e j,hj,by simp⟩
  rw [hMap,←F.label_mem hs a i (e j) ha hi]
  by_cases hj:j.val<13
  · let jj:Fin 13:=⟨j.val,hj⟩
    have hcast:Fin.castAdd 8 jj=j:=Fin.ext rfl
    have hlabel:F.label (e j)=label1430 jj:=by rw [←hcast,he,D.correct]
    simp [slotSet1430,hj,hlabel,jj]
  · have hn:¬assigned ns223 (F.label (e j))=true:=by
      intro hx
      obtain ⟨q,hq⟩:=D.covers (e j) hx
      have heq:Fin.castAdd 8 q=j:=e.injective ((he q).trans hq)
      have hh:q.val=j.val:=congrArg Fin.val heq
      omega
    have hnot:labAt (F.label (e j)) a≠i:=by
      intro hEq
      apply hn
      -- assigned is the disjunction of membership in the three valid banks
      have hhas:has ns223 a (F.label (e j))=true:=by simp [has,hEq,hi]
      have hA:a=0∨a=1∨a=2:=by omega
      rcases hA with rfl|rfl|rfl <;> simp [assigned,hhas]
    simp [slotSet1430,hj,hnot]


#print axioms extend_designated1430
#print axioms support_reindex1430
end M3Low1430

/- Exact body of RawStation1430.lean; imports hoisted. -/
/-! Full physical support normalization before choosing any physical
coordinate bases or rescaling the literal factors. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233 M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def setsA1430 : Fin 2→Finset (Fin 21):=![A0set1430,A1set1430]
def setsB1430 : Fin 2→Finset (Fin 21):=![B0set1430,B1set1430]
def setsC1430 : Fin 3→Finset (Fin 21):=![C0set1430,C1set1430,C2set1430]

theorem slot1430A (i:Fin 2):slotSet1430 0 i.val=setsA1430 i:=by fin_cases i <;> decide
theorem slot1430B (i:Fin 2):slotSet1430 1 i.val=setsB1430 i:=by fin_cases i <;> decide
theorem slot1430C (i:Fin 3):slotSet1430 2 i.val=setsC1430 i:=by fin_cases i <;> decide

theorem reindex1430_bank {F:StationFamilies I ns223}
    (D:Labeling1430 F) (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a n:Nat) (ha:a<3) (hn:n=ns223.size a)
    (G:Fin n→Finset (Fin 21)) (hG:∀j,slotSet1430 a j.val=G j)
    (hm:∀i,i<ns223.size a→CAtom T (F.supports a i))
    (hc:∀H,CAtom T H→∃i,i<ns223.size a∧F.supports a i=H):
    (∀j,CAtom (reindex730 e T) (G j)) ∧
      ∀H,CAtom (reindex730 e T) H→∃j,G j=H:=by
  constructor
  · intro j
    have hj:j.val<ns223.size a:=hn ▸ j.isLt
    have hh:=reindex730_atom_forward e T _ (hm j.val hj)
    rw [support_reindex1430 D e he a j.val ha hj,hG j] at hh
    exact hh
  · intro H hH
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T H hH
    obtain ⟨i,hi,hF⟩:=hc J hJ
    let j:Fin n:=⟨i,by rwa [hn]⟩
    refine ⟨j,?_⟩
    rw [←hG j,hje,←hF, support_reindex1430 D e he a i ha hi]

structure Raw1430 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  A : StationAxes 2 T.rotate setsA1430
  B : StationAxes 2 T.rotate.rotate setsB1430
  C : StationAxes 3 T setsC1430
  coverA : ∀H,CAtom T.rotate H→∃j,setsA1430 j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,setsB1430 j=H
  coverC : ∀H,CAtom T H→∃j,setsC1430 j=H

theorem raw1430OfNumbering
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=graph1430):Nonempty (Raw1430 K):=by
  classical
  have hcard:Fintype.card I=21:=by have hc:=h.1.length_ge_twenty_one;omega
  let D:=Classical.choice (Labeling1430.ofGraph N.family hg)
  obtain ⟨e,he⟩:=extend_designated1430 D hcard
  let fr:=N.axisFrameWithCover h 1 2 (by decide) (by decide) (by decide)
  let S:=reindex730 e fr.val.T
  obtain ⟨hA,hAc⟩:=reindex1430_bank D e he fr.val.T.rotate 0 2 (by decide) rfl
    setsA1430 slot1430A (fun i hi=>fr.val.atomA i hi) fr.property.1
  obtain ⟨hB,hBc⟩:=reindex1430_bank D e he fr.val.T.rotate.rotate 1 2 (by decide) rfl
    setsB1430 slot1430B (fun i hi=>fr.val.atomK i hi) fr.property.2.1
  obtain ⟨hC,hCc⟩:=reindex1430_bank D e he fr.val.T 2 3 (by decide) rfl
    setsC1430 slot1430C (fun i hi=>fr.val.atomD i hi) fr.property.2.2
  exact ⟨⟨S,reindex730_exact fr.val.minimal.1 e,axesOfAtoms S.rotate setsA1430 hA,
    axesOfAtoms S.rotate.rotate setsB1430 hB,axesOfAtoms S setsC1430 hC,hAc,hBc,hCc⟩⟩


theorem raw1430_of_canonical
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨14,30,22⟩):Nonempty (Raw1430 K):=by
  have hm:graph1430∈Graph.orbit ns223 N.family.graph:=by rw [hg]; decide
  obtain ⟨N',hN'⟩:=N.orbit_has_numbering graph1430 hm
  exact raw1430OfNumbering N' h hI hN'

#print axioms raw1430_of_canonical

#print axioms raw1430OfNumbering
end M3Low1430
