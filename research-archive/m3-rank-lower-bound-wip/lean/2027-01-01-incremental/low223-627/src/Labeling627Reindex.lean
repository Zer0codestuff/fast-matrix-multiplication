import Labeling627
import Chart627Core
import Labeling730Reindex
import PhysicalNumbering
import Mathlib.Logic.Equiv.Fin.Basic
/-! Extend the exact thirteen assigned labels to all twenty-one indices.
The remaining eight labels are the exact complement, not guessed slots. -/
open scoped BigOperators Matrix
namespace M3Low627
open M3Graph M3Foundation M3Native M3Atoms M3Low223
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem extend_designated627 {F:StationFamilies I ns223} (D:Labeling627 F)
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

def slotSet627 (a i:Nat):Finset (Fin 21):=
  Finset.univ.filter fun j=>if h:j.val<13 then labAt (label627 ⟨j.val,h⟩) a=i else False

theorem slot627A0:slotSet627 0 0=A0set627:=by decide
theorem slot627A1:slotSet627 0 1=A1set627:=by decide
theorem slot627B0:slotSet627 1 0=B0set627:=by decide
theorem slot627B1:slotSet627 1 1=B1set627:=by decide
theorem slot627C0:slotSet627 2 0=C0set627:=by decide
theorem slot627C1:slotSet627 2 1=C1set627:=by decide
theorem slot627C2:slotSet627 2 2=C2set627:=by decide

theorem support_reindex627 {F:StationFamilies I ns223} (D:Labeling627 F)
    (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (a i:Nat) (ha:a<3) (hi:i<ns223.size a):
    (F.supports a i).map e.symm.toEmbedding=slotSet627 a i:=by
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
    have hlabel:F.label (e j)=label627 jj:=by rw [←hcast,he,D.correct]
    simp [slotSet627,hj,hlabel,jj]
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
    simp [slotSet627,hj,hnot]


#print axioms extend_designated627
#print axioms support_reindex627
end M3Low627
