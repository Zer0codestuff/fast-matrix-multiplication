import Labeling730
import Chart730Table
import PhysicalNumbering
import Mathlib.Logic.Equiv.Fin.Basic
/-! Extend the exact thirteen assigned labels to all twenty-one indices.
The remaining eight labels are the exact complement, not guessed slots. -/
open scoped BigOperators Matrix
namespace M3Low223
open M3Graph M3Foundation M3Native M3Atoms
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem extend_designated730 {F:StationFamilies I ns223} (D:Labeling730 F)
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

def slotSet730 (a i:Nat):Finset (Fin 21):=
  Finset.univ.filter fun j=>if h:j.val<13 then labAt (label730 ⟨j.val,h⟩) a=i else False

theorem slot730A0:slotSet730 0 0=A0set:=by decide
theorem slot730A1:slotSet730 0 1=A1set:=by decide
theorem slot730B0:slotSet730 1 0=B0set:=by decide
theorem slot730B1:slotSet730 1 1=B1set:=by decide
theorem slot730C0:slotSet730 2 0=C0set:=by decide
theorem slot730C1:slotSet730 2 1=C1set:=by decide
theorem slot730C2:slotSet730 2 2=C2set:=by decide

theorem support_reindex730 {F:StationFamilies I ns223} (D:Labeling730 F)
    (e:Fin 21≃I) (he:∀j:Fin 13,e (Fin.castAdd 8 j)=D.designated j)
    (a i:Nat) (ha:a<3) (hi:i<ns223.size a):
    (F.supports a i).map e.symm.toEmbedding=slotSet730 a i:=by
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
    have hlabel:F.label (e j)=label730 jj:=by rw [←hcast,he,D.correct]
    simp [slotSet730,hj,hlabel,jj]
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
    simp [slotSet730,hj,hnot]

def reindex730 (e:Fin 21≃I) (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    Tape730 (K:=K):=⟨fun i=>T.U (e i),fun i=>T.V (e i),fun i=>T.W (e i)⟩

theorem reindex730_exact {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (e:Fin 21≃I):(reindex730 e T).BrentExact:=by
  classical
  intro p q q' s s' p'
  change (∑ i,T.U (e i) p q*T.V (e i) q' s*T.W (e i) s' p')=_
  calc
    (∑ i:Fin 21,T.U (e i) p q*T.V (e i) q' s*T.W (e i) s' p')=
      ∑ i:I,T.U i p q*T.V i q' s*T.W i s' p':=
        Equiv.sum_comp e (fun i:I=>T.U i p q*T.V i q' s*T.W i s' p')
    _=_:=h p q q' s s' p'

theorem reindex730_activeSlice (e:Fin 21≃I) (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (C:Mat3 (K:=K)):activeSlice (reindex730 e T) C=(activeSlice T C).map e.symm.toEmbedding:=by
  classical
  ext j
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hj
    exact Finset.mem_map.mpr ⟨e j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,by simp⟩
  · intro hj
    obtain ⟨x,hx,hxe⟩:=Finset.mem_map.mp hj
    have he:e.symm x=j:=hxe
    rw [←he]
    have hh: T.gamma C x≠0:=(Finset.mem_filter.mp hx).2
    change T.gamma C (e (e.symm x))≠0
    simpa using hh

#print axioms extend_designated730
#print axioms slot730A0
#print axioms support_reindex730
#print axioms reindex730_exact
#print axioms reindex730_activeSlice
end M3Low223
