import Weighted233Labels
import Labeling730Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact [6,6,6] odd matching known-label order from the audited
analytic chart, then nine remaining labels. The finite graph masks
are not display aliases. -/
namespace M3Odd222
open M3Graph M3Foundation M3Native M3Atoms M3Integration M3Low223
variable {I:Type*} [Fintype I] [DecidableEq I]
def oddGraph666 : Graph:=⟨6,6,6⟩
def oddLabel666 : Fin 12→Label :=
  ![(0,1,5),(0,5,1),(1,0,5),(1,5,0),(5,0,1),(5,1,0),
    (0,5,5),(1,5,5),(5,0,5),(5,1,5),(5,5,0),(5,5,1)]
def oddLabel666List:List Label:=(List.finRange 12).map oddLabel666

theorem oddLabel666_inj:Function.Injective oddLabel666:=by decide
theorem oddLabel666_count:∀s:Fin 12,
    ((baseLabels ns222 oddGraph666++singleCompletion ns222 oddGraph666).filter (·==oddLabel666 s)).length=1:=by decide
theorem oddLabel666_cover:(baseLabels ns222 oddGraph666++singleCompletion ns222 oddGraph666).all
    (fun l=>oddLabel666List.contains l)=true:=by decide

structure OddLabeling666 (F:StationFamilies I ns222) where
  designated:Fin 12→I
  injective:Function.Injective designated
  correct:∀s,F.label (designated s)=oddLabel666 s
  covers:∀x,assigned ns222 (F.label x)=true→∃s,designated s=x

namespace OddLabeling666
noncomputable def ofGraph (F:StationFamilies I ns222) (hg:F.graph=oddGraph666):OddLabeling666 F:=by
  classical
  have hs:∀a<3,ns222.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu (s:Fin 12):∃!x:I,F.label x=oddLabel666 s∧assigned ns222 (oddLabel666 s)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg];exact oddLabel666_count s)
  let d:Fin 12→I:=fun s=>Classical.choose (hu s)
  have hd:∀s,F.label (d s)=oddLabel666 s∧assigned ns222 (oddLabel666 s)=true:=
    fun s=>(Classical.choose_spec (hu s)).1
  refine ⟨d,fun a b he=>oddLabel666_inj ((hd a).1.symm.trans ((congrArg F.label he).trans (hd b).1)),
    fun s=>(hd s).1,?_⟩
  intro x hx
  have hm:=M3Weighted233.literal_assigned_mem L hs hx
  change F.label x∈baseLabels ns222 F.graph++singleCompletion ns222 F.graph at hm
  rw [hg] at hm
  have hc:=List.all_eq_true.mp oddLabel666_cover _ hm
  obtain ⟨s,hs0,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
  refine ⟨s,?_⟩
  apply ((Classical.choose_spec (hu s)).2 x ⟨he.symm,by simpa [he] using hx⟩).symm

theorem assigned_iff {F:StationFamilies I ns222} (D:OddLabeling666 F) (x:I):
    assigned ns222 (F.label x)=true ↔ x∈Finset.univ.image D.designated:=by
  classical
  constructor
  · intro hx;obtain ⟨s,rfl⟩:=D.covers x hx;exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  · intro hx;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hx
    rw [D.correct]
    fin_cases s <;> decide

theorem unassigned_card {F:StationFamilies I ns222} (D:OddLabeling666 F) (hI:Fintype.card I=21):
    (Finset.univ.filter fun x:I=>assigned ns222 (F.label x)=false).card=9:=by
  classical
  have hA:(Finset.univ.filter fun x:I=>assigned ns222 (F.label x)=true).card=12:=by
    have he:Finset.univ.filter (fun x:I=>assigned ns222 (F.label x)=true)=Finset.univ.image D.designated:=by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact D.assigned_iff x
    rw [he,Finset.card_image_of_injective _ D.injective]
    decide
  have hsum:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun x:I=>assigned ns222 (F.label x)=true)
  simp only [Finset.card_univ,hI,hA,Bool.not_eq_true] at hsum
  omega
end OddLabeling666

theorem extend_odd_designated666 {F:StationFamilies I ns222} (D:OddLabeling666 F)
    (hI:Fintype.card I=21):
    ∃ e:Fin 21≃I,∀j:Fin 12,e (Fin.castAdd 9 j)=D.designated j := by
  classical
  let R:Set I:=Set.range D.designated
  let eA:Fin 12≃R:=Equiv.ofInjective _ D.injective
  let eS:R⊕(Rᶜ:Set I)≃I:=Equiv.Set.sumCompl R
  have hc:=Fintype.card_congr eS
  have hR:=Fintype.card_congr eA
  rw [Fintype.card_fin] at hR
  rw [Fintype.card_sum,←hR,hI] at hc
  have hC:Fintype.card (Rᶜ:Set I)=9:=by omega
  let eC:Fin 9≃(Rᶜ:Set I):=Fintype.equivOfCardEq (by simpa using hC.symm)
  let e:Fin 21≃I:=finSumFinEquiv.symm.trans ((eA.sumCongr eC).trans eS)
  refine ⟨e,?_⟩
  intro j
  change eS ((eA.sumCongr eC) (finSumFinEquiv.symm (Fin.castAdd 9 j)))=D.designated j
  have hpos:(finSumFinEquiv : Fin 12⊕Fin 9 ≃ Fin (12+9)).symm (Fin.castAdd 9 j)=Sum.inl j:=
    finSumFinEquiv_symm_apply_castAdd j
  rw [hpos]
  rfl

def oddSlot666 (a i:Nat):Finset (Fin 21):=
  Finset.univ.filter fun j=>if h:j.val<12 then labAt (oddLabel666 ⟨j.val,h⟩) a=i else False

theorem oddSlotA0 : oddSlot666 0 0 = ({0,1,6}:Finset (Fin 21)):=by decide
theorem oddSlotA1 : oddSlot666 0 1 = ({2,3,7}:Finset (Fin 21)):=by decide
theorem oddSlotB0 : oddSlot666 1 0 = ({2,4,8}:Finset (Fin 21)):=by decide
theorem oddSlotB1 : oddSlot666 1 1 = ({0,5,9}:Finset (Fin 21)):=by decide
theorem oddSlotC0 : oddSlot666 2 0 = ({3,5,10}:Finset (Fin 21)):=by decide
theorem oddSlotC1 : oddSlot666 2 1 = ({1,4,11}:Finset (Fin 21)):=by decide

theorem odd_support_reindex666 {F:StationFamilies I ns222} (D:OddLabeling666 F)
    (e:Fin 21≃I) (he:∀j:Fin 12,e (Fin.castAdd 9 j)=D.designated j)
    (a i:Nat) (ha:a<3) (hi:i<ns222.size a):
    (F.supports a i).map e.symm.toEmbedding=oddSlot666 a i:=by
  classical
  have hs:∀a<3,ns222.size a≤5:=by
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
  by_cases hj:j.val<12
  · let jj:Fin 12:=⟨j.val,hj⟩
    have hcast:Fin.castAdd 9 jj=j:=Fin.ext rfl
    have hlabel:F.label (e j)=oddLabel666 jj:=by rw [←hcast,he,D.correct]
    simp [oddSlot666,hj,hlabel,jj]
  · have hn:¬assigned ns222 (F.label (e j))=true:=by
      intro hx
      obtain ⟨q,hq⟩:=D.covers (e j) hx
      have heq:Fin.castAdd 9 q=j:=e.injective ((he q).trans hq)
      have hh:q.val=j.val:=congrArg Fin.val heq
      omega
    have hnot:labAt (F.label (e j)) a≠i:=by
      intro hEq
      apply hn
      -- assigned is the disjunction of membership in the three valid banks
      have hhas:has ns222 a (F.label (e j))=true:=by simp [has,hEq,hi]
      have hA:a=0∨a=1∨a=2:=by omega
      rcases hA with rfl|rfl|rfl <;> simp [assigned,hhas]
    simp [oddSlot666,hj,hnot]


#print axioms OddLabeling666.ofGraph
#print axioms extend_odd_designated666
#print axioms odd_support_reindex666
end M3Odd222
