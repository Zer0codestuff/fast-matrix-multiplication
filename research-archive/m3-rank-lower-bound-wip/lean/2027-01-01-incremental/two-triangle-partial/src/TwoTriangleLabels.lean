import CWeighted233Proof11
import PhysicalBroadPartial

/-! Exact 11 known / 10 unknown index transport for [14,11,7].
The generic multiplicity-one reconstruction lemmas are reused from the
immutable weighted233 package. No geometric hypothesis is added. -/
namespace M3TwoTriangle
open M3Graph M3Foundation
variable {I:Type*} [Fintype I] [DecidableEq I]

def graphTwoTriangle : Graph := ⟨14,11,7⟩
def labelTwoTriangle : Fin 11→Label :=
  ![(0,1,1),(1,0,0),(0,5,0),(1,1,5),(5,0,1),
    (0,5,5),(1,5,5),(5,0,5),(5,1,5),(5,5,0),(5,5,1)]
def labelTwoTriangleList:List Label:=(List.finRange 11).map labelTwoTriangle

theorem labelTwoTriangle_inj:Function.Injective labelTwoTriangle:=by decide
theorem labelTwoTriangle_count:∀s:Fin 11,
    ((baseLabels ns222 graphTwoTriangle++singleCompletion ns222 graphTwoTriangle).filter (·==labelTwoTriangle s)).length=1:=by decide
theorem labelTwoTriangle_cover:(baseLabels ns222 graphTwoTriangle++singleCompletion ns222 graphTwoTriangle).all
    (fun l=>labelTwoTriangleList.contains l)=true:=by decide

structure TwoTriangleLabeling (F:StationFamilies I ns222) where
  designated:Fin 11→I
  injective:Function.Injective designated
  correct:∀s,F.label (designated s)=labelTwoTriangle s
  covers:∀x,assigned ns222 (F.label x)=true→∃s,designated s=x

namespace TwoTriangleLabeling
noncomputable def ofGraph (F:StationFamilies I ns222) (hg:F.graph=graphTwoTriangle):TwoTriangleLabeling F:=by
  classical
  have hs:∀a<3,ns222.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu (s:Fin 11):∃!x:I,F.label x=labelTwoTriangle s∧assigned ns222 (labelTwoTriangle s)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg];exact labelTwoTriangle_count s)
  let d:Fin 11→I:=fun s=>Classical.choose (hu s)
  have hd:∀s,F.label (d s)=labelTwoTriangle s∧assigned ns222 (labelTwoTriangle s)=true:=
    fun s=>(Classical.choose_spec (hu s)).1
  refine ⟨d,fun a b he=>labelTwoTriangle_inj ((hd a).1.symm.trans ((congrArg F.label he).trans (hd b).1)),
    fun s=>(hd s).1,?_⟩
  intro x hx
  have hm:=M3Weighted233.literal_assigned_mem L hs hx
  change F.label x∈baseLabels ns222 F.graph++singleCompletion ns222 F.graph at hm
  rw [hg] at hm
  have hc:=List.all_eq_true.mp labelTwoTriangle_cover _ hm
  obtain ⟨s,hs0,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
  refine ⟨s,?_⟩
  apply ((Classical.choose_spec (hu s)).2 x ⟨he.symm,by simpa [he] using hx⟩).symm

variable {F:StationFamilies I ns222} (D:TwoTriangleLabeling F)

noncomputable def assignedEquiv : Fin 11 ≃ {x:I // assigned ns222 (F.label x)=true} := by
  classical
  let f:Fin 11→{x:I // assigned ns222 (F.label x)=true}:=fun j=>⟨D.designated j,by
    rw [D.correct]; fin_cases j <;> decide⟩
  apply Equiv.ofBijective f
  refine ⟨fun j k he=>D.injective (congrArg Subtype.val he),?_⟩
  intro x
  obtain ⟨j,hj⟩:=D.covers x.val x.property
  exact ⟨j,Subtype.ext hj⟩

include D in
theorem assigned_card : Fintype.card {x:I // assigned ns222 (F.label x)=true}=11:=by
  rw [←Fintype.card_congr D.assignedEquiv]
  decide

include D in
noncomputable def unknownEquiv (hI:Fintype.card I=21):
    Fin 10 ≃ {x:I // ¬ assigned ns222 (F.label x)=true}:=by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl,D.assigned_card,hI]
  decide

noncomputable def indexEquiv (hI:Fintype.card I=21):Fin 11 ⊕ Fin 10 ≃ I:=
  (D.assignedEquiv.sumCongr (D.unknownEquiv hI)).trans
    (Equiv.sumCompl (fun x:I=>assigned ns222 (F.label x)=true))

theorem indexEquiv_known (hI:Fintype.card I=21) (j:Fin 11):
    D.indexEquiv hI (Sum.inl j)=D.designated j:=rfl

theorem indexEquiv_unknown (hI:Fintype.card I=21) (j:Fin 10):
    assigned ns222 (F.label (D.indexEquiv hI (Sum.inr j)))=false:=by
  change assigned ns222 (F.label ((D.unknownEquiv hI j).val))=false
  have hh:¬assigned ns222 (F.label (D.unknownEquiv hI j).val)=true:=(D.unknownEquiv hI j).property
  simpa using hh

end TwoTriangleLabeling

#print axioms labelTwoTriangle_inj
#print axioms labelTwoTriangle_count
#print axioms labelTwoTriangle_cover
#print axioms TwoTriangleLabeling.ofGraph
#print axioms TwoTriangleLabeling.indexEquiv_known
#print axioms TwoTriangleLabeling.indexEquiv_unknown
end M3TwoTriangle
