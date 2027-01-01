import Labeling730
/-! Unique assigned-literal indexing of the distinct 627 residual.
All thirteen labels have multiplicity one. -/
namespace M3Low627
open M3Graph
variable {I:Type*} [Fintype I] [DecidableEq I]

def graph627:Graph:=⟨6,29,27⟩
def label627:Fin 13→Label:=
  ![(0,1,0),(1,0,0),(5,0,2),(5,1,1),(1,5,1),(0,5,2),(0,5,5),
    (1,5,5),(5,0,5),(5,1,5),(5,5,0),(5,5,1),(5,5,2)]
def label627List:List Label:=(List.finRange 13).map label627

theorem label627_count_one:∀j:Fin 13,
    ((baseLabels ns223 graph627++singleCompletion ns223 graph627).filter (·==label627 j)).length=1:=by decide

theorem label627_cover:(baseLabels ns223 graph627++singleCompletion ns223 graph627).all
    (fun l=>label627List.contains l)=true:=by decide

theorem label627_injective:Function.Injective label627:=by decide

structure Labeling627 (F:StationFamilies I ns223) where
  designated : Fin 13→I
  injective : Function.Injective designated
  correct : ∀j,F.label (designated j)=label627 j
  covers : ∀x,assigned ns223 (F.label x)=true→∃j,designated j=x

namespace Labeling627

theorem ofGraph (F:StationFamilies I ns223) (hg:F.graph=graph627):Nonempty (Labeling627 F):=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu(j:Fin 13):∃!x:I,F.label x=label627 j ∧ assigned ns223 (label627 j)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg];exact label627_count_one j)
  let d:Fin 13→I:=fun j=>Classical.choose (hu j)
  have hd(j:Fin 13):F.label (d j)=label627 j:=(Classical.choose_spec (hu j)).1.1
  refine ⟨⟨d,?_,hd,?_⟩⟩
  · intro j k he
    exact label627_injective ((hd j).symm.trans ((congrArg F.label he).trans (hd k)))
  · intro z hz
    have hm:=M3Weighted233.literal_assigned_mem L hs hz
    change F.label z∈baseLabels ns223 F.graph++singleCompletion ns223 F.graph at hm
    rw [hg] at hm
    have hc:=List.all_eq_true.mp label627_cover _ hm
    obtain ⟨j,hj,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
    exact ⟨j,((Classical.choose_spec (hu j)).2 z ⟨he.symm,by simpa [he] using hz⟩).symm⟩

end Labeling627
#print axioms label627_count_one
#print axioms label627_cover
#print axioms label627_injective
#print axioms Labeling627.ofGraph
end M3Low627
