import Weighted233Labels
import Mathlib.Tactic.FinCases
/-! Literal labels of residual [7,29,30]. The two C2-only labels have
multiplicity two, not one; choose their two distinct representatives. -/
namespace M3Low223
open M3Graph
variable {I:Type*} [Fintype I] [DecidableEq I]

def graph730 : Graph:=⟨7,29,30⟩
def label730 : Fin 13→Label :=
  ![(0,0,2),(0,1,1),(1,0,0),(5,1,0),(1,5,1),(0,5,5),(1,5,5),
    (5,0,5),(5,1,5),(5,5,0),(5,5,1),(5,5,2),(5,5,2)]
def label730List:List Label:=(List.finRange 13).map label730

theorem label730_count_one:∀j:Fin 11,
    ((baseLabels ns223 graph730++singleCompletion ns223 graph730).filter
      (·==label730 ⟨j.val,by omega⟩)).length=1:=by decide

theorem label730_count_two:
    ((baseLabels ns223 graph730++singleCompletion ns223 graph730).filter
      (·==label730 11)).length=2:=by decide

theorem label730_cover:(baseLabels ns223 graph730++singleCompletion ns223 graph730).all
    (fun l=>label730List.contains l)=true:=by decide

theorem label730_eq_cases:∀i j:Fin 13,label730 i=label730 j→
    i=j∨(i=11∧j=12)∨(i=12∧j=11):=by decide

theorem label730_fiber_card {s:Counts} {g:Graph} (L:LiteralIncidence I s g)
    (hs:∀a<3,s.size a≤5) (d:Label) :
    (Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ L.label x=d)).card=
      ((baseLabels s g++singleCompletion s g).filter (·==d)).length:=by
  classical
  have hp:=(L.completeLabelPerm hs).filter (·==d)
  have he:((Finset.univ.filter (fun x:I=>assigned s (L.label x)=true)).filter
        (fun x=>((·==d) ∘ L.label) x=true))=
      Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ L.label x=d):=by
    ext x; simp [beq_iff_eq]
  have hcount:=hp.length_eq
  unfold LiteralIncidence.actualAssignedList at hcount
  rw [List.filter_map,List.length_map,filter_toList_card,he] at hcount
  exact hcount.symm

structure Labeling730 (F:StationFamilies I ns223) where
  designated : Fin 13→I
  injective : Function.Injective designated
  correct : ∀j,F.label (designated j)=label730 j
  covers : ∀x,assigned ns223 (F.label x)=true→∃j,designated j=x

namespace Labeling730

theorem ofGraph (F:StationFamilies I ns223) (hg:F.graph=graph730):Nonempty (Labeling730 F):=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu(j:Fin 11):∃!x:I,F.label x=label730 ⟨j.val,by omega⟩ ∧
      assigned ns223 (label730 ⟨j.val,by omega⟩)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg]; exact label730_count_one j)
  let f:Fin 11→I:=fun j=>Classical.choose (hu j)
  have hf(j:Fin 11):F.label (f j)=label730 ⟨j.val,by omega⟩∧
      assigned ns223 (label730 ⟨j.val,by omega⟩)=true:=(Classical.choose_spec (hu j)).1
  let G:=Finset.univ.filter (fun x:I=>assigned ns223 (F.label x)=true∧F.label x=label730 11)
  have hcard:G.card=2:=by
    change (Finset.univ.filter (fun x:I=>assigned ns223 (L.label x)=true∧L.label x=label730 11)).card=2
    rw [label730_fiber_card L hs,hg,label730_count_two]
  obtain ⟨x,y,hxy,hG⟩:=Finset.card_eq_two.mp hcard
  have hx:x∈G:=by rw [hG];simp
  have hy:y∈G:=by rw [hG];simp
  have hx':assigned ns223 (F.label x)=true∧F.label x=label730 11:=by simpa [G] using hx
  have hy':assigned ns223 (F.label y)=true∧F.label y=label730 11:=by simpa [G] using hy
  let d:Fin 13→I:=fun j=>if h:j.val<11 then f ⟨j.val,h⟩ else if j=11 then x else y
  have hd11:d 11=x:=by simp [d]
  have hd12:d 12=y:=by simp [d]
  have hd(j:Fin 13):F.label (d j)=label730 j:=by
    by_cases hj:j.val<11
    · simpa [d,hj] using (hf ⟨j.val,hj⟩).1
    · have hJ:j=11∨j=12:=by omega
      rcases hJ with rfl|rfl
      · rw [hd11]; exact hx'.2
      · rw [hd12,hy'.2]; rfl
  refine ⟨⟨d,?_,hd,?_⟩⟩
  · intro j k he
    have hh:label730 j=label730 k:=(hd j).symm.trans ((congrArg F.label he).trans (hd k))
    rcases label730_eq_cases j k hh with h|⟨h1,h2⟩|⟨h1,h2⟩
    · exact h
    · subst j; subst k; rw [hd11,hd12] at he; exact False.elim (hxy he)
    · subst j; subst k; rw [hd11,hd12] at he; exact False.elim (hxy he.symm)
  · intro z hz
    have hm:=M3Weighted233.literal_assigned_mem L hs hz
    change F.label z∈baseLabels ns223 F.graph++singleCompletion ns223 F.graph at hm
    rw [hg] at hm
    have hc:=List.all_eq_true.mp label730_cover _ hm
    obtain ⟨j,hj,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
    by_cases hJ:j.val<11
    · refine ⟨j,?_⟩
      have hh:=((Classical.choose_spec (hu ⟨j.val,hJ⟩)).2 z ⟨he.symm,by simpa [he] using hz⟩).symm
      simpa [d,hJ,f] using hh
    · have hJ':j=11∨j=12:=by omega
      have hlabel:F.label z=label730 11:=by
        rcases hJ' with rfl|rfl <;> exact he.symm
      have hmem:z∈G:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hlabel⟩
      rw [hG] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl|rfl
      · exact ⟨11,hd11⟩
      · exact ⟨12,hd12⟩

end Labeling730

#print axioms label730_count_one
#print axioms label730_count_two
#print axioms label730_cover
#print axioms label730_eq_cases
#print axioms label730_fiber_card
#print axioms Labeling730.ofGraph
end M3Low223
