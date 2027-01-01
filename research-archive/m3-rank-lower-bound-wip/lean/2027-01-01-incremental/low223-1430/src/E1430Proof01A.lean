import Labeling730
import Mathlib.Tactic.FinCases
import Chart730Table


/- Exact body of Labeling1430.lean; imports hoisted. -/
/-! Literal labels of residual [7,28,27]. The two C2-only labels have
multiplicity two, not one; choose their two distinct representatives. -/
namespace M3Low1430
open M3Graph M3Low223
variable {I:Type*} [Fintype I] [DecidableEq I]

def graph1430 : Graph:=⟨7,28,27⟩
def label1430 : Fin 13→Label :=
  ![(0,0,2),(0,1,0),(1,0,5),(1,5,0),(1,5,1),(5,1,1),(0,5,5),
    (5,0,5),(5,1,5),(5,5,0),(5,5,1),(5,5,2),(5,5,2)]
def label1430List:List Label:=(List.finRange 13).map label1430

theorem label1430_count_one:∀j:Fin 11,
    ((baseLabels ns223 graph1430++singleCompletion ns223 graph1430).filter
      (·==label1430 ⟨j.val,by omega⟩)).length=1:=by decide

theorem label1430_count_two:
    ((baseLabels ns223 graph1430++singleCompletion ns223 graph1430).filter
      (·==label1430 11)).length=2:=by decide

theorem label1430_cover:(baseLabels ns223 graph1430++singleCompletion ns223 graph1430).all
    (fun l=>label1430List.contains l)=true:=by decide

theorem label1430_eq_cases:∀i j:Fin 13,label1430 i=label1430 j→
    i=j∨(i=11∧j=12)∨(i=12∧j=11):=by decide


structure Labeling1430 (F:StationFamilies I ns223) where
  designated : Fin 13→I
  injective : Function.Injective designated
  correct : ∀j,F.label (designated j)=label1430 j
  covers : ∀x,assigned ns223 (F.label x)=true→∃j,designated j=x

namespace Labeling1430

theorem ofGraph (F:StationFamilies I ns223) (hg:F.graph=graph1430):Nonempty (Labeling1430 F):=by
  classical
  have hs:∀a<3,ns223.size a≤5:=by
    intro a ha
    have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;> decide
  let L:=F.literal hs
  have hu(j:Fin 11):∃!x:I,F.label x=label1430 ⟨j.val,by omega⟩ ∧
      assigned ns223 (label1430 ⟨j.val,by omega⟩)=true:=
    M3Weighted233.literal_unique_label L hs _ (by rw [hg]; exact label1430_count_one j)
  let f:Fin 11→I:=fun j=>Classical.choose (hu j)
  have hf(j:Fin 11):F.label (f j)=label1430 ⟨j.val,by omega⟩∧
      assigned ns223 (label1430 ⟨j.val,by omega⟩)=true:=(Classical.choose_spec (hu j)).1
  let G:=Finset.univ.filter (fun x:I=>assigned ns223 (F.label x)=true∧F.label x=label1430 11)
  have hcard:G.card=2:=by
    change (Finset.univ.filter (fun x:I=>assigned ns223 (L.label x)=true∧L.label x=label1430 11)).card=2
    rw [label730_fiber_card L hs,hg,label1430_count_two]
  obtain ⟨x,y,hxy,hG⟩:=Finset.card_eq_two.mp hcard
  have hx:x∈G:=by rw [hG];simp
  have hy:y∈G:=by rw [hG];simp
  have hx':assigned ns223 (F.label x)=true∧F.label x=label1430 11:=by simpa [G] using hx
  have hy':assigned ns223 (F.label y)=true∧F.label y=label1430 11:=by simpa [G] using hy
  let d:Fin 13→I:=fun j=>if h:j.val<11 then f ⟨j.val,h⟩ else if j=11 then x else y
  have hd11:d 11=x:=by simp [d]
  have hd12:d 12=y:=by simp [d]
  have hd(j:Fin 13):F.label (d j)=label1430 j:=by
    by_cases hj:j.val<11
    · simpa [d,hj] using (hf ⟨j.val,hj⟩).1
    · have hJ:j=11∨j=12:=by omega
      rcases hJ with rfl|rfl
      · rw [hd11]; exact hx'.2
      · rw [hd12,hy'.2]; rfl
  refine ⟨⟨d,?_,hd,?_⟩⟩
  · intro j k he
    have hh:label1430 j=label1430 k:=(hd j).symm.trans ((congrArg F.label he).trans (hd k))
    rcases label1430_eq_cases j k hh with h|⟨h1,h2⟩|⟨h1,h2⟩
    · exact h
    · subst j; subst k; rw [hd11,hd12] at he; exact False.elim (hxy he)
    · subst j; subst k; rw [hd11,hd12] at he; exact False.elim (hxy he.symm)
  · intro z hz
    have hm:=M3Weighted233.literal_assigned_mem L hs hz
    change F.label z∈baseLabels ns223 F.graph++singleCompletion ns223 F.graph at hm
    rw [hg] at hm
    have hc:=List.all_eq_true.mp label1430_cover _ hm
    obtain ⟨j,hj,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp hc)
    by_cases hJ:j.val<11
    · refine ⟨j,?_⟩
      have hh:=((Classical.choose_spec (hu ⟨j.val,hJ⟩)).2 z ⟨he.symm,by simpa [he] using hz⟩).symm
      simpa [d,hJ,f] using hh
    · have hJ':j=11∨j=12:=by omega
      have hlabel:F.label z=label1430 11:=by
        rcases hJ' with rfl|rfl <;> exact he.symm
      have hmem:z∈G:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hlabel⟩
      rw [hG] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl|rfl
      · exact ⟨11,hd11⟩
      · exact ⟨12,hd12⟩

end Labeling1430

#print axioms label1430_count_one
#print axioms label1430_count_two
#print axioms label1430_cover
#print axioms label1430_eq_cases
#print axioms Labeling1430.ofGraph
end M3Low1430

/- Exact body of Supports1430.lean; imports hoisted. -/
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Atoms M3PlaneFilter

def A0set1430:Finset (Fin 21):={0,1,6}
def A1set1430:Finset (Fin 21):={2,3,4}
def B0set1430:Finset (Fin 21):={0,2,7}
def B1set1430:Finset (Fin 21):={1,5,8}
def C0set1430:Finset (Fin 21):={1,3,9}
def C1set1430:Finset (Fin 21):={4,5,10}
def C2set1430:Finset (Fin 21):={0,11,12}

def IB7_1430:Finset (Fin 21):={1,3,4,5,6,9,10}
def IB8_1430:Finset (Fin 21):=insert 8 IB7_1430
def IA6_1430:Finset (Fin 21):={2,4,5,7,8,10}
def CoreJ1430:Finset (Fin 21):=Finset.univ\(IB8_1430∪B0set1430)

end M3Low1430
