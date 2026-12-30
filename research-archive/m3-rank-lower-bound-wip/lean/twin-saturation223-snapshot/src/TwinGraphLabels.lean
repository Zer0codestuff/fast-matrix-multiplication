import PhysicalAxisFamily
import Profiles

/-! Exact finite predicates on the two physical canonical representatives.
All singleton multiplicities are retained by the existing literal
reconstruction and no names are assumed for unassigned tape labels. -/
namespace M3Twin
open M3Graph
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem sizes223 : ∀a<3,ns223.size a≤5 := by
  intro a ha
  have hh:a=0∨a=1∨a=2:=by omega
  rcases hh with rfl|rfl|rfl <;> decide

def twinLabelList (g:Graph):List Label :=
  (5,5,5)::(baseLabels ns223 g++singleCompletion ns223 g)

def twinExterior (g:Graph) (k d j:Nat) (l:Label):Bool :=
  !annTest ns223 g l k d j && labAt l d != j

def twinLabelOK (g:Graph) (k d a cidx aidx b₀ b₁:Nat) (l:Label):Bool :=
  (twinExterior g k d cidx l == twinExterior g k a aidx l) &&
  (twinExterior g k d cidx l || labAt l d == cidx || labAt l a == aidx ||
    labAt l k == b₀ || labAt l k == b₁) &&
  (!annTest ns223 g l k d cidx || assigned ns223 l) &&
  (!annTest ns223 g l k a aidx || assigned ns223 l)

theorem label_in_twinList (F:StationFamilies I ns223) (i:I):
    F.label i∈twinLabelList F.graph:=by
  classical
  let L:=F.literal sizes223
  by_cases hh:assigned ns223 (F.label i)=true
  · have hm:F.label i∈L.actualAssignedList:=by
      unfold LiteralIncidence.actualAssignedList
      exact List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩),rfl⟩
    exact List.mem_cons.mpr (Or.inr ((L.completeLabelPerm sizes223).mem_iff.mpr hm))
  · have hn (a:Nat) (ha:a<3): labAt (F.label i) a=5:=by
      rcases L.valid i a ha with h|h
      · have he:has ns223 a (F.label i)=true:=decide_eq_true h
        have hA:a=0∨a=1∨a=2:=by omega
        rcases hA with rfl|rfl|rfl <;> exact False.elim (hh (by simp [assigned,he]))
      · exact h
    have h0:=hn 0 (by decide)
    have h1:=hn 1 (by decide)
    have h2:=hn 2 (by decide)
    have he:F.label i=(5,5,5):=Prod.ext h0 (Prod.ext h1 h2)
    exact List.mem_cons.mpr (Or.inl he)

theorem count_predicate_actual (F:StationFamilies I ns223)
    (p:Label→Bool) (hp:∀i,p (F.label i)=true→assigned ns223 (F.label i)=true) :
    (Finset.univ.filter (fun i:I=>p (F.label i)=true)).card=
      ((baseLabels ns223 F.graph++singleCompletion ns223 F.graph).filter p).length := by
  classical
  let L:=F.literal sizes223
  have hh:=((L.completeLabelPerm sizes223).filter p).length_eq
  unfold LiteralIncidence.actualAssignedList at hh
  rw [List.filter_map,List.length_map,filter_toList_card] at hh
  have he:((Finset.univ.filter (fun x:I=>assigned ns223 (L.label x)=true)).filter
        (fun x=>((p ∘ L.label) x)=true))=
      Finset.univ.filter (fun i:I=>p (F.label i)=true):=by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    change (assigned ns223 (F.label x)=true∧p (F.label x)=true)↔p (F.label x)=true
    exact ⟨And.right,fun h=>⟨hp x h,h⟩⟩
  rw [he] at hh
  exact hh.symm

theorem twinGraph14_data :
    ((baseLabels ns223 ⟨14,14,22⟩++singleCompletion ns223 ⟨14,14,22⟩).filter
      (fun l=>annTest ns223 ⟨14,14,22⟩ l 2 1 1)).length=8 ∧
    ((baseLabels ns223 ⟨14,14,22⟩++singleCompletion ns223 ⟨14,14,22⟩).filter
      (fun l=>annTest ns223 ⟨14,14,22⟩ l 2 0 1)).length=8 ∧
    keyEdges ns223 ⟨14,14,22⟩ 0 1 1 1=true ∧
    (twinLabelList ⟨14,14,22⟩).all (twinLabelOK ⟨14,14,22⟩ 2 1 0 1 1 1 2)=true := by
  decide

theorem twinGraph10_data :
    ((baseLabels ns223 ⟨10,39,15⟩++singleCompletion ns223 ⟨10,39,15⟩).filter
      (fun l=>annTest ns223 ⟨10,39,15⟩ l 0 2 2)).length=8 ∧
    ((baseLabels ns223 ⟨10,39,15⟩++singleCompletion ns223 ⟨10,39,15⟩).filter
      (fun l=>annTest ns223 ⟨10,39,15⟩ l 0 1 0)).length=8 ∧
    keyEdges ns223 ⟨10,39,15⟩ 1 0 2 2=true ∧
    (twinLabelList ⟨10,39,15⟩).all (twinLabelOK ⟨10,39,15⟩ 0 2 1 2 0 0 1)=true := by
  decide

#print axioms sizes223
#print axioms label_in_twinList
#print axioms count_predicate_actual
#print axioms twinGraph14_data
#print axioms twinGraph10_data
end M3Twin
