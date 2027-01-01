import CHigh222Proof05
import Weighted233StationAxes
import Mathlib.Tactic.Tauto

namespace M3Single222
open M3Graph M3High222
variable {I:Type*} [Fintype I] [DecidableEq I]

def lowLabelList222 (g:Graph):List Label:=(5,5,5)::(baseLabels ns222 g++singleCompletion ns222 g)

theorem low_label_in_list222 (F:StationFamilies I ns222) (i:I):
    F.label i∈lowLabelList222 F.graph:=by
  classical
  let L:=F.literal sizes222
  by_cases hh:assigned ns222 (F.label i)=true
  · have hm:F.label i∈L.actualAssignedList:=by
      unfold LiteralIncidence.actualAssignedList
      exact List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩),rfl⟩
    exact List.mem_cons.mpr (Or.inr ((L.completeLabelPerm sizes222).mem_iff.mpr hm))
  · have hn (a:Nat) (ha:a<3): labAt (F.label i) a=5:=by
      rcases L.valid i a ha with h|h
      · have he:has ns222 a (F.label i)=true:=decide_eq_true h
        have hA:a=0∨a=1∨a=2:=by omega
        rcases hA with rfl|rfl|rfl <;> exact False.elim (hh (by simp [assigned,he]))
      · exact h
    have h0:=hn 0 (by decide)
    have h1:=hn 1 (by decide)
    have h2:=hn 2 (by decide)
    have he:F.label i=(5,5,5):=Prod.ext h0 (Prod.ext h1 h2)
    exact List.mem_cons.mpr (Or.inl he)

theorem low_actual_label222 (F:StationFamilies I ns222) (l:Label)
    (hl:l∈baseLabels ns222 F.graph++singleCompletion ns222 F.graph):
    ∃i:I,F.label i=l:=by
  let L:=F.literal sizes222
  have hh:=((L.completeLabelPerm sizes222).mem_iff.mp hl)
  unfold LiteralIncidence.actualAssignedList at hh
  obtain ⟨i,hi,he⟩:=List.mem_map.mp hh
  exact ⟨i,he⟩

theorem low_count_predicate222 (F:StationFamilies I ns222)
    (p:Label→Bool) (hp:∀i,p (F.label i)=true→assigned ns222 (F.label i)=true):
    (Finset.univ.filter (fun i:I=>p (F.label i)=true)).card=
      ((baseLabels ns222 F.graph++singleCompletion ns222 F.graph).filter p).length:=by
  classical
  let L:=F.literal sizes222
  have hh:=((L.completeLabelPerm sizes222).filter p).length_eq
  unfold LiteralIncidence.actualAssignedList at hh
  rw [List.filter_map,List.length_map,filter_toList_card] at hh
  have he:((Finset.univ.filter (fun x:I=>assigned ns222 (L.label x)=true)).filter
        (fun x=>((p ∘ L.label) x)=true))=
      Finset.univ.filter (fun i:I=>p (F.label i)=true):=by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    change (assigned ns222 (F.label x)=true∧p (F.label x)=true)↔p (F.label x)=true
    exact ⟨And.right,fun h=>⟨hp x h,h⟩⟩
  rw [he] at hh
  exact hh.symm

def oneMissAnn222 (g:Graph) (k d:Nat) (l:Label):Bool:=annTest ns222 g l k d 0

def oneMissLabelOK222 (g:Graph) (k d a₁ b₀:Nat) (l:Label):Bool :=
  (!oneMissAnn222 g k d l || assigned ns222 l) &&
  (labAt l k != b₀ || oneMissAnn222 g k d l) &&
  (labAt l k != b₀ || labAt l d != 0) &&
  (labAt l (3-k-d) != a₁ || labAt l k != b₀) &&
  (!oneMissAnn222 g k d l || labAt l k == b₀ || labAt l (3-k-d) == 0 || labAt l (3-k-d) == 1)

def oneMissExtra222 (g:Graph) (k d a₁ b₀:Nat) (l:Label):Bool :=
  oneMissAnn222 g k d l && labAt l k != b₀ && labAt l (3-k-d)==a₁

/-- Exact finite witnesses; A1 is the A atom missed by B0. -/
structure OneMissGraph222 (g:Graph) (k d:Nat) where
  a₁ : Fin 2
  b₀ : Fin 2
  X : Label
  z : Label
  XKnown : X∈baseLabels ns222 g++singleCompletion ns222 g
  zKnown : z∈baseLabels ns222 g++singleCompletion ns222 g
  extraCount : ((baseLabels ns222 g++singleCompletion ns222 g).filter (oneMissExtra222 g k d a₁ b₀)).length=2
  Xold : labAt X d=0
  XnotA : labAt X (3-k-d)=5
  zPlane : oneMissAnn222 g k d z=true ∧ labAt z (3-k-d)=(1-a₁:Fin 2)
  count6 : ((baseLabels ns222 g++singleCompletion ns222 g).filter (oneMissAnn222 g k d)).length=6
  otherHit : keyEdges ns222 g k (1-b₀:Fin 2) d 0=true
  allOK : (lowLabelList222 g).all (oneMissLabelOK222 g k d a₁ b₀)=true

def missGraph7 : OneMissGraph222 ⟨7,6,6⟩ 2 0 where
  a₁:=0
  b₀:=0
  X:=(0,5,5)
  z:=(5,1,5)
  XKnown:=by decide
  zKnown:=by decide
  extraCount:=by decide
  Xold:=by decide
  XnotA:=by decide
  zPlane:=by decide
  count6:=by decide
  otherHit:=by decide
  allOK:=by decide

def missGraph15 : OneMissGraph222 ⟨15,6,6⟩ 2 0 where
  a₁:=0
  b₀:=0
  X:=(0,5,5)
  z:=(5,1,5)
  XKnown:=by decide
  zKnown:=by decide
  extraCount:=by decide
  Xold:=by decide
  XnotA:=by decide
  zPlane:=by decide
  count6:=by decide
  otherHit:=by decide
  allOK:=by decide

def missGraph11 : OneMissGraph222 ⟨11,7,6⟩ 0 1 where
  a₁:=1
  b₀:=1
  X:=(5,0,5)
  z:=(5,5,0)
  XKnown:=by decide
  zKnown:=by decide
  extraCount:=by decide
  Xold:=by decide
  XnotA:=by decide
  zPlane:=by decide
  count6:=by decide
  otherHit:=by decide
  allOK:=by decide

#print axioms low_label_in_list222
#print axioms low_actual_label222
#print axioms low_count_predicate222
#print axioms missGraph7
#print axioms missGraph15
#print axioms missGraph11
end M3Single222
