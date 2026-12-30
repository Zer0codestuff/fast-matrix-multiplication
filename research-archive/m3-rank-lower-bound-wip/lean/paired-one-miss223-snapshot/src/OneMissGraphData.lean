import TwinGraphLabels

/-! Exact canonical representatives [8,47,31] and [12,55,23].
The selected C is respectively index 1 or 0. Old A0/A1 and Bmiss/Bother
use the reversed numbering 1,0. Finite checks include the absent label. -/
namespace M3OneMiss
open M3Graph M3Twin
variable {I:Type*} [Fintype I] [DecidableEq I]

def oneMissAnn (g:Graph) (c:Fin 3) (l:Label):Bool:=annTest ns223 g l 1 2 c

def oneMissLabelOK (g:Graph) (c:Fin 3) (l:Label):Bool :=
  (!oneMissAnn g c l || assigned ns223 l) &&
  (labAt l 1 != 1 || oneMissAnn g c l) &&
  (labAt l 1 != 1 || labAt l 2 != c.val) &&
  (labAt l 0 != 0 || labAt l 1 != 1) &&
  (!oneMissAnn g c l || labAt l 1 == 1 || labAt l 0 == 0 || labAt l 0 == 1)

structure OneMissGraphData (g:Graph) where
  c : Fin 3
  e : Label
  f : Label
  X : Label
  y : Fin 2→Label
  z : Fin 2→Label
  cy : Fin 2→Fin 3
  eKnown : e∈baseLabels ns223 g++singleCompletion ns223 g
  fKnown : f∈baseLabels ns223 g++singleCompletion ns223 g
  XKnown : X∈baseLabels ns223 g++singleCompletion ns223 g
  yKnown : ∀j,y j∈baseLabels ns223 g++singleCompletion ns223 g
  zKnown : ∀j,z j∈baseLabels ns223 g++singleCompletion ns223 g
  efNe : e≠f
  ePlane : oneMissAnn g c e=true ∧ labAt e 1≠1 ∧ labAt e 0=0
  fPlane : oneMissAnn g c f=true ∧ labAt f 1≠1 ∧ labAt f 0=0
  Xold : labAt X 2=c
  XnotA : labAt X 0=5
  yNe : y 0≠y 1
  yOther : ∀j,labAt (y j) 1=0
  yC : ∀j,labAt (y j) 2=cy j
  cyNe : ∀j,cy j≠c
  yOutside : ∀j,oneMissAnn g c (y j)=false
  zInside : ∀j,oneMissAnn g c (z j)=true ∧ labAt (z j) 2=cy j
  count6 : ((baseLabels ns223 g++singleCompletion ns223 g).filter (oneMissAnn g c)).length=6
  otherHit : keyEdges ns223 g 1 0 2 c=true
  allOK : (twinLabelList g).all (oneMissLabelOK g c)=true

def oneMissGraph8 : OneMissGraphData ⟨8,47,31⟩ where
  c:=1
  e:=(0,5,0)
  f:=(0,5,2)
  X:=(5,0,1)
  y:=![(5,0,0),(5,0,2)]
  z:=![(1,1,0),(5,1,2)]
  cy:=![0,2]
  eKnown:=by decide
  fKnown:=by decide
  XKnown:=by decide
  yKnown:=by decide
  zKnown:=by decide
  efNe:=by decide
  ePlane:=by decide
  fPlane:=by decide
  Xold:=by decide
  XnotA:=by decide
  yNe:=by decide
  yOther:=by decide
  yC:=by decide
  cyNe:=by decide
  yOutside:=by decide
  zInside:=by decide
  count6:=by decide
  otherHit:=by decide
  allOK:=by decide

def oneMissGraph12 : OneMissGraphData ⟨12,55,23⟩ where
  c:=0
  e:=(0,5,1)
  f:=(0,5,2)
  X:=(5,5,0)
  y:=![(5,0,1),(5,0,2)]
  z:=![(5,1,1),(5,1,2)]
  cy:=![1,2]
  eKnown:=by decide
  fKnown:=by decide
  XKnown:=by decide
  yKnown:=by decide
  zKnown:=by decide
  efNe:=by decide
  ePlane:=by decide
  fPlane:=by decide
  Xold:=by decide
  XnotA:=by decide
  yNe:=by decide
  yOther:=by decide
  yC:=by decide
  cyNe:=by decide
  yOutside:=by decide
  zInside:=by decide
  count6:=by decide
  otherHit:=by decide
  allOK:=by decide

theorem actual_label_exists (F:StationFamilies I ns223) (l:Label)
    (hl:l∈baseLabels ns223 F.graph++singleCompletion ns223 F.graph):
    ∃i:I,F.label i=l:=by
  let L:=F.literal sizes223
  have hh:=((L.completeLabelPerm sizes223).mem_iff.mp hl)
  unfold LiteralIncidence.actualAssignedList at hh
  obtain ⟨i,hi,he⟩:=List.mem_map.mp hh
  exact ⟨i,he⟩

#print axioms oneMissGraph8
#print axioms oneMissGraph12
#print axioms actual_label_exists
end M3OneMiss
