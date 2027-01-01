import OneMiss222GraphData

namespace M3Single222
open M3Graph M3High222

def comp15Other (k:Nat) (c:Fin 2) (l:Label):Bool:=
  has ns222 k l && labAt l 2==(1-c:Fin 2)
def comp15OK (k:Nat) (c:Fin 2) (l:Label):Bool:=
  (!has ns222 k l || has ns222 (1-k) l || labAt l 2==(1-c:Fin 2)) &&
  (!has ns222 (1-k) l || labAt l 2!=(1-c:Fin 2))

/-- The two complementary directions are handled on the identical
physical incidence pattern after selecting the appropriate orientation. -/
structure Comp15Data (g:Graph) (k:Nat) (c:Fin 2) where
  x₀ : Label
  x₁ : Label
  x : Label
  y₀ : Label
  y₁ : Label
  x0Known : x₀∈baseLabels ns222 g++singleCompletion ns222 g
  x1Known : x₁∈baseLabels ns222 g++singleCompletion ns222 g
  xKnown : x∈baseLabels ns222 g++singleCompletion ns222 g
  y0Known : y₀∈baseLabels ns222 g++singleCompletion ns222 g
  y1Known : y₁∈baseLabels ns222 g++singleCompletion ns222 g
  x0Data : labAt x₀ (1-k)=0∧labAt x₀ 2=c
  x1Data : labAt x₁ (1-k)=1∧labAt x₁ 2=c
  xData : labAt x (1-k)=5∧labAt x 2=c
  y0Data : labAt y₀ k=0∧labAt y₀ 2=(1-c:Fin 2)
  y1Data : labAt y₁ k=1∧labAt y₁ 2=(1-c:Fin 2)
  countOther : ((baseLabels ns222 g++singleCompletion ns222 g).filter (comp15Other k c)).length=2
  missB : ∀j:Fin 2,keyEdges ns222 g k j 2 c=false
  allOK : (lowLabelList222 g).all (comp15OK k c)=true

def comp15Forward : Comp15Data ⟨15,10,3⟩ 1 0 where
  x₀:=(0,5,0)
  x₁:=(1,5,0)
  x:=(5,5,0)
  y₀:=(5,0,1)
  y₁:=(5,1,1)
  x0Known:=by decide
  x1Known:=by decide
  xKnown:=by decide
  y0Known:=by decide
  y1Known:=by decide
  x0Data:=by decide
  x1Data:=by decide
  xData:=by decide
  y0Data:=by decide
  y1Data:=by decide
  countOther:=by decide
  missB:=by decide
  allOK:=by decide

def comp15Reverse : Comp15Data ⟨15,10,3⟩ 0 1 where
  x₀:=(5,0,1)
  x₁:=(5,1,1)
  x:=(5,5,1)
  y₀:=(0,5,0)
  y₁:=(1,5,0)
  x0Known:=by decide
  x1Known:=by decide
  xKnown:=by decide
  y0Known:=by decide
  y1Known:=by decide
  x0Data:=by decide
  x1Data:=by decide
  xData:=by decide
  y0Data:=by decide
  y1Data:=by decide
  countOther:=by decide
  missB:=by decide
  allOK:=by decide

#print axioms comp15Forward
#print axioms comp15Reverse
end M3Single222
