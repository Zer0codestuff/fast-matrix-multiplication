import OneMiss222GraphData

namespace M3Critical776
open M3Single222 M3Graph

def fiveX776 (k d:Nat) (l:Label):Bool:=
  labAt l d == 0 && labAt l (3-k-d) == 5

def fiveExteriorA776 (g:Graph) (k d j:Nat) (l:Label):Bool:=
  labAt l (3-k-d) == j && !oneMissAnn222 g k d l

def fiveOK776 (g:Graph) (k d:Nat) (l:Label):Bool:=
  (!oneMissAnn222 g k d l || assigned ns222 l) &&
  (labAt l k != 0 || oneMissAnn222 g k d l) &&
  (labAt l k != 0 || labAt l d != 0) &&
  (!oneMissAnn222 g k d l || labAt l k == 0 ||
    labAt l (3-k-d) == 0 || labAt l (3-k-d) == 1) &&
  (labAt l d != 0 || labAt l (3-k-d) == 0 ||
    labAt l (3-k-d) == 1 || labAt l (3-k-d) == 5)

structure FiveGraph776 (g:Graph) (k d:Nat) where
  X : Label
  z : Label
  XKnown:X∈baseLabels ns222 g++singleCompletion ns222 g
  zKnown:z∈baseLabels ns222 g++singleCompletion ns222 g
  Xold:labAt X d=0
  XnotA:labAt X (3-k-d)=5
  zOld:labAt z d=0
  zB:labAt z k=1
  count5:((baseLabels ns222 g++singleCompletion ns222 g).filter (oneMissAnn222 g k d)).length=5
  countX:((baseLabels ns222 g++singleCompletion ns222 g).filter (fiveX776 k d)).length=1
  countA0:((baseLabels ns222 g++singleCompletion ns222 g).filter (fiveExteriorA776 g k d 0)).length=1
  countA1:((baseLabels ns222 g++singleCompletion ns222 g).filter (fiveExteriorA776 g k d 1)).length=1
  allOK:(lowLabelList222 g).all (fiveOK776 g k d)=true

def graph776 : Graph:=⟨7,7,6⟩

def firstFive776 : FiveGraph776 graph776 2 0 where
  X:=(0,5,5)
  z:=(0,0,1)
  XKnown:=by decide
  zKnown:=by decide
  Xold:=by decide
  XnotA:=by decide
  zOld:=by decide
  zB:=by decide
  count5:=by decide
  countX:=by decide
  countA0:=by decide
  countA1:=by decide
  allOK:=by decide

def secondFive776 : FiveGraph776 graph776 0 2 where
  X:=(5,5,0)
  z:=(1,0,0)
  XKnown:=by decide
  zKnown:=by decide
  Xold:=by decide
  XnotA:=by decide
  zOld:=by decide
  zB:=by decide
  count5:=by decide
  countX:=by decide
  countA0:=by decide
  countA1:=by decide
  allOK:=by decide

#print axioms firstFive776
#print axioms secondFive776
end M3Critical776
