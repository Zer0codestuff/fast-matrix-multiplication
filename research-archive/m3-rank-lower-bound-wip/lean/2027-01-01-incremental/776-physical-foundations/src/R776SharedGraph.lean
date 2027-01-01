import R776FiveGraph
import Mathlib.Tactic.Tauto

namespace M3Critical776
open M3Single222 M3Graph

def sharedExterior776 (g:Graph)(k d:Nat)(l:Label):Bool:=
  !oneMissAnn222 g k d l && labAt l d != 0

def solo0_776:Label:=(5,0,5)
def solo1_776:Label:=(5,1,5)

def sharedOK776 (g:Graph)(l:Label):Bool:=
  (sharedExterior776 g 2 0 l == sharedExterior776 g 0 2 l) &&
  (sharedExterior776 g 2 0 l || l == solo0_776 || l == solo1_776 ||
    labAt l 0 == 0 || labAt l 2 == 0) &&
  (labAt l 0 != 0 || labAt l 2 != 0)

theorem shared_graph776 : (lowLabelList222 graph776).all (sharedOK776 graph776)=true:=by decide

theorem solo0_known776 : solo0_776∈baseLabels ns222 graph776++singleCompletion ns222 graph776:=by decide
theorem solo1_known776 : solo1_776∈baseLabels ns222 graph776++singleCompletion ns222 graph776:=by decide

theorem solo0_count776 :
    ((baseLabels ns222 graph776++singleCompletion ns222 graph776).filter (·==solo0_776)).length=1:=by decide
theorem solo1_count776 :
    ((baseLabels ns222 graph776++singleCompletion ns222 graph776).filter (·==solo1_776)).length=1:=by decide

#print axioms shared_graph776
#print axioms solo0_known776
#print axioms solo1_known776
#print axioms solo0_count776
#print axioms solo1_count776
end M3Critical776
