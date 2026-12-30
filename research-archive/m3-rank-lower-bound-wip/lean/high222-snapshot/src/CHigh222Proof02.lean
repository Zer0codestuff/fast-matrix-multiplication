import BPlanePhysicalFamily
import Profiles

/-! Canonical source body: High222Data -/

/-! Concrete finite representatives in AB,BC,CA mask order. All
station sizes are two; exact graph facts are checked by the kernel. -/
namespace M3High222
open M3Graph

theorem sizes222 : ∀a<3,ns222.size a≤5:=by
  intro a ha
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with rfl|rfl|rfl <;>decide

def planeEightKnown (g:Graph) (k d j:Nat):Bool:=
  Ops.bool.exactly 8 (slots ns222) (Signal.inPlane Ops.bool ns222 (keyEdges ns222 g) (3-k-d) d j)

def planeEightForced (g:Graph) (k d j:Nat):Bool:=
  Signal.forcedEight Ops.bool ns222 (keyEdges ns222 g) (3-k-d) d j

theorem data14 :
    (baseLabels ns222 ⟨14,11,1⟩++singleCompletion ns222 ⟨14,11,1⟩).length=11 ∧
    planeEightForced ⟨14,11,1⟩ 2 0 1=true ∧
    planeEightForced ⟨14,11,1⟩ 0 2 1=true ∧
    keyEdges ns222 ⟨14,11,1⟩ 0 1 2 1=false:=by decide

theorem data7 :
    (baseLabels ns222 ⟨7,10,3⟩++singleCompletion ns222 ⟨7,10,3⟩).length=11 ∧
    planeEightForced ⟨7,10,3⟩ 1 2 0=true ∧
    planeEightForced ⟨7,10,3⟩ 0 2 1=true:=by decide

theorem data10 :
    (baseLabels ns222 ⟨10,11,3⟩++singleCompletion ns222 ⟨10,11,3⟩).length=11 ∧
    planeEightKnown ⟨10,11,3⟩ 0 1 0=true ∧
    planeEightKnown ⟨10,11,3⟩ 0 2 1=true ∧
    keyEdges ns222 ⟨10,11,3⟩ 1 0 2 1=true:=by decide

#print axioms data14
#print axioms data7
#print axioms data10
end M3High222
