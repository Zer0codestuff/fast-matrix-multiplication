import OneMiss222GraphData

/-! The later exact one-miss plane-six companion bridge also applies
to [11,6,6]. Its incidence has the same selected old A0, missed C0,
and two B0-only extra labels as the [7,6,6] and [15,6,6] charts.
The finite record below checks every premise of that shared bridge. -/
namespace M3Single222
open M3Graph

def missGraph1166 : OneMissGraph222 ⟨11,6,6⟩ 2 0 where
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

#print axioms missGraph1166
end M3Single222
