import Mathlib.Tactic.IntervalCases
import BR09ConstraintProof0Pack
import BR09ConstraintProof1Pack
import BR09ConstraintProof2Pack


/- SOURCE R09ConstraintTransportComplete.lean -/
namespace M3R09Linear
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem constraintTransport_all (rev:Bool) (s:Nat) (hs:s<39):constraintTransportSpaceCheck rev s=true:=by
  interval_cases s
  · exact c0 rev
  · exact c1 rev
  · exact c2 rev
  · exact c3 rev
  · exact c4 rev
  · exact c5 rev
  · exact c6 rev
  · exact c7 rev
  · exact c8 rev
  · exact c9 rev
  · exact c10 rev
  · exact c11 rev
  · exact c12 rev
  · exact c13 rev
  · exact c14 rev
  · exact c15 rev
  · exact c16 rev
  · exact c17 rev
  · exact c18 rev
  · exact c19 rev
  · exact c20 rev
  · exact c21 rev
  · exact c22 rev
  · exact c23 rev
  · exact c24 rev
  · exact c25 rev
  · exact c26 rev
  · exact c27 rev
  · exact c28 rev
  · exact c29 rev
  · exact c30 rev
  · exact c31 rev
  · exact c32 rev
  · exact c33 rev
  · exact c34 rev
  · exact c35 rev
  · exact c36 rev
  · exact c37 rev
  · exact c38 rev
end M3R09Linear
#print axioms M3R09Linear.constraintTransport_all
