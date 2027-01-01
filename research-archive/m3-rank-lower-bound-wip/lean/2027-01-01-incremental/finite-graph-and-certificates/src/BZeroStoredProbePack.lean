import BZeroAffineBasePack


/- SOURCE R09StoredCheck0.lean -/
namespace M3R09Linear.Stored
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c0:storedCheck 0=true:=by decide
theorem c1:storedCheck 1=true:=by decide
theorem c2:storedCheck 2=true:=by decide
theorem c3:storedCheck 3=true:=by decide
end M3R09Linear.Stored

#print axioms M3R09Linear.Stored.c0
#print axioms M3R09Linear.Stored.c1
#print axioms M3R09Linear.Stored.c2
#print axioms M3R09Linear.Stored.c3
