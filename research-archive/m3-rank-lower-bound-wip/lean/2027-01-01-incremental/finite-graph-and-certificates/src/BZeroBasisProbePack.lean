import BZeroAffineBasePack


/- SOURCE R09BasisCheck0.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c0:∀ j:Fin 9, basisCheck 0 j.val=true:=by decide
theorem c1:∀ j:Fin 9, basisCheck 1 j.val=true:=by decide
theorem c2:∀ j:Fin 9, basisCheck 2 j.val=true:=by decide
end M3R09Linear.Basis

#print axioms M3R09Linear.Basis.c0
#print axioms M3R09Linear.Basis.c1
#print axioms M3R09Linear.Basis.c2
