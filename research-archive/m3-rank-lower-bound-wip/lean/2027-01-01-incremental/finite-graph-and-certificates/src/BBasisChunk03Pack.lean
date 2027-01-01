import BZeroAffineBasePack


/- SOURCE R09BasisCheck3.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c9:∀ j:Fin 9, basisCheck 9 j.val=true:=by decide
theorem c10:∀ j:Fin 9, basisCheck 10 j.val=true:=by decide
theorem c11:∀ j:Fin 9, basisCheck 11 j.val=true:=by decide
end M3R09Linear.Basis

/- SOURCE R09BasisCheck4.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c12:∀ j:Fin 9, basisCheck 12 j.val=true:=by decide
theorem c13:∀ j:Fin 9, basisCheck 13 j.val=true:=by decide
theorem c14:∀ j:Fin 9, basisCheck 14 j.val=true:=by decide
end M3R09Linear.Basis
