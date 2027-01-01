import BZeroAffineBasePack


/- SOURCE R09BasisCheck11.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c33:∀ j:Fin 9, basisCheck 33 j.val=true:=by decide
theorem c34:∀ j:Fin 9, basisCheck 34 j.val=true:=by decide
theorem c35:∀ j:Fin 9, basisCheck 35 j.val=true:=by decide
end M3R09Linear.Basis

/- SOURCE R09BasisCheck12.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c36:∀ j:Fin 9, basisCheck 36 j.val=true:=by decide
theorem c37:∀ j:Fin 9, basisCheck 37 j.val=true:=by decide
theorem c38:∀ j:Fin 9, basisCheck 38 j.val=true:=by decide
end M3R09Linear.Basis
