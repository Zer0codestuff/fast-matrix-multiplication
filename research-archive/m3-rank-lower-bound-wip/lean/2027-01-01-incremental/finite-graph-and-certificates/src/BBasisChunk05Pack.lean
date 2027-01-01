import BZeroAffineBasePack


/- SOURCE R09BasisCheck5.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c15:∀ j:Fin 9, basisCheck 15 j.val=true:=by decide
theorem c16:∀ j:Fin 9, basisCheck 16 j.val=true:=by decide
theorem c17:∀ j:Fin 9, basisCheck 17 j.val=true:=by decide
end M3R09Linear.Basis

/- SOURCE R09BasisCheck6.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c18:∀ j:Fin 9, basisCheck 18 j.val=true:=by decide
theorem c19:∀ j:Fin 9, basisCheck 19 j.val=true:=by decide
theorem c20:∀ j:Fin 9, basisCheck 20 j.val=true:=by decide
end M3R09Linear.Basis
