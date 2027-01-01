import BZeroAffineBasePack


/- SOURCE R09BasisCheck1.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c3:∀ j:Fin 9, basisCheck 3 j.val=true:=by decide
theorem c4:∀ j:Fin 9, basisCheck 4 j.val=true:=by decide
theorem c5:∀ j:Fin 9, basisCheck 5 j.val=true:=by decide
end M3R09Linear.Basis

/- SOURCE R09BasisCheck2.lean -/
namespace M3R09Linear.Basis
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c6:∀ j:Fin 9, basisCheck 6 j.val=true:=by decide
theorem c7:∀ j:Fin 9, basisCheck 7 j.val=true:=by decide
theorem c8:∀ j:Fin 9, basisCheck 8 j.val=true:=by decide
end M3R09Linear.Basis
