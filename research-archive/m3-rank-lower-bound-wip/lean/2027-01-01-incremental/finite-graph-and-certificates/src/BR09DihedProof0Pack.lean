import BR09PolyCorePack


/- SOURCE R09dihedProof0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem dihedCheck0_0:∀b c:Fin 6,dihedCheck0 0 b c=true:=by decide
theorem dihedCheck0_1:∀b c:Fin 6,dihedCheck0 1 b c=true:=by decide
theorem dihedCheck0_2:∀b c:Fin 6,dihedCheck0 2 b c=true:=by decide
theorem dihedCheck0_3:∀b c:Fin 6,dihedCheck0 3 b c=true:=by decide
theorem dihedCheck0_4:∀b c:Fin 6,dihedCheck0 4 b c=true:=by decide
theorem dihedCheck0_5:∀b c:Fin 6,dihedCheck0 5 b c=true:=by decide
theorem dihedCheck0_all (a b c:Fin 6):dihedCheck0 a b c=true:=by
  fin_cases a
  · exact dihedCheck0_0 b c
  · exact dihedCheck0_1 b c
  · exact dihedCheck0_2 b c
  · exact dihedCheck0_3 b c
  · exact dihedCheck0_4 b c
  · exact dihedCheck0_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.dihedCheck0_all
