import BR09PolyCorePack


/- SOURCE R09dihedProof4.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem dihedCheck4_0:∀b c:Fin 6,dihedCheck4 0 b c=true:=by decide
theorem dihedCheck4_1:∀b c:Fin 6,dihedCheck4 1 b c=true:=by decide
theorem dihedCheck4_2:∀b c:Fin 6,dihedCheck4 2 b c=true:=by decide
theorem dihedCheck4_3:∀b c:Fin 6,dihedCheck4 3 b c=true:=by decide
theorem dihedCheck4_4:∀b c:Fin 6,dihedCheck4 4 b c=true:=by decide
theorem dihedCheck4_5:∀b c:Fin 6,dihedCheck4 5 b c=true:=by decide
theorem dihedCheck4_all (a b c:Fin 6):dihedCheck4 a b c=true:=by
  fin_cases a
  · exact dihedCheck4_0 b c
  · exact dihedCheck4_1 b c
  · exact dihedCheck4_2 b c
  · exact dihedCheck4_3 b c
  · exact dihedCheck4_4 b c
  · exact dihedCheck4_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.dihedCheck4_all
