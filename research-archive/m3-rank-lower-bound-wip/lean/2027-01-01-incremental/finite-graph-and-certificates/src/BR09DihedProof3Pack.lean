import BR09PolyCorePack


/- SOURCE R09dihedProof3.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem dihedCheck3_0:∀b c:Fin 6,dihedCheck3 0 b c=true:=by decide
theorem dihedCheck3_1:∀b c:Fin 6,dihedCheck3 1 b c=true:=by decide
theorem dihedCheck3_2:∀b c:Fin 6,dihedCheck3 2 b c=true:=by decide
theorem dihedCheck3_3:∀b c:Fin 6,dihedCheck3 3 b c=true:=by decide
theorem dihedCheck3_4:∀b c:Fin 6,dihedCheck3 4 b c=true:=by decide
theorem dihedCheck3_5:∀b c:Fin 6,dihedCheck3 5 b c=true:=by decide
theorem dihedCheck3_all (a b c:Fin 6):dihedCheck3 a b c=true:=by
  fin_cases a
  · exact dihedCheck3_0 b c
  · exact dihedCheck3_1 b c
  · exact dihedCheck3_2 b c
  · exact dihedCheck3_3 b c
  · exact dihedCheck3_4 b c
  · exact dihedCheck3_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.dihedCheck3_all
