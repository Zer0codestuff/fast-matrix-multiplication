import BR09PolyCorePack


/- SOURCE R09dihedProof1.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem dihedCheck1_0:∀b c:Fin 6,dihedCheck1 0 b c=true:=by decide
theorem dihedCheck1_1:∀b c:Fin 6,dihedCheck1 1 b c=true:=by decide
theorem dihedCheck1_2:∀b c:Fin 6,dihedCheck1 2 b c=true:=by decide
theorem dihedCheck1_3:∀b c:Fin 6,dihedCheck1 3 b c=true:=by decide
theorem dihedCheck1_4:∀b c:Fin 6,dihedCheck1 4 b c=true:=by decide
theorem dihedCheck1_5:∀b c:Fin 6,dihedCheck1 5 b c=true:=by decide
theorem dihedCheck1_all (a b c:Fin 6):dihedCheck1 a b c=true:=by
  fin_cases a
  · exact dihedCheck1_0 b c
  · exact dihedCheck1_1 b c
  · exact dihedCheck1_2 b c
  · exact dihedCheck1_3 b c
  · exact dihedCheck1_4 b c
  · exact dihedCheck1_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.dihedCheck1_all
