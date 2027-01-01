import BR09PolyCorePack


/- SOURCE R09dihedProof2.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem dihedCheck2_0:∀b c:Fin 6,dihedCheck2 0 b c=true:=by decide
theorem dihedCheck2_1:∀b c:Fin 6,dihedCheck2 1 b c=true:=by decide
theorem dihedCheck2_2:∀b c:Fin 6,dihedCheck2 2 b c=true:=by decide
theorem dihedCheck2_3:∀b c:Fin 6,dihedCheck2 3 b c=true:=by decide
theorem dihedCheck2_4:∀b c:Fin 6,dihedCheck2 4 b c=true:=by decide
theorem dihedCheck2_5:∀b c:Fin 6,dihedCheck2 5 b c=true:=by decide
theorem dihedCheck2_all (a b c:Fin 6):dihedCheck2 a b c=true:=by
  fin_cases a
  · exact dihedCheck2_0 b c
  · exact dihedCheck2_1 b c
  · exact dihedCheck2_2 b c
  · exact dihedCheck2_3 b c
  · exact dihedCheck2_4 b c
  · exact dihedCheck2_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.dihedCheck2_all
