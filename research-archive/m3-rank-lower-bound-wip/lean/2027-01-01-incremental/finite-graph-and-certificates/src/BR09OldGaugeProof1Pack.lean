import BR09OldGaugeDataPack


/- SOURCE R09oldGaugeProof1.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem oldGaugeCheck1_0:∀b c:Fin 6,oldGaugeCheck1 0 b c=true:=by decide
theorem oldGaugeCheck1_1:∀b c:Fin 6,oldGaugeCheck1 1 b c=true:=by decide
theorem oldGaugeCheck1_2:∀b c:Fin 6,oldGaugeCheck1 2 b c=true:=by decide
theorem oldGaugeCheck1_3:∀b c:Fin 6,oldGaugeCheck1 3 b c=true:=by decide
theorem oldGaugeCheck1_4:∀b c:Fin 6,oldGaugeCheck1 4 b c=true:=by decide
theorem oldGaugeCheck1_5:∀b c:Fin 6,oldGaugeCheck1 5 b c=true:=by decide
theorem oldGaugeCheck1_all (a b c:Fin 6):oldGaugeCheck1 a b c=true:=by
  fin_cases a
  · exact oldGaugeCheck1_0 b c
  · exact oldGaugeCheck1_1 b c
  · exact oldGaugeCheck1_2 b c
  · exact oldGaugeCheck1_3 b c
  · exact oldGaugeCheck1_4 b c
  · exact oldGaugeCheck1_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.oldGaugeCheck1_all
