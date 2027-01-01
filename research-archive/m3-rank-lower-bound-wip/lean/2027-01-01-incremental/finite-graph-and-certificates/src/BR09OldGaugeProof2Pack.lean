import BR09OldGaugeDataPack


/- SOURCE R09oldGaugeProof2.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem oldGaugeCheck2_0:∀b c:Fin 6,oldGaugeCheck2 0 b c=true:=by decide
theorem oldGaugeCheck2_1:∀b c:Fin 6,oldGaugeCheck2 1 b c=true:=by decide
theorem oldGaugeCheck2_2:∀b c:Fin 6,oldGaugeCheck2 2 b c=true:=by decide
theorem oldGaugeCheck2_3:∀b c:Fin 6,oldGaugeCheck2 3 b c=true:=by decide
theorem oldGaugeCheck2_4:∀b c:Fin 6,oldGaugeCheck2 4 b c=true:=by decide
theorem oldGaugeCheck2_5:∀b c:Fin 6,oldGaugeCheck2 5 b c=true:=by decide
theorem oldGaugeCheck2_all (a b c:Fin 6):oldGaugeCheck2 a b c=true:=by
  fin_cases a
  · exact oldGaugeCheck2_0 b c
  · exact oldGaugeCheck2_1 b c
  · exact oldGaugeCheck2_2 b c
  · exact oldGaugeCheck2_3 b c
  · exact oldGaugeCheck2_4 b c
  · exact oldGaugeCheck2_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.oldGaugeCheck2_all
