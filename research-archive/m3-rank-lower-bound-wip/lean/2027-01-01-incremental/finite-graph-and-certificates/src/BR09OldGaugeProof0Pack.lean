import BR09OldGaugeDataPack


/- SOURCE R09oldGaugeProof0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem oldGaugeCheck0_0:∀b c:Fin 6,oldGaugeCheck0 0 b c=true:=by decide
theorem oldGaugeCheck0_1:∀b c:Fin 6,oldGaugeCheck0 1 b c=true:=by decide
theorem oldGaugeCheck0_2:∀b c:Fin 6,oldGaugeCheck0 2 b c=true:=by decide
theorem oldGaugeCheck0_3:∀b c:Fin 6,oldGaugeCheck0 3 b c=true:=by decide
theorem oldGaugeCheck0_4:∀b c:Fin 6,oldGaugeCheck0 4 b c=true:=by decide
theorem oldGaugeCheck0_5:∀b c:Fin 6,oldGaugeCheck0 5 b c=true:=by decide
theorem oldGaugeCheck0_all (a b c:Fin 6):oldGaugeCheck0 a b c=true:=by
  fin_cases a
  · exact oldGaugeCheck0_0 b c
  · exact oldGaugeCheck0_1 b c
  · exact oldGaugeCheck0_2 b c
  · exact oldGaugeCheck0_3 b c
  · exact oldGaugeCheck0_4 b c
  · exact oldGaugeCheck0_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.oldGaugeCheck0_all
