import BR09OldGaugeDataPack


/- SOURCE R09oldGaugeProof3.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem oldGaugeCheck3_0:∀b c:Fin 6,oldGaugeCheck3 0 b c=true:=by decide
theorem oldGaugeCheck3_1:∀b c:Fin 6,oldGaugeCheck3 1 b c=true:=by decide
theorem oldGaugeCheck3_2:∀b c:Fin 6,oldGaugeCheck3 2 b c=true:=by decide
theorem oldGaugeCheck3_3:∀b c:Fin 6,oldGaugeCheck3 3 b c=true:=by decide
theorem oldGaugeCheck3_4:∀b c:Fin 6,oldGaugeCheck3 4 b c=true:=by decide
theorem oldGaugeCheck3_5:∀b c:Fin 6,oldGaugeCheck3 5 b c=true:=by decide
theorem oldGaugeCheck3_all (a b c:Fin 6):oldGaugeCheck3 a b c=true:=by
  fin_cases a
  · exact oldGaugeCheck3_0 b c
  · exact oldGaugeCheck3_1 b c
  · exact oldGaugeCheck3_2 b c
  · exact oldGaugeCheck3_3 b c
  · exact oldGaugeCheck3_4 b c
  · exact oldGaugeCheck3_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.oldGaugeCheck3_all
