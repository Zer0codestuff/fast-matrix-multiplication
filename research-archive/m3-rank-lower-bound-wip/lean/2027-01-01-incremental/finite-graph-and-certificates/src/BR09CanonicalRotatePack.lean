import BR09PolyCorePack


/- SOURCE R09cyclicProof0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cyclicCheck_0:∀b c:Fin 6,cyclicCheck 0 b c=true:=by decide
theorem cyclicCheck_1:∀b c:Fin 6,cyclicCheck 1 b c=true:=by decide
theorem cyclicCheck_2:∀b c:Fin 6,cyclicCheck 2 b c=true:=by decide
theorem cyclicCheck_3:∀b c:Fin 6,cyclicCheck 3 b c=true:=by decide
theorem cyclicCheck_4:∀b c:Fin 6,cyclicCheck 4 b c=true:=by decide
theorem cyclicCheck_5:∀b c:Fin 6,cyclicCheck 5 b c=true:=by decide
theorem cyclicCheck_all (a b c:Fin 6):cyclicCheck a b c=true:=by
  fin_cases a
  · exact cyclicCheck_0 b c
  · exact cyclicCheck_1 b c
  · exact cyclicCheck_2 b c
  · exact cyclicCheck_3 b c
  · exact cyclicCheck_4 b c
  · exact cyclicCheck_5 b c
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.cyclicCheck_all

/- SOURCE R09CanonicalRotate.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem canonical_rotate_eval (x:Fin 6→K):
    (fun a b c=>evalTensor x canonicalBase c a b)=
      evalTensor (fun i=>evalP x (cycleVars i)) canonicalBase:=by
  funext a b c
  have he:=eqCheck_correct (nilBase (K:=K)) x (cyclicCheck_all a b c)
  change evalP x (canonicalBase c a b)=evalP x (substitute cycleVars (canonicalBase a b c)) at he
  rw [substitute_eval] at he
  exact he

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.canonical_rotate_eval
