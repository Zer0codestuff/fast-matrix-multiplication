import BR09LocalDAGCompactCover28Pack


/- SOURCE R09Pattern28.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern28 (a b c x y z:K) (h3:x≠0) (h4:y≠0) (h5:z≠0)
    (h:CanonRankNine 1 1 1 x y z):False:=by
  apply Case28.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec28,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec28=(![1,1,1,x,y,z]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec28]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern28
