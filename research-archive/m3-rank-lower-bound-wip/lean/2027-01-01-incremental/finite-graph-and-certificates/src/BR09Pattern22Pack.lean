import BR09LocalDAGCompactCover22Pack


/- SOURCE R09Pattern22.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern22 (a b c x y z:K) (h5:z≠0)
    (h:CanonRankNine 1 1 1 0 0 z):False:=by
  apply Case22.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec22,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec22=(![1,1,1,0,0,z]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec22]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern22
