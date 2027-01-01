import BR09LocalDAGCompactCover5Pack


/- SOURCE R09Pattern5.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern5 (a b c x y z:K) (h1:b≠0) (h2:c≠0) (h4:y≠0) (h7:b+1≠0) (h8:c+1≠0)
    (h:CanonRankNine 1 (b+1) (c+1) 0 y (-c)):False:=by
  apply Case5.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec5,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec5=(![1,(b+1),(c+1),0,y,(-c)]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec5]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern5
