import BR09LocalDAGCompactCover21Pack


/- SOURCE R09Pattern21.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern21 (a b c x y z:K) (h2:c≠0) (h8:c+1≠0) (h3:x≠0) (h4:y≠0) (h5:z≠0) (h11:z-1≠0)
    (h:CanonRankNine 1 1 (c+1) x y (-(c*z))):False:=by
  apply Case21.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec21,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec21=(![1,1,(c+1),x,y,(-(c*z))]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec21]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern21
