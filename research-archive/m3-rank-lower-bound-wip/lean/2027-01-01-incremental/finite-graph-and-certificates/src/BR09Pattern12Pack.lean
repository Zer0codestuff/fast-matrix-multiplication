import BR09LocalDAGCompactCover12Pack


/- SOURCE R09Pattern12.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern12 (a b c x y z:K) (h2:c≠0) (h8:c+1≠0) (h5:z≠0) (h11:z-1≠0)
    (h:CanonRankNine 1 1 (c+1) 0 0 (-(c*z))):False:=by
  apply Case12.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec12,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec12=(![1,1,(c+1),0,0,(-(c*z))]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec12]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern12
