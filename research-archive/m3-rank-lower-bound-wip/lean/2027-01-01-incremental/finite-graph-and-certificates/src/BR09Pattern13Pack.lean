import BR09LocalDAGCompactCover13Pack


/- SOURCE R09Pattern13.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern13 (a b c x y z:K) (h2:c≠0) (h8:c+1≠0) (h4:y≠0)
    (h:CanonRankNine 1 1 (c+1) 0 y (-0)):False:=by
  apply Case13.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec13,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec13=(![1,1,(c+1),0,y,(-0)]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec13]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern13
