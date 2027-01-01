import BR09LocalDAGCompactCover9Pack


/- SOURCE R09Pattern9.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern9 (a b c x y z:K) (h1:b≠0) (h2:c≠0) (h7:b+1≠0) (h8:c+1≠0) (h3:x≠0) (h9:x-1≠0) (h5:z≠0) (h11:z-1≠0)
    (h:CanonRankNine 1 (b+1) (c+1) (-(b*x)) 0 (-(c*z))):False:=by
  apply Case9.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec9,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec9=(![1,(b+1),(c+1),(-(b*x)),0,(-(c*z))]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec9]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern9
