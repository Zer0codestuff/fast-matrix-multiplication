import BR09LocalDAGCompactCover10Pack


/- SOURCE R09Pattern10.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern10 (a b c x y z:K) (h1:b≠0) (h2:c≠0) (h7:b+1≠0) (h8:c+1≠0) (h3:x≠0) (h9:x-1≠0)
    (h:CanonRankNine 1 (b+1) (c+1) (-(b*x)) 0 (-0)):False:=by
  apply Case10.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec10,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec10=(![1,(b+1),(c+1),(-(b*x)),0,(-0)]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec10]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern10
