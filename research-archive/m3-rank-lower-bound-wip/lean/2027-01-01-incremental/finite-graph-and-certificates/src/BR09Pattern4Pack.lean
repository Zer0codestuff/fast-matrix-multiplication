import BR09LocalDAGFastCover4Pack


/- SOURCE R09Pattern4.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern4 (a b c x y z:K) (h1:b≠0) (h2:c≠0) (h4:y≠0) (h7:b+1≠0) (h8:c+1≠0)
    (h:CanonRankNine 1 (b+1) (c+1) (-b) y 0):False:=by
  apply Case4.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec4,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec4=(![1,(b+1),(c+1),(-b),y,0]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec4]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern4
