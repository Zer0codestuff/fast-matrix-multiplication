import BR09LocalDAGCompactCover26Pack


/- SOURCE R09Pattern26.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern26 (a b c x y z:K) (h3:x≠0) (h5:z≠0)
    (h:CanonRankNine 1 1 1 x 0 z):False:=by
  apply Case26.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec26,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec26=(![1,1,1,x,0,z]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec26]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern26
