import BR09LocalDAGCover1Pack


/- SOURCE R09Pattern1.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern1 (a b c x y z:K) (h0:a≠0) (h1:b≠0) (h2:c≠0) (h6:a+1≠0) (h7:b+1≠0) (h8:c+1≠0)
    (h:CanonRankNine (a+1) (b+1) (c+1) (-b) (-a) (-0)):False:=by
  apply Case1.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec1,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec1=(![(a+1),(b+1),(c+1),(-b),(-a),(-0)]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec1]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern1
