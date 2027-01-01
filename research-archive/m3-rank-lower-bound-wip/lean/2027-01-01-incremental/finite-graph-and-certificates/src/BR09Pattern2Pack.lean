import BR09LocalDAGFastCover2Pack


/- SOURCE R09Pattern2.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
variable {K:Type*} [Field K]
theorem excludePattern2 (a b c x y z:K) (h0:a≠0) (h1:b≠0) (h2:c≠0) (h6:a+1≠0) (h7:b+1≠0) (h8:c+1≠0) (h5:z≠0) (h11:z-1≠0)
    (h:CanonRankNine (a+1) (b+1) (c+1) (-b) (-0) (-(c*z))):False:=by
  apply Case2.exclusion (![a,b,c,x,y,z]:Fin 6→K)
  · intro j hj
    fin_cases j <;> simp_all [spec2,factorPoly]
  · have he:caseSubstitution (![a,b,c,x,y,z]:Fin 6→K) spec2=(![(a+1),(b+1),(c+1),(-b),(-0),(-(c*z))]:Fin 6→K):=by
      funext j
      fin_cases j <;> simp [caseSubstitution,caseVar,spec2]
    rw [he]
    exact h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.excludePattern2
