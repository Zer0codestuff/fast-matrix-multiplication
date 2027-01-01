import BR09ResidualDataPack


/- SOURCE R09ResidualAffineSyntax.lean -/

namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]

def liftLaurent (p:M3Laurent.Poly 3):MP:=
  p.map fun t=>((t.1,fun _=>0),t.2)
theorem liftLaurent_eval (x y:Fin 3→K) (p:M3Laurent.Poly 3):
    eval x y (liftLaurent p)=M3Laurent.eval x p:=by
  induction p with
  | nil=>rfl
  | cons t ts ih=>
    change evalTerm x y ((t.1,fun _=>0),t.2)+eval x y (liftLaurent ts)=
      M3Laurent.evalTerm x t+M3Laurent.eval x ts
    rw [ih]
    simp [evalTerm,evalMon,M3Laurent.evalTerm,M3Laurent.evalMon]

def affineMixed (a:M3R09Linear.AffineCoeff):MP:=
  plus (plus (plus (liftLaurent a.c) (times (liftLaurent a.u) (mixedShearVar 0)))
    (times (liftLaurent a.v) (mixedShearVar 1))) (times (liftLaurent a.w) (mixedShearVar 2))

theorem affineMixed_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (a:M3R09Linear.AffineCoeff):
    eval x y (affineMixed a)=M3Laurent.eval x a.c + M3Laurent.eval x a.u*y 0+
      M3Laurent.eval x a.v*y 1+M3Laurent.eval x a.w*y 2:=by
  simp [affineMixed,eval_times x y hx,liftLaurent_eval,eval_mixedShearVar]

-- The canonical polynomial tensor (independently encoded) is exactly the
-- residual 216 coordinates of the affine row certificate.
def residualAffineCheck (a b c:Fin 6):Bool:=
  eqCheck (affineMixed (M3R09Linear.affineAt (M3R09Linear.residualIndex a b c)))
    (mixedSubstitute idMixedVars (canonicalBase a b c))
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.affineMixed_eval
