import BR09LiteralResidualPack


/- SOURCE R09LiteralHoldCore.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
/-- This is the actual witness family used by the shear reduction. Its
terminal preserves the full 21-label chart and thin-plane capacity. -/
def LiteralHold (p q r u v w:K):Prop:=
  p≠0∧q≠0∧r≠0∧∃ D:LiteralChart (![p,q,r]:Fin 3→K),
    actualZ D 47=u∧actualZ D 192=v∧actualZ D 202=w

theorem literalHold_residual (p q r u v w:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (D:LiteralChart (![p,q,r]:Fin 3→K))
    (hu:actualZ D 47=u) (hv:actualZ D 192=v) (hw:actualZ D 202=w):
    residualValue D=evalTensor ![p,q,r,u,v,w] canonicalBase:=by
  have hx:∀i:Fin 3,(![p,q,r]:Fin 3→K) i≠0:=by intro i;fin_cases i <;>simp [hp,hq,hr]
  simpa [canonParameterVector,hu,hv,hw] using literal_residual_from_native _ hx D

theorem literalHold_rankNine (p q r u v w:K) (h:LiteralHold p q r u v w):CanonRankNine p q r u v w:=by
  obtain ⟨hp,hq,hr,D,hu,hv,hw⟩:=h
  unfold CanonRankNine
  rw [←literalHold_residual p q r u v w hp hq hr D hu hv hw]
  exact literal_rankNine _ D

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literalHold_residual
#print axioms M3Graph.R09Loc.literalHold_rankNine
