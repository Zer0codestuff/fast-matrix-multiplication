import BR09ResidualAffineCorePack


/- SOURCE R09LiteralResidual.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
theorem literal_residual_from_native (x:Fin 3→K) (hx:∀i,x i≠0) (D:M3R09Linear.LiteralChart x):
    let y:Fin 3→K:=![M3R09Linear.actualZ D 47,M3R09Linear.actualZ D 192,M3R09Linear.actualZ D 202]
    M3R09Linear.residualValue D=evalTensor (canonParameterVector x y) canonicalBase:=by
  dsimp only
  funext a b c
  rw [←M3R09Linear.residualValue_eq_actualZ x D a b c]
  have hj:M3R09Linear.residualIndex a b c<234:=by unfold M3R09Linear.residualIndex;omega
  have ha:=M3R09Linear.actual_affine x hx D hj
  rw [ha]
  let y:Fin 3→K:=![M3R09Linear.actualZ D 47,M3R09Linear.actualZ D 192,M3R09Linear.actualZ D 202]
  have he:=eqCheck_correct x y (residualAffine_all a b c)
  rw [affineMixed_eval x y hx,mixedSubstitute_eval x y hx,idMixed_eval] at he
  simpa [y,evalTensor] using he

theorem literal_rankNine (x:Fin 3→K) (D:M3R09Linear.LiteralChart x):
    RankNine (M3R09Linear.residualValue D):=
  ⟨fun i a=>D.bank 0 (M3R09Linear.unknownLabel i) (3+a.val),
    fun i a=>D.bank 1 (M3R09Linear.unknownLabel i) (3+a.val),
    fun i a=>D.bank 2 (M3R09Linear.unknownLabel i) (3+a.val),
    fun _ _ _=>rfl⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literal_residual_from_native
#print axioms M3Graph.R09Loc.literal_rankNine
