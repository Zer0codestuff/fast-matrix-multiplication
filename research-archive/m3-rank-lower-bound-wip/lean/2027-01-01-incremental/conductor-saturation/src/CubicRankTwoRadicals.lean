import CubicThirdRadCodim
import FirstRepConductorRank
import NativeCommonRowLine
/-! A rank-two first conductor leaves precisely one radical direction
in each physical mode when the second native product is nonminimal. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
theorem MatrixTape.BrentExact.rank_two_first_radicals
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (d:T.conductorD eta) (hd:Module.finrank K (h.firstRepLin eta d).range=2):
    let F:=conductorCubicLinear (h.firstRepLin eta d)
    Module.finrank K F.ker=1∧Module.finrank K (cubicThirdRad F)=1:=by
  let C:=h.firstRepLin eta d
  let F:=conductorCubicLinear C
  let X:=F.ker
  let Y:=cubicThirdRad F
  have hF:Module.finrank K F.range=2:=(conductorCubicLinear_rank C).trans hd
  have hX:Module.finrank K X=1:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Fin 3→K) (V₂:=((Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]K))) F
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K F.range+Module.finrank K X=3 at hh
    omega
  have hsym (theta:Fin 3→K) (z:T.secondZ eta):
      h.secondThetaBlock eta theta z∈cubicSymmetrizerSpace F:=
    h.secondThetaBlock_symmetrizer eta theta d.val C (h.gamma_firstRepLin eta d) z
  have hX0:X≠⊥:=by intro he;rw [he,finrank_bot] at hX;omega
  obtain ⟨u,hu,hu0⟩:=(Submodule.ne_bot_iff _).mp hX0
  have hY0:Y≠⊥:=by
    intro he
    obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
    have hz0:z0≠0:=by simpa using hZi 1 0 (Or.inl one_ne_zero)
    apply h.secondRep_nonzero eta h1 hnz u hu0 z0 (fun hz=>hz0 (Subtype.ext hz))
    ext s p
    have hh:h.secondThetaBlock eta (Pi.single p (1:K)) z0 u∈Y:=
      symmetrizer_maps_radicals F _ (hsym _ _) hu
    rw [he,Submodule.mem_bot] at hh
    change (h.secondRep eta u z0).val.mulVec (Pi.single p (1:K))=0 at hh
    rw [Matrix.mulVec_single_one] at hh
    exact congrFun hh s
  have hYtop:Y≠⊤:=by
    intro he
    have hF0:F=0:=by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro s
      have hs:s∈Y:=by rw [he];exact Submodule.mem_top
      change F u v s=0
      exact hs u v
    rw [hF0,LinearMap.range_zero,finrank_bot] at hF
    omega
  have hYmax:=Submodule.finrank_le Y
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hYmax
  have hYle:Module.finrank K Y≤2:=by
    by_contra! hn
    exact hYtop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];omega))
  have hYpos:1≤Module.finrank K Y:=by by_contra hn;exact hY0 (Submodule.finrank_eq_zero.mp (by omega))
  change Module.finrank K X=1∧Module.finrank K Y=1
  refine ⟨hX,?_⟩
  by_contra hn
  have hY2:Module.finrank K Y=2:=by omega
  have hq4:=h.second_colspace_product_bound eta heta ht Y (fun u theta z=>by
    change h.secondThetaBlock eta theta z u∈Y
    have he:=cubic_third_rad_codim_one F (by omega)
      (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];exact congrArg (·+1) hY2)
      _ (hsym theta z)
    exact he ⟨_,rfl⟩)
  omega

#print axioms MatrixTape.BrentExact.rank_two_first_radicals
end M3Foundation
