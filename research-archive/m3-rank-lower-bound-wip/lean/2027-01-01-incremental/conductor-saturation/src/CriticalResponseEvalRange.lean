import CriticalNativeWindows
import ThreeDimPairRankOne
/-! If the critical native response aggregate is a plane, every
nonzero conductor direction evaluates onto that plane. Therefore its
two-row annihilator modulo the common physical normal has no rank-one
vector; the elementary eigenvector lemma forces a one-dimensional
quotient. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Fintype I]
  [AddCommGroup Z] [Module K Z]

def fixedResponseEval (z:Z) : (Z→ₗ[K](Fin 3→K))→ₗ[K](Fin 3→K) where
  toFun r:=r z
  map_add' r s:=rfl
  map_smul' c r:=rfl

theorem MatrixTape.BrentExact.second_eval_range_ge_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z:T.secondZ eta) (hz:z≠0) :
    2≤Module.finrank K ((h.secondResponseSpace eta).map (fixedResponseEval z)) := by
  obtain ⟨theta0,theta1,hTheta⟩:=exists_basisTriple_extending (K:=K) (V:=Fin 3→K) (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) eta heta
  let R:=(h.secondResponseSpace eta).map (fixedResponseEval z)
  let f: (Fin 3→K)→ₗ[K]((Fin 3→K)×(Fin 3→K)) :=
    (h.secondThetaBlock eta theta0 z).prod (h.secondThetaBlock eta theta1 z)
  have hi:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    by_contra h0
    have hz0:z.val≠0:=fun he=>hz (Subtype.ext he)
    apply h.secondRep_nonzero eta h1 hnz u h0 z hz0
    apply pairEval_eq_zero_of_basis eta theta0 theta1 hTheta _ (h.secondRep_zero eta u z)
    exact hu
  have hle:f.range≤R.prod R:=by
    rintro w ⟨u,rfl⟩
    exact ⟨⟨h.secondResponse eta u theta0,Submodule.subset_span ⟨(u,theta0),rfl⟩,rfl⟩,
      ⟨h.secondResponse eta u theta1,Submodule.subset_span ⟨(u,theta1),rfl⟩,rfl⟩⟩
  have hd:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at hd
  change 2≤Module.finrank K R
  omega

theorem laneAnnihilator_plane_line (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2):
    ∃ c:Fin 3→K,c≠0∧K∙c=laneAnnihilator H:=by
  let C:=laneAnnihilator H
  have hd:=laneAnnihilator_finrank H
  rw [hH,Fintype.card_fin] at hd
  change Module.finrank K C+2=3 at hd
  have hC:Module.finrank K C=1:=by omega
  have hC0:C≠⊥:=by intro he;rw [he,finrank_bot] at hC;omega
  obtain ⟨c,hc,hc0⟩:=(Submodule.ne_bot_iff _).mp hC0
  exact ⟨c,hc0,Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hc) (by rw [hC,finrank_span_singleton hc0])⟩

#print axioms MatrixTape.BrentExact.second_eval_range_ge_two
#print axioms laneAnnihilator_plane_line
end M3Foundation
