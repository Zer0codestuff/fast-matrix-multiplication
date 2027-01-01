import RegularLargeEvalPlane
import GenericEvalCapacityConnector
import LiteralWeakFourExact
/-! Transport the elementary large-bank eval-plane rigidity to an
actual finite subset of Brent labels. At a maximal-rank sample its
normal annihilates the entire literal bank, not just the evaluations. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem matrix_bank_eval_range
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (x:Fin 3→K):
    (bankEval (E.map (Matrix.toLin' (R:=K)).toLinearMap) x).range=(evalOn E x).range:=by
  apply le_antisymm
  · rintro _ ⟨⟨_,⟨M,hM,rfl⟩⟩,rfl⟩
    exact ⟨⟨M,hM⟩,rfl⟩
  · rintro _ ⟨M,rfl⟩
    exact ⟨⟨Matrix.toLin' M.val,⟨M.val,M.property,rfl⟩⟩,rfl⟩

theorem literal_eight_eval_plane_rigid
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (J:Finset I) (hJ:J.card=8) (eta u:Fin 3→K) (hu:u≠0)
    (hgen:∀ x,Module.finrank K (evalOn (activeU T J) x).range≤2)
    (hCap:EvalPointCapacity T eta) (hNZ:∀ i,(T.U i).mulVec eta≠0)
    (hEval:∀ i∈J,dotProduct u ((T.U i).mulVec eta)=0):
    ∀ i∈J,Matrix.vecMul u (T.U i)=0:=by
  classical
  let E:=activeU T J
  let L:=E.map (Matrix.toLin' (R:=K)).toLinearMap
  have hE:5≤Module.finrank K E:=by
    by_contra! hBad
    have hh:=literalWeakFourCapacity_W h.rotate hi J (by change Module.finrank K E≤4; omega)
    omega
  have hL:5≤Module.finrank K L:=by
    change 5≤Module.finrank K (E.map (Matrix.toLin' (R:=K)).toLinearMap)
    rw [←(Submodule.equivMapOfInjective _ (Matrix.toLin' (R:=K)).injective _).finrank_eq]
    exact hE
  have hAll(x:Fin 3→K):Module.finrank K (bankEval L x).range≤2:=by
    rw [matrix_bank_eval_range E x];exact hgen x
  let H:=(evalOn E eta).range
  have hH:Module.finrank K H=2:=by
    by_contra hn
    have h1:Module.finrank K H≤1:=by have hh:=hgen eta;change Module.finrank K H≤2 at hh;omega
    obtain ⟨i0,hi0⟩:=Finset.card_pos.mp (show 0<J.card by rw [hJ];decide)
    let a:=(T.U i0).mulVec eta
    have ha:a≠0:=hNZ i0
    have hm:a∈H:=⟨⟨T.U i0,Submodule.subset_span ⟨⟨i0,hi0⟩,rfl⟩⟩,rfl⟩
    have hEq:K∙a=H:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (by rw [finrank_span_singleton ha];exact h1)
    have hc:=hCap a ha J (fun i hi=>hEq.symm ▸ (show (T.U i).mulVec eta∈H from ⟨⟨T.U i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩,rfl⟩))
    omega
  have hEta:Module.finrank K (bankEval L eta).range=2:=by rw [matrix_bank_eval_range];exact hH
  have hPlane:H≤(dotLin u).ker:=by
    rintro _ ⟨A,rfl⟩
    have he:E≤((dotLin u).comp (rightApply eta)).ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hEval i.val i.property)
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (he A.property))
  have hRigid:=large_bank_fixed_eval_plane L
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) hL hAll eta hEta
  intro i hi'
  have hM:Matrix.toLin' (T.U i)∈L:=⟨T.U i,Submodule.subset_span ⟨⟨i,hi'⟩,rfl⟩,rfl⟩
  funext j
  have hh:=hRigid (Matrix.toLin' (T.U i)) hM (unitVec j)
  rw [matrix_bank_eval_range] at hh
  have hz:=LinearMap.mem_ker.mp (hPlane hh)
  change dotProduct u ((T.U i).mulVec (unitVec j))=0 at hz
  change dotProduct u ((T.U i).col j)=0
  simpa [unitVec,Matrix.mulVec_single_one] using hz

#print axioms matrix_bank_eval_range
#print axioms literal_eight_eval_plane_rigid
end M3Atoms
