import GenericEvalCapacityConnector
import RegularLawGauge
/-! Raw maximal evaluation-rank open for fixed subsets. It is
preserved by nonzero term normalization and the regular P/S gauge,
so the large literal-bank common-plane argument can use the same
source sample without requiring rational gauge functions. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def RegularEvalMax (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ J:Finset I,Module.finrank K (evalOn (activeU T J) eta).range≤2→
    ∀ x:Fin 3→K,Module.finrank K (evalOn (activeU T J) x).range≤2

theorem regular_eval_max_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→RegularEvalMax T eta:=
  T.evalPlane_open

theorem evalOn_activeU_range_span
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (x:Fin 3→K):
    (evalOn (activeU T J) x).range=Submodule.span K (Set.range fun i:J=>(T.U i.val).mulVec x):=by
  change ((rightApply x).comp (activeU T J).subtype).range=_
  rw [LinearMap.range_comp,Submodule.range_subtype,activeU,Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem evalOn_activeU_rescale_rank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (s:I→K) (hs:∀ i,s i≠0)
    (J:Finset I) (x:Fin 3→K):
    Module.finrank K (evalOn (activeU (T.rescaleU s) J) x).range=
      Module.finrank K (evalOn (activeU T J) x).range:=by
  rw [evalOn_activeU_range_span,evalOn_activeU_range_span]
  have he:Submodule.span K (Set.range fun i:J=>((T.rescaleU s).U i.val).mulVec x)=
      Submodule.span K (Set.range fun i:J=>(T.U i.val).mulVec x):=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ((s i.val)⁻¹•T.U i.val).mulVec x∈_
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hh:((s i.val)⁻¹•T.U i.val).mulVec x∈Submodule.span K (Set.range fun j:J=>((T.rescaleU s).U j.val).mulVec x):=
        Submodule.subset_span ⟨i,rfl⟩
      rw [Matrix.smul_mulVec] at hh
      have he:=(Submodule.span K (Set.range fun j:J=>((T.rescaleU s).U j.val).mulVec x)).smul_mem (s i.val) hh
      rwa [smul_smul,mul_inv_cancel₀ (hs i.val),one_smul] at he
  rw [he]

theorem RegularEvalMax.rescaleU
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    (h:RegularEvalMax T eta) (s:I→K) (hs:∀ i,s i≠0):RegularEvalMax (T.rescaleU s) eta:=by
  intro J hJ x
  rw [evalOn_activeU_rescale_rank T s hs J eta] at hJ
  rw [evalOn_activeU_rescale_rank T s hs]
  exact h J hJ x

theorem evalOn_activeU_gauge_rank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hLi:Li*L=1)
    (J:Finset I) (x:Fin 3→K):
    Module.finrank K (evalOn (activeU (T.gaugePS L Li R Ri) J) x).range=
      Module.finrank K (evalOn (activeU T J) x).range:=by
  rw [evalOn_activeU_range_span,evalOn_activeU_range_span]
  have he:Submodule.span K (Set.range fun i:J=>((T.gaugePS L Li R Ri).U i.val).mulVec x)=
      (Submodule.span K (Set.range fun i:J=>(T.U i.val).mulVec x)).map L.mulVecLin:=by
    simp only [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨_,⟨i,rfl⟩,?_⟩
      change L.mulVec ((T.U i.val).mulVec x)=(L*T.U i.val).mulVec x
      exact Matrix.mulVec_mulVec _ _ _
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(Matrix.mulVec_mulVec _ _ _).symm⟩
  rw [he]
  have hi:Function.Injective L.mulVecLin:=by
    intro x y he
    have hh:=congrArg Li.mulVec he
    change Li.mulVec (L.mulVec x)=Li.mulVec (L.mulVec y) at hh
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

theorem RegularEvalMax.gaugePS
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}
    (h:RegularEvalMax T eta) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hLi:Li*L=1):
    RegularEvalMax (T.gaugePS L Li R Ri) eta:=by
  intro J hJ x
  rw [evalOn_activeU_gauge_rank T L Li R Ri hLi J eta] at hJ
  rw [evalOn_activeU_gauge_rank T L Li R Ri hLi]
  exact h J hJ x

#print axioms regular_eval_max_open
#print axioms evalOn_activeU_range_span
#print axioms RegularEvalMax.rescaleU
#print axioms RegularEvalMax.gaugePS
end M3Atoms
