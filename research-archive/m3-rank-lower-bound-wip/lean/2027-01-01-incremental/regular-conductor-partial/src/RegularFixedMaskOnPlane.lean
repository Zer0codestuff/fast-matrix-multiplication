import RegularI4Q5Projection
/-! A four-label literal omitted plane with a common nonzero
mask vanishing on its generic evaluations is the literal mask plane.
No moving-axis assumption is hidden in the fixed-law connector. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixedMask_literal_on_plane
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k:Fin 3→K) (hk:k≠0)
    (O:Finset I) (hO:4≤O.card) (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∈O,T.U i∈columnBank H) (hmask:∀ i∈O,T.maskLin eta k i=0)
    (hne:∀ i,(T.U i).mulVec eta≠0) (hcap:EvalPointCapacity T eta):∀ i∈O,Matrix.vecMul k (T.U i)=0:=by
  classical
  let E:=H⊓(dotLin k).ker
  have hEval(i:I)(hi:i∈O):(T.U i).mulVec eta∈E:=by
    apply Submodule.mem_inf.mpr
    refine ⟨?_,?_⟩
    · have he:(T.U i).mulVec eta=∑ q,eta q•(fun p=>T.U i p q):=by funext p;simp [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
      rw [he]
      exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hbank i hi j))
    · change dotProduct k ((T.U i).mulVec eta)=0
      rw [←T.maskLin_dot]
      exact hmask i hi
  have hE:2≤Module.finrank K E:=by
    by_contra! hsmall
    obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<O.card)
    let x:=(T.U i).mulVec eta
    have hx:x≠0:=hne i
    have he:K∙x=E:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hEval i hi)) (by rw [finrank_span_singleton hx];omega)
    have hh:=hcap x hx O (fun j hj=>he.symm ▸ hEval j hj)
    omega
  have hEq:E=H:=Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  intro i hi
  funext j
  change dotProduct k (fun p=>T.U i p j)=0
  have hh:(fun p=>T.U i p j)∈E:=hEq.symm ▸ hbank i hi j
  exact (Submodule.mem_inf.mp hh).2

#print axioms fixedMask_literal_on_plane
end M3Atoms
