import NativeHyperplaneNineteen
/-! Remove zero first-factor terms on a restricted tape. This upgrades
the singleton and codimension-two normal contradictions to arbitrary
native residual tapes, independent of global length-21 minimality. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

noncomputable def MatrixTape.nonzeroUIndices
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):Finset I := by
  classical
  exact Finset.univ.filter (fun i=>T.U i≠0)

theorem MatrixTape.RestrictedExact.trimU
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact N):
    (T.onFinset T.nonzeroUIndices).RestrictedExact N := by
  classical
  let G:=T.nonzeroUIndices
  constructor
  · intro A B hB
    change (∑ i:↥G,(T.alpha A i.val*T.beta B i.val) • T.W i.val)=B*A
    rw [← Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.alpha A i*T.beta B i) • T.W i),← h.1 A B hB]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hz:T.U i=0:=by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have ha:T.alpha A i=0:=by
      change tracePairLin A (T.U i)=0
      rw [hz]; exact map_zero _
    simp [ha]
  · intro C B hB
    change (∑ i:↥G,(T.gamma C i.val*T.beta B i.val) • T.U i.val)=C*B
    rw [← Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.gamma C i*T.beta B i) • T.U i),← h.2 C B hB]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hz:T.U i=0:=by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [hz,smul_zero]

theorem trimU_card
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    Fintype.card (↥T.nonzeroUIndices)≤Fintype.card I := by
  classical
  rw [Fintype.card_coe]
  simpa using Finset.card_le_card (Finset.subset_univ T.nonzeroUIndices)

theorem trimU_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    ∀ i:↥T.nonzeroUIndices,(T.onFinset T.nonzeroUIndices).U i≠0 := by
  classical
  intro i
  exact (Finset.mem_filter.mp i.property).2

theorem native_hyperplane19
    [IsAlgClosed K] {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h:T.RestrictedExact (normalTests (K∙N))) :
    19≤Fintype.card I := by
  by_contra! hcard
  exact normal_hyperplane18_impossible N hN h.trimU ((trimU_card T).trans (by omega)) (trimU_nonzero T)

#print axioms native_hyperplane19
end M3Foundation
