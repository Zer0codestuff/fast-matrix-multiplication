import NativeHyperplaneNineteen
import Floor21Bridge
/-! The exact singleton-normal bound implies sharp literal line
capacity two in any hypothetical length-21 exact tape. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem literalLineCapacity_V
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.V L)≤1) :
    L.card≤2 := by
  classical
  by_contra! hbig
  have hm:=h.isMinimal_of_card_eq21 (by have hh:=h.length_ge_twenty_one; omega)
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<L.card)
  let N:=T.V i
  have hN:N≠0:=by
    intro he
    apply hm.no_zero_product i
    intro p q q' s s' p'
    change T.U i p q*N q' s*T.W i s' p'=0
    rw [he]; simp
  have hNspan:N∈labelSpan (K:=K) T.V L:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have he:labelSpan (K:=K) T.V L=K∙N:=by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hNspan)
    rw [finrank_span_singleton hN]
    exact hL
  let G:=Finset.univ\L
  have hR:(T.onFinset G).RestrictedExact (normalTests (K∙N)):=by
    apply h.restrict_delete_V
    intro j hj
    have hjL:j∈L:=by simpa [G] using hj
    rw [← he]
    exact Submodule.subset_span ⟨⟨j,hjL⟩,rfl⟩
  have hcard:Fintype.card (↥G)≤18:=by
    rw [Fintype.card_coe,show G=Finset.univ\L from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),
      Finset.card_univ]
    omega
  have hU:∀ j:↥G,(T.onFinset G).U j≠0:=by
    intro j hzero
    apply hm.no_zero_product j.val
    intro p q q' s s' p'
    change (T.onFinset G).U j p q*T.V j.val q' s*T.W j.val s' p'=0
    rw [hzero]; simp
  exact normal_hyperplane18_impossible N hN hR hcard hU

theorem literalLineCapacity_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.W L)≤1) :
    L.card≤2 := literalLineCapacity_V h.rotate hI L hL

theorem literalLineCapacity_U
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.U L)≤1) :
    L.card≤2 := literalLineCapacity_V h.rotate.rotate hI L hL

#print axioms literalLineCapacity_W
end M3Native
