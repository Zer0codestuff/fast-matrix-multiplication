import NativeCodimTwoSeventeen
/-! Literal coefficient span two cap four, using exact floor21 only
to guarantee nonzero factors after deletion. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem literalTwoCapacity_V
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.V L)≤2) :
    L.card≤4 := by
  classical
  by_contra! hbig
  let N:=labelSpan (K:=K) T.V L
  change Module.finrank K N≤2 at hL
  by_cases hn:Module.finrank K N≤1
  · have hh:=literalLineCapacity_V h hI L hn
    omega
  have hn2:Module.finrank K N=2:=by omega
  have hm:=h.isMinimal_of_card_eq21 (by have hh:=h.length_ge_twenty_one; omega)
  let G:=Finset.univ\L
  have hR:(T.onFinset G).RestrictedExact (normalTests N):=by
    apply h.restrict_delete_V
    intro j hj
    have hjL:j∈L:=by simpa [G] using hj
    exact Submodule.subset_span ⟨⟨j,hjL⟩,rfl⟩
  have hcard:Fintype.card (↥G)≤16:=by
    rw [Fintype.card_coe,show G=Finset.univ\L from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),
      Finset.card_univ]
    omega
  have hU:∀ j:↥G,(T.onFinset G).U j≠0:=by
    intro j hzero
    apply hm.no_zero_product j.val
    intro p q q' s s' p'
    change (T.onFinset G).U j p q*T.V j.val q' s*T.W j.val s' p'=0
    rw [hzero]; simp
  exact normal_codim_two16_impossible N hn2 hR hcard hU

theorem literalTwoCapacity_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.W L)≤2) :
    L.card≤4 := literalTwoCapacity_V h.rotate hI L hL

theorem literalTwoCapacity_U
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.U L)≤2) :
    L.card≤4 := literalTwoCapacity_V h.rotate.rotate hI L hL

#print axioms literalTwoCapacity_W
end M3Native
