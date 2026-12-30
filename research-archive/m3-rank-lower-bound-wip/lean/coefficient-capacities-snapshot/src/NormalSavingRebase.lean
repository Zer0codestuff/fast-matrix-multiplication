import NormalStationarySaving
import CapacityIntegration
/-! One genuine held-pair exchange adds a literal to a saturated
normal-containing full rowpoint bank, contradicting the original
hypothetical length-21 capacity. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_fullrow_add_rebase
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21)
    (r:Fin 3→K) (hr:r≠0)
    (M:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hRow:stationaryRowBank r≤M) (h4:Module.finrank K M≤4)
    (L:Finset I) (hL:6≤L.card) (hbank:∀ i∈L,T.V i∈M)
    (j:I) (hj:j∉L) (c:I→K) (hc:c j≠0)
    (X Y:Matrix (Fin 3) (Fin 3) K) (hY:Y∈M)
    (hpair:∀ p q q' s,∑ i,c i*(T.U i p q*T.V i q' s)=X p q*Y q' s) : False := by
  classical
  let R:=T.exchange j c X Y
  have hR:=h.exchange j c X Y hc hpair
  have hnew:∀ i∈insert j L,R.V i∈M:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa [R,MatrixTape.exchange] using hY
    · have hne:i≠j:=fun he=>hj (he ▸ hi)
      simpa [R,MatrixTape.exchange,hne] using hbank i hi
  have hh:=exact_weak_fullrow_four hR hI r hr M hRow h4 (insert j L) hnew
  rw [Finset.card_insert_of_notMem hj] at hh
  omega

#print axioms normal_fullrow_add_rebase
end M3Foundation
