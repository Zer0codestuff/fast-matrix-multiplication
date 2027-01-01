import AllLowActiveCount
import N17TerminalPack

/-! Universal sharp bound for any all-low E5 support. The n17
exclusion has no conic, atom, or stationary-component hypothesis. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem exact_allLow_active_count_fifteen_or_sixteen
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5) (G:Finset I) (hE:supported T G E)
    (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) : G.card=15∨G.card=16 := by
  obtain ⟨hl,hu⟩:=exact_allLow_active_count_bounds T hT hi E he G hE a b hU
  by_contra hn
  have h17:G.card=17:=by omega
  exact native_allLow17_impossible T hT hi E he G h17 hE a b hU

set_option pp.fullNames true
#print axioms exact_allLow_active_count_fifteen_or_sixteen
end M3Integration
