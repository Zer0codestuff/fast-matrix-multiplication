import ExactPlaneSeven
import ExactPlaneEight
/-! Exact 730 chart coordinates; independent of scalar projection refinements. -/
open scoped Matrix
namespace M3Low223
open M3Foundation
variable {K : Type*} [Field K]
abbrev Mat3 := Matrix (Fin 3) (Fin 3) K
abbrev Tape730 := MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)
def vec0 : Fin 3→K := ![1,0,0]
def vec1 : Fin 3→K := ![0,1,0]
def vec2 : Fin 3→K := ![0,0,1]
def vecJ : Fin 3→K := ![1,1,1]
end M3Low223
