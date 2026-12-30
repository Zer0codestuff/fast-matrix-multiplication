import RestrictedTrim
import NativeCodimTwoSeventeen
namespace M3Foundation
variable {K I:Type*} [Field K] [Fintype I]

theorem native_codim_two17
    [IsAlgClosed K] {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=2)
    (h:T.RestrictedExact (normalTests N)) :
    17≤Fintype.card I := by
  by_contra! hcard
  exact normal_codim_two16_impossible N hN h.trimU ((trimU_card T).trans (by omega)) (trimU_nonzero T)

#print axioms native_codim_two17
end M3Foundation
