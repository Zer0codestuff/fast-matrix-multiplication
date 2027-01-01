import Tape
namespace M3Aligned966
open M3Foundation
abbrev OldLabel := Fin 2×Fin 7
abbrev Slots := OldLabel⊕Fin 7
abbrev Tape (K:Type*) [Field K] :=MatrixTape K (Fin 3) (Fin 3) (Fin 3) Slots
end M3Aligned966
