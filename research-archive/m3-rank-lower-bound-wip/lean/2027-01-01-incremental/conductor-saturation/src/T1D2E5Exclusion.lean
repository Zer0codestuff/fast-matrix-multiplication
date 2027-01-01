import NativeRankTwoE5
import LowAtomRankTwoResponse
/-! The exact normalized low-atom d=2,t=1 source has a rank-two second
response; its first product rank is therefore at most four. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem LowAtomNormalizedSource.d2_t1_firstProduct_le_four
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0)
    (hd:Module.finrank K (T.conductorD eta)=2)
    (ht:Module.finrank K (T.secondZ eta)=1):
    Module.finrank K (T.conductorE eta)≤4:=by
  obtain ⟨z,hz,u,hu⟩:=src.second_response_rankTwo hd ht
  exact src.hm.1.second_rankTwo_forbids_e_five eta src.heta src.h1 src.hnz z hz u hu

#print axioms LowAtomNormalizedSource.d2_t1_firstProduct_le_four
end M3Atoms
