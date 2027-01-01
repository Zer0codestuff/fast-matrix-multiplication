import OneMiss222Stations

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Native M3Atoms  
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace OneMiss222Stations
theorem A3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (j:Fin 2):
    (activeSlice T.rotate (Matrix.vecMulVec (D.q j) (D.p j))).card=3 :=
  (congrArg Finset.card (D.Aeq j)).trans (D.Acard j)

theorem B3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (j:Fin 2):
    (activeSlice T.rotate.rotate (Matrix.vecMulVec (D.t j) (D.b j))).card=3 :=
  (congrArg Finset.card (D.Beq j)).trans (D.Bcard j)

theorem C3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T):
    (activeSlice T (Matrix.vecMulVec D.a D.r)).card=3 :=
  (congrArg Finset.card D.Ceq).trans D.Ccard


end OneMiss222Stations
#print axioms OneMiss222Stations.A3
#print axioms OneMiss222Stations.B3
#print axioms OneMiss222Stations.C3
end M3Single222
