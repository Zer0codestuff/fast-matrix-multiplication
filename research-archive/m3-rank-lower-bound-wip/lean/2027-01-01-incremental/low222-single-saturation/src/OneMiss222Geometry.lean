import OneMiss222Basic
import PlaneSelectors
import AtomGraph

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter 
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace OneMiss222Stations

theorem W_A_row {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (h:T.BrentExact) (j:Fin 2) (i:I) (hi:i∈D.A j):
    (T.W i).transpose∈pointBank (D.p j):=
  rankOne_support3_transpose_bank h.rotate (D.q j) (D.p j) (D.qNZ j) (D.pNZ j) (by simp) (D.A3 j) i
    (by rwa [D.Aeq])

theorem miss_orth {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (h:T.BrentExact) (hmiss:Disjoint (D.B 0) D.C):dotProduct D.r (D.t 0)=0:=by
  apply (opposite_pairing_zero_iff_disjoint h.rotate.rotate
    D.a D.r (D.t 0) (D.b 0) D.aNZ (D.tNZ 0) (D.bNZ 0)
    (by simp) (D.B3 0)).mpr
  change Disjoint (activeSlice T (Matrix.vecMulVec D.a D.r)) (activeSlice T.rotate.rotate (Matrix.vecMulVec (D.t 0) (D.b 0)))
  rw [D.Ceq,D.Beq]
  exact hmiss.symm

theorem station_disjoint_plane {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (J:Finset I) (hJ:∀i∈J,wRow T D.r i=0):Disjoint D.C J:=by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [←D.Ceq] at hi
  have hn:T.gamma (Matrix.vecMulVec D.a D.r) i≠0:=(Finset.mem_filter.mp hi).2
  exact hn (by rw [gamma_outer_wRow,hJ i hj,zero_dotProduct])

theorem only_old_B_in_plane {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Stations (K:=K) (I:=I) T) (hOther:(D.C∩D.B 1).Nonempty) (H:Finset I) (hH:∀i∈H,wRow T D.r i=0)
    (G:Finset I) (hG:G⊆H) (hAtom:CAtom T.rotate.rotate G):G=D.B 0:=by
  rcases D.Bcover G hAtom with he|he
  · exact he
  · obtain ⟨i,hi⟩:=hOther
    exact False.elim (Finset.disjoint_left.mp (D.station_disjoint_plane H hH)
      (Finset.mem_inter.mp hi).1 (hG (he.symm ▸ (Finset.mem_inter.mp hi).2)))


end OneMiss222Stations

#print axioms OneMiss222Stations.W_A_row
#print axioms OneMiss222Stations.miss_orth
#print axioms OneMiss222Stations.station_disjoint_plane
#print axioms OneMiss222Stations.only_old_B_in_plane
end M3Single222
