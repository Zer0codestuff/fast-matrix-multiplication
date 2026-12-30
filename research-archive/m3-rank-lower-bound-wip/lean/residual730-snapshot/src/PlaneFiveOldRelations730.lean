import PlaneFiveHyperplane730
import ChartSelectorKnown730
/-! Literal exterior relations vanish on the two old shared slots
because the known actual C tests isolate them. The PU and PV
relations then coincide on exactly the common thirteen labels. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem relation_zero_single_support730 (T:Tape730 (K:=K)) (J:Finset (Fin 21))
    (j:{i // i∈J}) (A:Mat3 (K:=K)) (hA:T.alpha A j≠0)
    (hs:∀i:{i // i∈J},i≠j→T.alpha A i=0)
    (v:{i // i∈J}→K) (hv:v∈exteriorRelations T J):v j=0:=by
  classical
  have he:=exteriorAlpha_orthogonal T J A v hv
  change (∑i:{i // i∈J},T.alpha A i*v i)=0 at he
  rw [Finset.sum_eq_single j (fun i hi hne=>by rw [hs i hne,zero_mul]) (by simp)] at he
  exact (mul_eq_zero.mp he).resolve_left hA

theorem PU_old_shared_relations730 {T:Tape730 (K:=K)} {r:Fin 3→K} (C:Station730 T r)
    (v:{i // i∈Finset.univ\pu5set730}→K)
    (hv:v∈exteriorRelations T.reverse (Finset.univ\pu5set730))
    (j:{i // i∈Finset.univ\pu5set730}) (hj:j.val∈A1set) (hne:j.val≠6):
    v j=0:=by
  classical
  let S:=T.reverse
  let J:Finset (Fin 21):=Finset.univ\pu5set730
  have hcase:j.val=2∨j.val=4:=by
    simp [A1set] at hj
    tauto
  have hC0:activeSlice S.rotate (Matrix.vecMulVec vecJ vec0)=C0set:=
    (activeSlice_reverse_rotate_outer T vec0 vecJ).trans C.C0
  have hC1:activeSlice S.rotate (Matrix.vecMulVec vec1 vec1)=C1set:=
    (activeSlice_reverse_rotate_outer T vec1 vec1).trans C.C1
  rcases hcase with hj2|hj4
  · apply relation_zero_single_support730 S J j (Matrix.vecMulVec vecJ vec0) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec vecJ vec0):=by rw [hC0,hj2];decide
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈C0set:=by rw [←hC0];simpa [activeSlice,MatrixTape.alpha] using hn
      have he:∀i:Fin 21,i∈J→i∈C0set→i=2:=by decide
      exact hi (Subtype.ext ((he i i.property hh).trans hj2.symm))
  · apply relation_zero_single_support730 S J j (Matrix.vecMulVec vec1 vec1) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec vec1 vec1):=by rw [hC1,hj4];decide
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈C1set:=by rw [←hC1];simpa [activeSlice,MatrixTape.alpha] using hn
      have he:∀i:Fin 21,i∈J→i∈C1set→i=4:=by decide
      exact hi (Subtype.ext ((he i i.property hh).trans hj4.symm))

theorem PV_old_shared_relations730 {T:Tape730 (K:=K)} {r:Fin 3→K} (C:Station730 T r)
    (v:{i // i∈Finset.univ\pv5set730}→K)
    (hv:v∈exteriorRelations T.rotate.rotate (Finset.univ\pv5set730))
    (j:{i // i∈Finset.univ\pv5set730}) (hj:j.val∈B1set) (hne:j.val≠8):
    v j=0:=by
  classical
  let S:=T.rotate.rotate
  let J:Finset (Fin 21):=Finset.univ\pv5set730
  have hcase:j.val=1∨j.val=3:=by
    simp [B1set] at hj
    tauto
  have hC0:activeSlice S.rotate (Matrix.vecMulVec vec0 vecJ)=C0set:=C.C0
  have hC1:activeSlice S.rotate (Matrix.vecMulVec vec1 vec1)=C1set:=C.C1
  rcases hcase with hj1|hj3
  · apply relation_zero_single_support730 S J j (Matrix.vecMulVec vec1 vec1) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec vec1 vec1):=by rw [hC1,hj1];decide
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈C1set:=by rw [←hC1];simpa [activeSlice,MatrixTape.alpha] using hn
      have he:∀i:Fin 21,i∈J→i∈C1set→i=1:=by decide
      exact hi (Subtype.ext ((he i i.property hh).trans hj1.symm))
  · apply relation_zero_single_support730 S J j (Matrix.vecMulVec vec0 vecJ) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec vec0 vecJ):=by rw [hC0,hj3];decide
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈C0set:=by rw [←hC0];simpa [activeSlice,MatrixTape.alpha] using hn
      have he:∀i:Fin 21,i∈J→i∈C0set→i=3:=by decide
      exact hi (Subtype.ext ((he i i.property hh).trans hj3.symm))

def common730 : Finset (Fin 21):=(Finset.univ\pu5set730)\A1set

theorem common730_PV : common730=(Finset.univ\pv5set730)\B1set:=by decide

theorem common730_card : common730.card=13:=by decide

theorem common730_relations {T:Tape730 (K:=K)} (G:Finset (Fin 21)):
    exteriorRelations T.reverse G=exteriorRelations T.rotate.rotate G:=by
  classical
  ext v
  constructor
  · intro hv
    have hh:∑i:{j // j∈G},v i•(T.W i.val).transpose=0:=LinearMap.mem_ker.mp hv
    apply LinearMap.mem_ker.mpr
    change (∑i:{j // j∈G},v i•T.W i.val)=0
    simpa [Matrix.transpose_sum,Matrix.transpose_smul] using congrArg Matrix.transpose hh
  · intro hv
    have hh:∑i:{j // j∈G},v i•T.W i.val=0:=LinearMap.mem_ker.mp hv
    apply LinearMap.mem_ker.mpr
    change (∑i:{j // j∈G},v i•(T.W i.val).transpose)=0
    simpa [Matrix.transpose_sum,Matrix.transpose_smul] using congrArg Matrix.transpose hh

#print axioms relation_zero_single_support730
#print axioms PU_old_shared_relations730
#print axioms PV_old_shared_relations730
#print axioms common730_relations
end M3Low223
