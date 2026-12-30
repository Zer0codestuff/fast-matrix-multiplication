import PlaneFiveChartProbe730
import Chart730OverlapScalars
/-! Native coefficient reciprocity transports the two projected codes
between the reversed and cyclic exterior planes. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem PU_beta_word730 (T:Tape730 (K:=K)) (t b:Fin 3→K)
    (horth:dotProduct vec1 b=0):
    (fun i:{j // j∈common730}=>T.beta (Matrix.vecMulVec t b) i)∈
      (exteriorBeta T.reverse vec1 common730).range:=by
  let B:Mat3 (K:=K):=Matrix.vecMulVec b t
  have he:leftApply (Q:=Fin 3) vec1 B=0:=by
    rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,horth,zero_smul]
  refine ⟨⟨B,LinearMap.mem_ker.mpr he⟩,?_⟩
  funext i
  change T.reverse.rotate.rotate.gamma (Matrix.vecMulVec b t) i=T.beta (Matrix.vecMulVec t b) i
  have hh:=transpose_gamma T.rotate.rotate (Matrix.vecMulVec t b) i.val
  rw [Matrix.transpose_vecMulVec] at hh
  exact hh

theorem PV_alpha_word730 (T:Tape730 (K:=K)) (q p:Fin 3→K)
    (horth:dotProduct (![1,0,1]:Fin 3→K) q=0):
    (fun i:{j // j∈common730}=>T.alpha (Matrix.vecMulVec q p) i)∈
      (exteriorBeta T.rotate.rotate (![1,0,1]:Fin 3→K) common730).range:=by
  let A:Mat3 (K:=K):=Matrix.vecMulVec q p
  have he:leftApply (Q:=Fin 3) (![1,0,1]:Fin 3→K) A=0:=by
    rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,horth,zero_smul]
  exact ⟨⟨A,LinearMap.mem_ker.mpr he⟩,rfl⟩

theorem PU_mask_in_PV730 (T:Tape730 (K:=K)) (x:Fin 3→K):
    (fun i:{j // j∈common730}=>T.reverse.gamma (Matrix.vecMulVec x vec1) i)∈
      (exteriorBeta T.rotate.rotate (![1,0,1]:Fin 3→K) common730).range:=by
  have hh:=PV_alpha_word730 T vec1 x (by simp [dotProduct,Fin.sum_univ_three,vec1])
  have he:(fun i:{j // j∈common730}=>T.reverse.gamma (Matrix.vecMulVec x vec1) i)=
      (fun i:{j // j∈common730}=>T.alpha (Matrix.vecMulVec vec1 x) i):=by
    funext i
    have hh:=transpose_gamma T.rotate (Matrix.vecMulVec vec1 x) i.val
    rw [Matrix.transpose_vecMulVec] at hh
    exact hh
  rwa [he]

theorem PV_mask_in_PU730 (T:Tape730 (K:=K)) (x:Fin 3→K):
    (fun i:{j // j∈common730}=>T.rotate.rotate.gamma (Matrix.vecMulVec x ![1,0,1]) i)∈
      (exteriorBeta T.reverse vec1 common730).range:=
  PU_beta_word730 T x ![1,0,1] (by simp [dotProduct,Fin.sum_univ_three,vec1])

theorem common_native_word_kill730 {T:Tape730 (K:=K)} (C:Chart730One T)
    (p t:Fin 3→K) (i:Fin 21) (hi:i∉common730) (h9:i≠9) (h10:i≠10):
    T.alpha (Matrix.vecMulVec ![-1,1,1] p) i*T.beta (Matrix.vecMulVec t vec2) i=0:=by
  have hcase:∀i:Fin 21,i∉common730→i≠9→i≠10→i=1∨i=2∨i=3∨i=4∨i=6∨i=8:=by decide
  rcases hcase i hi h9 h10 with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [alpha_outer_held730 _ _ _ _ _ _ C.U1];simp [dotProduct,Fin.sum_univ_three]
  · rw [alpha_outer_held730 _ _ _ _ _ _ C.U2];simp [dotProduct,Fin.sum_univ_three]
  · rw [alpha_outer_held730 _ _ _ _ _ _ C.U3];simp [dotProduct,Fin.sum_univ_three]
  · rw [beta_outer_held730 _ _ _ _ _ _ C.V4];simp [dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [beta_outer_held730 _ _ _ _ _ _ C.V6];simp [dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ C.U8];simp [dotProduct,Fin.sum_univ_three]

end M3Low223
