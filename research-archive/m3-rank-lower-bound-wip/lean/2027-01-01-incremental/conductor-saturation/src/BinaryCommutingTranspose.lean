import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Pairwise commuting binary block matrices have invariant block
transpose rank in every field. A common invertible symmetric form is
constructed directly from one nonzero off-diagonal entry. -/
open scoped Matrix
namespace M3Foundation
variable {K:Type*} [Field K]
abbrev BinMat (K:Type*) := Matrix (Fin 2) (Fin 2) K

theorem upper_offdiag_common_form (T S:BinMat K) (h:T*S=S*T) (hb:T 0 1≠0) :
    let G:BinMat K:=!![(T 0 0-T 1 1)/T 0 1,1;1,0]
    G*S=S.transpose*G := by
  let G:BinMat K:=!![(T 0 0-T 1 1)/T 0 1,1;1,0]
  have he:=congrArg (fun M:BinMat K=>M 0 1) h
  simp [Matrix.mul_apply,Fin.sum_univ_two] at he
  change G*S=S.transpose*G
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hb] <;> first | linear_combination he | linear_combination -he | ring

theorem lower_offdiag_common_form (T S:BinMat K) (h:T*S=S*T) (hc:T 1 0≠0) :
    let G:BinMat K:=!![0,1;1,(T 1 1-T 0 0)/T 1 0]
    G*S=S.transpose*G := by
  let G:BinMat K:=!![0,1;1,(T 1 1-T 0 0)/T 1 0]
  have he:=congrArg (fun M:BinMat K=>M 1 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_two] at he
  change G*S=S.transpose*G
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hc] <;> first | linear_combination he | linear_combination -he | ring

theorem commuting_binary_common_form (N:Set (BinMat K))
    (hcomm:∀ A∈N,∀ B∈N,A*B=B*A) :
    ∃ G:BinMat K,G.det≠0∧∀ A∈N,G*A=A.transpose*G := by
  classical
  by_cases hb:∃ T∈N,T 0 1≠0
  · obtain ⟨T,hT,hb⟩:=hb
    let G:BinMat K:=!![(T 0 0-T 1 1)/T 0 1,1;1,0]
    have hG:G.det≠0:=by simp [G,Matrix.det_fin_two]
    exact ⟨G,hG,fun A hA=>upper_offdiag_common_form T A (hcomm T hT A hA) hb⟩
  · push_neg at hb
    by_cases hc:∃ T∈N,T 1 0≠0
    · obtain ⟨T,hT,hc⟩:=hc
      let G:BinMat K:=!![0,1;1,(T 1 1-T 0 0)/T 1 0]
      have hG:G.det≠0:=by simp [G,Matrix.det_fin_two]
      exact ⟨G,hG,fun A hA=>lower_offdiag_common_form T A (hcomm T hT A hA) hc⟩
    · push_neg at hc
      refine ⟨1,by simp,fun A hA=>?_⟩
      rw [Matrix.one_mul,Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb A hA,hc A hA]

theorem commuting_binary_block_transpose_rank
    (A B C D:BinMat K) (hcomm:∀ S∈({A,B,C,D}:Set (BinMat K)),
       ∀ T∈({A,B,C,D}:Set (BinMat K)),S*T=T*S) :
    (Matrix.fromBlocks A B C D).rank=(Matrix.fromBlocks A C B D).rank := by
  obtain ⟨G,hG,hform⟩:=commuting_binary_common_form _ hcomm
  let X:=Matrix.fromBlocks A B C D
  let Y:=Matrix.fromBlocks A C B D
  let Q:=Matrix.fromBlocks G (0:BinMat K) (0:BinMat K) G
  have hQ:Q.det≠0:=by change (Matrix.fromBlocks G (0:BinMat K) 0 G).det≠0;rw [Matrix.det_fromBlocks_zero₂₁];exact mul_ne_zero hG hG
  have he:Q*Y=X.transpose*Q:=by
    simp [Q,X,Y,Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose,hform A (by simp),hform B (by simp),hform C (by simp),hform D (by simp)]
  have hh:=congrArg Matrix.rank he
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hQ,Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hQ,Matrix.rank_transpose] at hh
  exact hh.symm

#print axioms upper_offdiag_common_form
#print axioms commuting_binary_common_form
#print axioms commuting_binary_block_transpose_rank
end M3Foundation
