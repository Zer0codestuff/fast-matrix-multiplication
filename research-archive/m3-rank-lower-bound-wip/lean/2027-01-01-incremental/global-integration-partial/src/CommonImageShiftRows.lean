import N17ScalarShift
import Mathlib.LinearAlgebra.Eigenspace.Basic
import MMRank.GenericMatrixDirections

/-! Elementary fixed-left-eigenrow terminal for a common-image
rank-two normal pencil. One generic sample makes three selected
eigenrows independent; an eigenvalue collision elsewhere forces
the chosen shifted response to drop rank. No pencil classification. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem finite_linear_forms_avoid {L J:Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [Fintype J] (f:J→Module.Dual K L) (hf:∀ j,f j≠0) :
    ∃ x:L,∀ j,f j x≠0 := by
  let d:=Module.finrank K L
  let B:=Module.finBasisOfFinrankEq K L (rfl:Module.finrank K L=d)
  let A(j:J):Matrix Unit (Fin d) K:=fun _ i=>f j (B i)
  let p(j:J):MvPolynomial (Fin d) K:=MMRank.matrixVectorPolynomial (A j) ()
  have he(j:J)(x:Fin d→K):MvPolynomial.eval x (p j)=f j (∑ i:Fin d,x i • B i) := by
    rw [MMRank.matrixVectorPolynomial_eval,map_sum]
    simp [A,Matrix.mulVec,dotProduct,map_smul,mul_comm]
  have hp(j:J):p j≠0 := by
    intro hz
    apply hf j
    ext x
    have hh:=he j (fun i=>B.repr x i)
    rw [hz,map_zero,B.sum_repr] at hh
    exact hh.symm
  obtain ⟨x,hx⟩:=MMRank.exists_eval_all_ne_zero p hp
  exact ⟨∑ i:Fin d,x i • B i,fun j=>he j x ▸ hx j⟩

theorem distinct_left_eigenrows_independent
    (Z:MatThree K) (lam:Fin 3→K) (h:Function.Injective lam)
    (y:Fin 3→Fin 3→K) (hy0:∀ i,y i≠0)
    (hy:∀ i,Matrix.vecMul (y i) Z=lam i • y i) : LinearIndependent K y := by
  apply Module.End.eigenvectors_linearIndependent' Z.transpose.mulVecLin lam h y
  intro i
  exact ⟨by
    rw [Module.End.mem_eigenspace_iff]
    change Z.transpose.mulVec (y i)=_
    rw [Matrix.mulVec_transpose]
    exact hy i,hy0 i⟩

theorem fixed_eigenrows_shift_rank_ge_two
    (Z:MatThree K) (l:K) (y:Fin 2→Fin 3→K) (hy:LinearIndependent K y)
    (a:Fin 2→K) (ha:∀ i,a i≠0)
    (he:∀ i,Matrix.vecMul (y i) (Z+l • (1:MatThree K))=a i • y i) :
    2≤(Z+l • (1:MatThree K)).rank := by
  let Y:Matrix (Fin 2) (Fin 3) K:=Matrix.of y
  let D:Matrix (Fin 2) (Fin 2) K:=Matrix.diagonal a
  have hY:Y.rank=2 := by rw [←Matrix.finrank_span_range_row];exact finrank_span_eq_card hy
  have hD:D.det≠0:=by rw [Matrix.det_diagonal];exact Finset.prod_ne_zero_iff.mpr (fun i _=>ha i)
  have heq:Y*(Z+l • (1:MatThree K))=D*Y := by
    ext i j
    have hh:=congrFun (he i) j
    simpa [Y,D,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply] using hh
  have hh:=Matrix.rank_mul_le_right Y (Z+l • (1:MatThree K))
  rw [heq,Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hD,hY] at hh
  exact hh

theorem fixed_eigenrows_shift_rank_le_one
    (Z:MatThree K) (l:K) (y:Fin 2→Fin 3→K) (hy:LinearIndependent K y)
    (he:∀ i,Matrix.vecMul (y i) (Z+l • (1:MatThree K))=0) :
    (Z+l • (1:MatThree K)).rank≤1 := by
  let Y:Matrix (Fin 2) (Fin 3) K:=Matrix.of y
  have hY:Y.rank=2 := by rw [←Matrix.finrank_span_range_row];exact finrank_span_eq_card hy
  have heq:Y*(Z+l • (1:MatThree K))=0 := by
    ext i j
    exact congrFun (he i) j
  have hh:=Matrix.rank_add_rank_le_card_of_mul_eq_zero heq
  rw [hY,Fintype.card_fin] at hh
  omega

set_option pp.fullNames true
#print axioms finite_linear_forms_avoid
#print axioms distinct_left_eigenrows_independent
#print axioms fixed_eigenrows_shift_rank_ge_two
#print axioms fixed_eigenrows_shift_rank_le_one
end M3Integration
