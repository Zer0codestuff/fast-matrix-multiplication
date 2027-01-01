import BinaryCommutingTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! Scalar gauges on the two small coefficient axes preserve both
native Kronecker-sum ranks. This is the exact bridge needed for
binary evaluation-pencil classification without Kronecker canonical
form. -/
open scoped BigOperators Matrix Kronecker
namespace M3Foundation
variable {K J:Type*} [Field K] [Fintype J]

abbrev PhysicalMat (K:Type*) := Matrix (Fin 3) (Fin 3) K
abbrev CoefficientBlock (K:Type*) := Matrix (Fin 2×Fin 3) (Fin 2×Fin 3) K

def coefficientFlatten (E:J→BinMat K) (P:J→PhysicalMat K) : CoefficientBlock K:=
  ∑ j,E j ⊗ₖ P j

def coefficientGauge (G:BinMat K) : CoefficientBlock K:=G ⊗ₖ (1:PhysicalMat K)

theorem coefficientGauge_det_ne_zero (G:BinMat K) (hG:G.det≠0) : (coefficientGauge G).det≠0:=by
  unfold coefficientGauge
  rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
  exact pow_ne_zero _ hG

theorem coefficientFlatten_gauge (E:J→BinMat K) (P:J→PhysicalMat K) (G H:BinMat K) :
    coefficientFlatten (fun j=>G*E j*H) P =
      coefficientGauge G * coefficientFlatten E P * coefficientGauge H := by
  unfold coefficientFlatten coefficientGauge
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,←Matrix.mul_kronecker_mul,Matrix.mul_one]

theorem coefficientFlatten_gauge_rank (E:J→BinMat K) (P:J→PhysicalMat K)
    (G H:BinMat K) (hG:G.det≠0) (hH:H.det≠0) :
    (coefficientFlatten (fun j=>G*E j*H) P).rank=(coefficientFlatten E P).rank := by
  rw [coefficientFlatten_gauge,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (coefficientGauge_det_ne_zero H hH),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (coefficientGauge_det_ne_zero G hG)]

theorem coefficientTranspose_gauge_rank (E:J→BinMat K) (P:J→PhysicalMat K)
    (G H:BinMat K) (hG:G.det≠0) (hH:H.det≠0) :
    (coefficientFlatten (fun j=>(G*E j*H).transpose) P).rank=
      (coefficientFlatten (fun j=>(E j).transpose) P).rank := by
  have he: (fun j=>(G*E j*H).transpose)=fun j=>H.transpose*(E j).transpose*G.transpose := by
    funext j
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he]
  exact coefficientFlatten_gauge_rank (fun j=>(E j).transpose) P H.transpose G.transpose
    (by simpa using hH) (by simpa using hG)

theorem coefficientFlatten_symmetrizable_rank (E:J→BinMat K) (P:J→PhysicalMat K)
    (G H:BinMat K) (hG:G.det≠0) (hH:H.det≠0)
    (hs:∀ j,(G*E j*H).transpose=G*E j*H) :
    (coefficientFlatten E P).rank=(coefficientFlatten (fun j=>(E j).transpose) P).rank := by
  have he: (fun j=>(G*E j*H).transpose)=fun j=>G*E j*H := funext hs
  rw [←coefficientFlatten_gauge_rank E P G H hG hH,
    ←coefficientTranspose_gauge_rank E P G H hG hH,he]

#print axioms coefficientFlatten_gauge_rank
#print axioms coefficientTranspose_gauge_rank
#print axioms coefficientFlatten_symmetrizable_rank
end M3Foundation
