module
public import Tapes.Primitive

/-! Reversing the chart reflects the determinant in degree n, including any root at infinity. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix Polynomial
variable {n : ℕ} {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  {s : Finset (Fin n)} {R : Type} [CommRing R]

def pencilDet (U V : Matrix (Fin n) (Fin n) L) := (vary C X U V).det

theorem pencil_bound (U V : Matrix (Fin n) (Fin n) L) :
    (pencilDet U V).natDegree ≤ n := by
  rw [pencilDet,det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_trans ?_ (show ∑ _ : Fin n, 1 ≤ n by simp)
  apply Finset.sum_le_sum
  intro i _
  unfold vary
  exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))

theorem pencil_eval (U V : Matrix (Fin n) (Fin n) L) (a : L) :
    (pencilDet U V).eval a = (U + a • V).det := by
  change evalRingHom a (vary C X U V).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change eval a (C (U i j) + X * C (V i j)) = _
  simp
  rw [mul_comm]

theorem pencil_reflect [Infinite L] (U V : Matrix (Fin n) (Fin n) L) :
    reflect n (pencilDet U V) = pencilDet V U := by
  apply mul_left_cancel₀ (X_ne_zero (R:=L))
  apply Polynomial.funext
  intro a
  rw [eval_mul,eval_mul,eval_X]
  by_cases ha : a = 0
  · simp [ha]
  let _ := invertibleOfNonzero (inv_ne_zero ha)
  have he := eval₂_reflect_mul_pow (RingHom.id _) a⁻¹ n _ (pencil_bound U V)
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,pencil_eval] at he
  rw [pencil_eval,show V + a • U = a • (U + a⁻¹ • V) by
    rw [smul_add,smul_inv_smul₀ ha,add_comm],det_smul,Fintype.card_fin,← he,inv_pow]
  field_simp

theorem vary_left (f : L →+* R) (t : R) [Fintype I] (D : Matrix J I L)
    (U V : Matrix I (Fin n) L) :
    D.map f * vary f t U V = vary f t (D * U) (D * V) := by
  rw [vary,vary,Matrix.map_mul,Matrix.map_mul,Matrix.mul_add,Matrix.mul_smul]

namespace Normal
variable (N : Normal O P A B) (e : OrderOn s)

theorem left_minor : N.minor e 1 =
    pencilDet ((window L e)ᵀ * N.U) ((window L e)ᵀ * N.W) := by
  rw [minor,Matrix.map_one _ (map_zero C) (map_one C),Matrix.mul_one,
    ← window_map (C : L →+* L[X]),← transpose_map,vary_left]
  rfl

theorem reverse_minor [Infinite L] :
    N.reverse.minor e (swapper L n) = reflect n (N.minor e 1) := by
  rw [left_minor,pencil_reflect,minor,N.reverseU,N.reverseW,Matrix.mul_assoc, vary_left,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,swapper_sq,Matrix.one_mul,Matrix.one_mul,
    ← window_map (C : L →+* L[X]),← transpose_map,vary_left]
  rfl

theorem right_minor {r : Finset (Fin n)} (f : OrderOn r) (h : Disjoint s r) :
    N.minor e 1 ∣ N.opposite.minor f (N.Jinvᵀ * swapper L n) := by
  rw [minor,Matrix.map_one _ (map_zero C) (map_one C),Matrix.mul_one]
  exact N.shared_minor C Polynomial.X e f h
end Normal
end Tapes.Rect
