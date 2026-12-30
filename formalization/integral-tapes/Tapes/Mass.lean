module
public import Tapes.Model

/-! The quadratic norm in the algebra with generator s satisfying s² = t. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n d : ℕ}

def quad (t : K) (w : Bit → K) := w 0 ^ 2 - t * w 1 ^ 2
def bin (t a b : K) := a • (1 : PairMat K) + b • rootMat t
def twins (t : K) (w : Bit → K) : PairMat K :=
  Matrix.of fun i j => if j = 0 then w i else (rootMat t *ᵥ w) i

theorem twins_det (t : K) (w : Bit → K) : (twins t w).det = quad t w := by
  rw [det_fin_two]
  simp [twins,quad,rootMat,mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem quad_smul (t c : K) (w : Bit → K) :
    quad t (c • w) = c^2 * quad t w := by
  simp only [quad,Pi.smul_apply,smul_eq_mul]
  ring
theorem quad_bin (t a b : K) (w : Bit → K) :
    quad t (bin t a b *ᵥ w) = (a^2 - t*b^2) * quad t w := by
  simp [quad,bin,rootMat,mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.one_apply]
  ring

namespace Chart
variable (G : Chart K)
def fstForm (i : Bit) (t : K) := G.g i 1 ^ 2 - t * G.g i 0 ^ 2
def sndForm (j : Bit) (t : K) := G.h j 0 ^ 2 - t * G.h j 1 ^ 2
def scalar := G.g.det⁻¹ ^ 2 * G.h.det⁻¹ ^ 2
def cubic := G.h.det ^ 2 * G.g.det⁻¹ ^ 2
theorem det_g : G.g.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← det_mul,G.gu,det_one]; exact one_ne_zero : G.g.det * G.u.det ≠ 0)
theorem det_h : G.h.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← det_mul,G.hv,det_one]; exact one_ne_zero : G.h.det * G.v.det ≠ 0)
theorem scalar_ne : G.scalar ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero G.det_g))
  (pow_ne_zero _ (inv_ne_zero G.det_h))
theorem cubic_ne : G.cubic ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ G.det_h) (pow_ne_zero _ (inv_ne_zero G.det_g))

theorem inv_column (i : Bit) (t : K) :
    quad t (G.u.col (rev i)) = G.g.det⁻¹ ^ 2 * G.fstForm i t := by
  rw [← inv_eq_right_inv G.gu,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two]
  rcases bits i with rfl|rfl <;> simp [quad,rev,fstForm] <;> ring
theorem inv_row (j : Bit) (t : K) :
    G.v 1 (rev j)^2 - t * G.v 0 (rev j)^2 = G.h.det⁻¹ ^ 2 * G.sndForm j t := by
  rw [← inv_eq_right_inv G.hv,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two]
  rcases bits j with rfl|rfl <;> simp [rev,sndForm] <;> ring

theorem tail_mass (x : Ax) (t : K) (w : Bit → K) :
    quad t ((smallTest t).tail G t (turn x) *ᵥ w) =
    G.scalar * (G.fstForm x.1 t * G.sndForm x.2 t) * quad t w := by
  change quad t (bin t (G.line t (turn x)) (G.slope (turn x)) *ᵥ w) = _
  rw [quad_bin,scalar,mul_mul_mul_comm (G.g.det⁻¹ ^ 2),← G.inv_column,← G.inv_row]
  simp only [quad,line,slope,dual,turn,col_apply]
  ring

set_option maxHeartbeats 800000 in
theorem wedge_factor (i j : Bit) (t : K) :
    (smallTest t).wedge (G.forms t (i,0)) (G.forms t (j,1)) =
      G.h.det • (bin t (G.g i 1) (-G.g i 0) * bin t (G.g j 1) (-G.g j 0)) := by
  ext a b
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp [Test.wedge,Test.A,Test.B,Test.C,Test.D,Test.E,smallTest,bin,block,rootMat,
      forms,q,r,y,z,base,Matrix.mul_apply,Matrix.det_fin_two,Matrix.one_apply,
      vecHead,vecTail,Fin.sum_univ_two] <;> ring

theorem seed_mass (i j k : Bit) (t : K) :
    quad t ((smallTest t).wedge (G.forms t (j,0)) (G.forms t (k,1)) *ᵥ G.u.col (rev i)) =
    G.cubic * (G.fstForm i t * G.fstForm j t * G.fstForm k t) := by
  rw [G.wedge_factor,Matrix.smul_mulVec,quad_smul,← mulVec_mulVec,quad_bin,quad_bin,G.inv_column]
  unfold cubic fstForm
  ring
end Chart
end Tapes.Rect
