module
public import Tapes.Reading

/-! The moving off-diagonal slice has a constant invertible commutator. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n : ℕ} {R : Type} [CommRing R]

def hyper (R : Type) [CommRing R] : PairMat R := !![-1,0;0,1]
theorem hyper_sq : hyper R * hyper R = 1 := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [hyper,Matrix.mul_apply,Fin.sum_univ_two]
theorem block_bracket : bracket (block (R:=R) 1 0) (block 0 1) = hyper R := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [bracket,block,hyper,Matrix.mul_apply]

def joinAt (f : K →+* R) (t : R) (u v : I → K) : I → R :=
  (f ∘ u) + t • (f ∘ v)
def vary (f : K →+* R) (t : R) (A B : Matrix I J K) := A.map f + t • B.map f

theorem interpolate [Fintype J] [DecidableEq J]
    (M : Matrix I J K) {U : Type} (N : Matrix J U K) (f : K →+* R) (t : R)
    (u v : J → K) :
    M.map f * diagonal (joinAt f t u v) * N.map f =
      vary f t (M * diagonal u * N) (M * diagonal v * N) := by
  have E : diagonal (joinAt f t u v) =
      diagonal (f ∘ u) + t • diagonal (f ∘ v) := by
    rw [← diagonal_smul,diagonal_add]
    rfl
  rw [E,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,vary]
  simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero f),Function.comp_def]

theorem bracket_vary [Fintype I] (f : K →+* R) (t : R) (A B : Matrix I I K) :
    bracket (vary f t A B) (B.map f) = (bracket A B).map f := by
  rw [bracket,vary,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    add_sub_add_right_eq_sub,bracket,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul]
  exact map_sub f

namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
variable (N : Normal O P A B)
def X := N.F.act (P.normed A A.r)
def Y := N.F.act (P.normed A A.y)
def Z := N.F.act (P.normed A A.z)
def commutator := bracket N.X N.Y
def Jinv := N.commutator⁻¹
theorem dropsX : Drops O N.X (tile n (block 1 0)) := N.act_base 1 0
theorem dropsY : Drops O N.Y (tile n (block 0 1)) := N.act_base 0 1
theorem dropsZ : Drops O N.Z (tile n (block 1 1)) := N.act_base 1 1
theorem dropsJ : Drops O N.commutator (tile n (hyper (Red O))) := by
  have h := N.dropsX.bracket N.dropsY
  simp only [bracket,tile_mul,tile_sub] at h
  rw [← block_bracket]
  exact h
theorem inverse : N.commutator * N.Jinv = 1 ∧ N.Jinv * N.commutator = 1 ∧
    Drops O N.Jinv (tile n (hyper (Red O))) :=
  N.dropsJ.inverse (by rw [tile_mul,hyper_sq,tile_one])

def U := N.F.out (P.normed A A.r)
def W := N.F.out (P.normed A A.y)
def V := N.F.back (P.normed A A.r)
def ZV := N.F.back (P.normed A A.y)

theorem reverseU : N.reverse.U = swapper L n * N.W := by
  rw [U,P.normed_reverseR]; exact Frame.reflect_out _ _
theorem reverseW : N.reverse.W = swapper L n * N.U := by
  rw [W,P.normed_reverseY]; exact Frame.reflect_out _ _
theorem oppositeU : N.opposite.U = swapper L n * N.Vᵀ := by
  rw [U,P.normed_rightR]
  exact (Frame.reflect_out _ _).trans (by rw [Frame.out_flip]; rfl)
theorem oppositeW : N.opposite.W = swapper L n * N.ZVᵀ := by
  rw [W,P.normed_rightY]
  exact (Frame.reflect_out _ _).trans (by rw [Frame.out_flip]; rfl)

theorem size (n : ℕ) : Fintype.card (Lane n) = 2 * Fintype.card (Fin n) := by
  simp [Lane,Bit]

variable (f : L →+* R) (t : R)
def rx (P : Batch L n) (A : Chart L) := joinAt f t (P.normed A A.r) (P.normed A A.y)
def test := (N.F.extend f).probe (rx f t P A) (f ∘ P.normed A A.y) (f ∘ P.normed A A.z)
  (N.Jinv.map f)
def reader : Reader R (Lane n) := ⟨A.map f,t,N.test f t,N.S.map f⟩

theorem testX : (N.test f t).X = vary f t N.X N.Y := interpolate _ _ _ _ _ _
theorem testY : (N.test f t).Y = N.Y.map f := by
  simp only [test,Y,Frame.probe,Frame.extend,Frame.act,Matrix.map_mul,diagonal_map (map_zero f),
    Function.comp_def]
theorem testZ : (N.test f t).Z = N.Z.map f := by
  simp only [test,Z,Frame.probe,Frame.extend,Frame.act,Matrix.map_mul,diagonal_map (map_zero f),
    Function.comp_def]
theorem testM : (N.test f t).M = bracket (N.test f t).X (N.test f t).Z * N.Jinv.map f := rfl
theorem testJ : bracket (N.test f t).X (N.test f t).Y = N.commutator.map f := by
  rw [N.testX,N.testY,bracket_vary]; rfl
theorem test_inv : bracket (N.test f t).X (N.test f t).Y * N.Jinv.map f = 1 := by
  rw [N.testJ,← Matrix.map_mul,N.inverse.1]; simp
theorem test_out : (N.F.extend f).out (rx f t P A) = vary f t N.U N.W :=
  interpolate _ _ _ _ _ _
theorem test_back : (N.F.extend f).back (rx f t P A) = vary f t N.V N.ZV :=
  interpolate _ _ _ _ _ _

end Normal
end Tapes.Rect
