module
public import Tapes.Charts

/-! Unnormalized and normalized slices of a presentation by simple products. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n : ℕ} {R : Type} [CommRing R]

def block (i j : Bit) : PairMat R :=
  Matrix.of fun k l => if k = i ∧ j = l then 1 else 0
theorem block_pair (g h : PairMat R) (i j k l : Bit) :
    (g * block (R:=R) i j * hᵀ) k l = g k i * h l j := by
  simp [Matrix.mul_apply,block,ite_and,mul_ite,ite_mul]

def fieldOf (f : Ax → R) : PairMat R := Matrix.of fun i j => f (i,j)
theorem Chart.field_base (A : Chart R) (i j : Bit) :
    fieldOf (A.base i j) = A.g * block (R:=R) i j * A.hᵀ := by
  ext k l
  exact (block_pair A.g A.h i j k l).symm
theorem Chart.field_q (A : Chart R) : fieldOf A.q = A.g * A.hᵀ := by
  ext i j
  simp [fieldOf,Chart.q,Chart.base,Matrix.mul_apply,Fin.sum_univ_two]

namespace Batch
variable (P : Batch K n) (A : Chart K)
def score (f : Ax → K) (t : Terms n) := ∑ x, f x * P.a x t
def normed (f : Ax → K) (t : Terms n) := P.score f t / P.score A.q t
def slice (f : Ax → K) := P.b * diagonal (P.score f) * P.cᵀ
def Regular := ∀ t, P.score A.q t ≠ 0

theorem slice_formula (f : Ax → K) : P.slice f = ∑ x, f x • P.total x := by
  ext i j
  rw [slice,Matrix.mul_apply,Matrix.sum_apply]
  simp only [Matrix.mul_diagonal,transpose_apply,score,mul_sum,Finset.sum_mul,Matrix.smul_apply,
    smul_eq_mul,total_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem score_swap (f g : Ax → K) (e : ∀ x, f x = g x.swap) :
    P.flip.score f = P.score g := by
  ext t
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => by rw [e]; rfl
theorem score_reverse : P.score A.reverse.q = P.score A.q := by
  rw [show A.reverse.q = A.q from funext A.rev_q]
theorem score_right : P.flip.score A.right.q = P.score A.q :=
  P.score_swap _ _ A.right_q
theorem normed_reverseR : P.normed A.reverse A.reverse.r = P.normed A A.y := by
  ext t
  rw [normed,normed,score_reverse,show A.reverse.r = A.y from funext A.rev_r]
theorem normed_reverseY : P.normed A.reverse A.reverse.y = P.normed A A.r := by
  ext t
  rw [normed,normed,score_reverse,show A.reverse.y = A.r from funext A.rev_y]
theorem normed_rightR : P.flip.normed A.right A.right.r = P.normed A A.r := by
  ext t
  rw [normed,normed,score_right,P.score_swap _ _ A.right_r]
theorem normed_rightY : P.flip.normed A.right A.right.y = P.normed A A.y := by
  ext t
  rw [normed,normed,score_right,P.score_swap _ _ A.right_y]

theorem scale_prod (f : Ax → K) (e : Regular P A) (t : Terms n) :
    P.score A.q t * P.normed A f t = P.score f t := mul_div_cancel₀ _ (e t)

theorem slice_drops {Q : Batch L n} (e : Approaches O Q) {f : Ax → L} {g : Ax → Red O}
    (h : Links O f g) : Drops O (Q.slice f) (tile n (fieldOf g)) := by
  have E : tile n (fieldOf g) = ∑ x, g x • target (Red O) n x := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [tile,fieldOf,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      target,Fintype.sum_prod_type,ite_and,mul_ite,mul_one,mul_zero,
      sum_ite_irrel,sum_ite_eq,mem_univ,ite_true,sum_const_zero]
  rw [slice_formula,E]
  exact Drops.sum _ fun x _ => Drops.smul (e x) (h x)
end Batch

def swapper (R : Type) [CommRing R] (n : ℕ) := tile n (exchange R)
theorem swapper_sq : swapper R n * swapper R n = 1 := by
  rw [swapper,tile_mul,exchange_sq,tile_one]
theorem swapper_tr : (swapper R n)ᵀ = swapper R n := by
  rw [swapper,tile_transpose,exchange_tr]

abbrev Full (R : Type) [CommRing R] (n : ℕ) := Frame R (Lane n) (Terms n) (Fin n)

def Frame.reflect (F : Full R n) : Full R n where
  B := swapper R n * F.B
  C := F.C * swapper R n
  D := F.D
  E := F.E
  unit := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc F.B,F.unit,Matrix.one_mul,swapper_sq]
  proj := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (swapper R n),swapper_sq,Matrix.one_mul,F.proj]

theorem Frame.reflect_out (F : Full R n) (x : Terms n → R) :
    F.reflect.out x = swapper R n * F.out x := by
  simp only [reflect,out,Matrix.mul_assoc]
end Tapes.Rect
