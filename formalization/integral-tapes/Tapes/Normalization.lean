module
public import Tapes.Contractions

/-! Normalizing one slice while retaining a common complementary frame for both legs. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n : ℕ}

structure Normal (O : ValuationSubring L) (P : Batch L n) (A : Chart L)
    (B : Chart (Red O)) where
  reduces : Chart.Reduces O A B
  regular : P.Regular A
  near : Batch.Approaches O P
  S : Panel L n
  T : Panel L n
  s : Terms n → L
  t : Terms n → L
  ss : Drops O S (tile n B.u)
  tt : Drops O T (tile n B.v)
  st : ∀ i, s i * t i = P.score A.q i
  F : Full L n
  left : F.B = S * P.b * diagonal s
  right : F.C = diagonal t * P.cᵀ * Tᵀ

namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
theorem make (r : Chart.Reduces O A B) (h : P.Regular A)
    (a : Batch.Approaches O P) : Nonempty (Normal O P A B) := by
  let S := tile n A.u
  let M := S * P.slice A.q
  have hs : Drops O S (tile n B.u) := r.u.tile _
  have hm : Drops O M (tile n B.hᵀ) := by
    have H := hs.mul (Batch.slice_drops a r.q)
    rw [tile_mul,B.field_q,← Matrix.mul_assoc,B.ug,Matrix.one_mul] at H
    exact H
  have e : tile n B.hᵀ * tile n B.vᵀ = 1 := by
    rw [tile_mul,← transpose_mul,B.vh,transpose_one,tile_one]
  obtain ⟨hl,_,ht⟩ := hm.inverse e
  let X := S * P.b
  let Y := diagonal (P.score A.q) * P.cᵀ * M⁻¹
  have id : X * Y = 1 := by
    simpa only [X,Y,M,Batch.slice,Matrix.mul_assoc] using hl
  obtain ⟨D,E,he⟩ := complementary (W:=Fin n) id (by simp [Terms,Lane,Bit]; omega)
  refine ⟨r,h,a,S,(M⁻¹)ᵀ,fun _ => 1,P.score A.q,hs,?_,fun i => one_mul _,
    ⟨X,Y,D,E,id,he⟩,?_,?_⟩
  · rw [← transpose_transpose B.v,← tile_transpose]
    exact ht.transpose
  · rw [diagonal_one,Matrix.mul_one]
  · rw [transpose_transpose]

variable (N : Normal O P A B)
def reverse : Normal O P A.reverse B.reverse where
  reduces := N.reduces.reverse
  regular := by rw [Batch.Regular,P.score_reverse]; exact N.regular
  near := N.near
  S := swapper L n * N.S
  T := swapper L n * N.T
  s := N.s
  t := N.t
  ss := by
    have e := (Chart.Reduces.exchange' (O:=O)).tile n |>.mul N.ss
    rw [tile_mul] at e
    exact e
  tt := by
    have e := (Chart.Reduces.exchange' (O:=O)).tile n |>.mul N.tt
    rw [tile_mul] at e
    exact e
  st i := by rw [P.score_reverse]; exact N.st i
  F := N.F.reflect
  left := by simp only [Frame.reflect,N.left,Matrix.mul_assoc]
  right := by simp only [Frame.reflect,N.right,transpose_mul,swapper_tr,Matrix.mul_assoc]

def opposite : Normal O P.flip A.right B.right where
  reduces := N.reduces.right
  regular := by rw [Batch.Regular,P.score_right]; exact N.regular
  near := N.near.flip
  S := swapper L n * N.T
  T := swapper L n * N.S
  s := N.t
  t := N.s
  ss := N.reverse.tt
  tt := N.reverse.ss
  st i := by rw [P.score_right,mul_comm]; exact N.st i
  F := N.F.flip.reflect
  left := by
    simp only [Frame.reflect,Frame.flip,N.right,Batch.flip,transpose_mul,transpose_transpose,
      diagonal_transpose,Matrix.mul_assoc]
  right := by
    simp only [Frame.reflect,Frame.flip,N.left,Batch.flip,transpose_mul,swapper_tr,
      diagonal_transpose,Matrix.mul_assoc]

theorem act (f : Ax → L) :
    N.F.act (P.normed A f) = N.S * P.slice f * N.Tᵀ := by
  have e : diagonal N.s * diagonal (P.normed A f) * diagonal N.t = diagonal (P.score f) := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    ext i
    rw [mul_right_comm,N.st,P.scale_prod _ _ N.regular]
  rw [Frame.act,N.left,N.right,Batch.slice,← e]
  simp only [Matrix.mul_assoc]

theorem act_base (i j : Bit) :
    Drops O (N.F.act (P.normed A (A.base i j))) (tile n (block i j)) := by
  rw [N.act]
  have e := (N.ss.mul (Batch.slice_drops N.near (N.reduces.base i j))).mul N.tt.transpose
  rw [tile_mul,tile_transpose,tile_mul,B.field_base,← Matrix.mul_assoc,← Matrix.mul_assoc,B.ug,
    Matrix.one_mul, Matrix.mul_assoc (block (R:=Red O) i j),← transpose_mul,B.vh,transpose_one,Matrix.mul_one] at e
  exact e

theorem unit_pair : N.S * P.slice A.q * N.Tᵀ = 1 := by
  rw [← N.act]
  have hn : P.normed A A.q = (fun _ => 1) := funext fun _ => div_self (N.regular _)
  rw [hn,Frame.act,diagonal_one,Matrix.mul_one,N.F.unit]

theorem right_invertible : N.Tᵀ * (N.S * P.slice A.q) = 1 :=
  mul_eq_one_comm.mp N.unit_pair

theorem sn (j : Terms n) : N.s j ≠ 0 :=
  left_ne_zero_of_mul (by rw [N.st j]; exact N.regular j : N.s j * N.t j ≠ 0)
end Normal
end Tapes.Rect
