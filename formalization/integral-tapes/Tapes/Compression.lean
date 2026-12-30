module
public import Tapes.Reduction
public import Tapes.Quota

/-! A diagonal compression and its complementary projection. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {T W : Type} [Fintype I] [Fintype T] [Fintype W]
  [DecidableEq I] [DecidableEq T]

theorem rankFactor {A : Matrix T T K} (h : A.rank = Fintype.card W) :
    ∃ (D : Matrix T W K) (E : Matrix W T K), D * E = A := by
  let V := A.mulVecLin.range
  let b := Module.finBasisOfFinrankEq K V ((finrank_range_mulVecLin A).trans h)
  let c (j : T) : V := ⟨A.col j, Pi.single j 1, mulVec_single_one A j⟩
  let d := b.reindex (Fintype.equivFin W).symm
  refine ⟨Matrix.of fun i j => (d j).val i, Matrix.of fun i j => d.repr (c j) i,?_⟩
  ext i j
  have e := congrArg (fun v : V => v.val i) (d.sum_repr (c j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm, c, col, transpose_apply] using e

theorem complementary {B : Matrix I T K} {C : Matrix T I K} (h : B * C = 1)
    (ht : Fintype.card T = Fintype.card I + Fintype.card W) :
    ∃ (D : Matrix T W K) (E : Matrix W T K), D * E = 1 - C * B := by
  apply rankFactor
  have ha := Tapes.Cycle.rankAdd (C * B) (1 - C * B)
  rw [add_sub_cancel,rank_one] at ha
  have hb : B * (1 - C * B) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,Matrix.one_mul,sub_self]
  have hc := rank_add_rank_le_card_of_mul_eq_zero hb
  have hd := rank_mul_le_left B C
  rw [h,rank_one] at hd
  have he := (rank_mul_le_left C B).trans (rank_le_card_width C)
  omega

structure Frame (R I T W : Type) [CommRing R] [Fintype I] [Fintype T] [Fintype W]
    [DecidableEq I] [DecidableEq T] where
  B : Matrix I T R
  C : Matrix T I R
  D : Matrix T W R
  E : Matrix W T R
  unit : B * C = 1
  proj : D * E = 1 - C * B

variable {R S : Type} [CommRing R] [CommRing S]

def bracket (A B : Matrix I I R) := A * B - B * A

namespace Frame
variable (F : Frame R I T W)
def flip : Frame R I T W where
  B := F.Cᵀ
  C := F.Bᵀ
  D := F.Eᵀ
  E := F.Dᵀ
  unit := by rw [← transpose_mul,F.unit,transpose_one]
  proj := by rw [← transpose_mul,F.proj,transpose_sub,transpose_one,transpose_mul]

def extend (f : R →+* S) : Frame S I T W where
  B := F.B.map f
  C := F.C.map f
  D := F.D.map f
  E := F.E.map f
  unit := by rw [← Matrix.map_mul,F.unit]; simp
  proj := by rw [← Matrix.map_mul,F.proj,Matrix.map_sub, Matrix.map_mul] <;> simp [map_sub]

def act (x : T → R) := F.B * diagonal x * F.C
def out (x : T → R) := F.B * diagonal x * F.D
def back (x : T → R) := F.E * diagonal x * F.C

theorem act_flip (x : T → R) : F.flip.act x = (F.act x)ᵀ := by
  simp only [act,flip,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
theorem out_flip (x : T → R) : F.flip.out x = (F.back x)ᵀ := by
  simp only [out,back,flip,transpose_mul,diagonal_transpose,Matrix.mul_assoc]

theorem gap (x : T → R) :
    F.out x * F.E = F.B * diagonal x - F.act x * F.B := by
  unfold out act
  rw [Matrix.mul_assoc _ F.D,F.proj,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]

theorem commute (x y : T → R) :
    bracket (F.act x) (F.act y) = F.out y * F.back x - F.out x * F.back y := by
  have eq (a b : T → R) :
      F.out a * F.back b =
      F.act (fun i => a i * b i) - F.act a * F.act b := by
    unfold back
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,F.gap,Matrix.sub_mul,Matrix.sub_mul]
    unfold act
    rw [Matrix.mul_assoc F.B (diagonal a) (diagonal b),diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  rw [eq,eq,show (fun i => y i * x i) = (fun i => x i * y i) from funext fun _ => mul_comm _ _]
  unfold bracket
  abel

theorem square [DecidableEq W] (h : Fintype.card I = 2 * Fintype.card W)
    {x y : T → R} {A : Matrix I I R}
    (hi : bracket (F.act x) (F.act y) * A = 1) :
    F.back x * A * F.out y = 1 ∧ F.back x * A * F.out x = 0 ∧
    F.back y * A * F.out y = 0 ∧ F.back y * A * F.out x = -1 := by
  have he := Fintype.equivOfCardEq (α:=I) (β:=W ⊕ W) (by simp [h,two_mul])
  have id : (F.out y).fromCols (- F.out x) * ((F.back x).fromRows (F.back y) * A) = 1 := by
    rw [← Matrix.mul_assoc,fromCols_mul_fromRows,Matrix.neg_mul,← sub_eq_add_neg,← F.commute,hi]
  rw [mul_eq_one_comm_of_equiv he,fromRows_mul,fromRows_mul_fromCols,← fromBlocks_one,
    fromBlocks_inj,Matrix.mul_neg,Matrix.mul_neg,neg_eq_zero,neg_eq_iff_eq_neg] at id
  exact id

end Frame
end Tapes.Rect
