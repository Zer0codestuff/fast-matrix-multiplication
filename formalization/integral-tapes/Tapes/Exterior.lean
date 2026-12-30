module
public import Tapes.Compression

/-! An exterior evaluation that keeps the two images of a saturated commutator separate. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {R : Type} [CommRing R] {T W : Type} [Fintype I] [Fintype T] [Fintype W]
  [DecidableEq I] [DecidableEq T]

structure Four (R : Type) where
  q : R
  r : R
  y : R
  z : R

structure Test (R I : Type) where
  X : Matrix I I R
  Y : Matrix I I R
  Z : Matrix I I R
  M : Matrix I I R

namespace Test
variable (P : Test R I)

def D := P.Z - P.M * P.Y
def A (a : Four R) := a.z • P.X - a.y • (P.M * P.X) - a.r • P.D
def B (a : Four R) := a.q • P.D + a.y • P.M - a.z • (1 : Matrix I I R)
def C (a : Four R) := a.q • (P.M * P.X) - a.r • P.M
def E (a : Four R) := a.r • (1 : Matrix I I R) - a.q • P.X
def wedge (a b : Four R) := b.q • P.A a + b.r • P.B a + b.y • P.C a + b.z • P.E a

theorem alt (a : Four R) : P.wedge a a = 0 := by
  simp only [wedge,A,B,C,E,smul_add,smul_sub,smul_smul,mul_comm]
  abel

theorem skew (a b : Four R) : P.wedge a b = -P.wedge b a := by
  simp only [wedge,A,B,C,E,smul_add,smul_sub,smul_smul,mul_comm]
  abel

theorem C_eq (a : Four R) : P.C a = -(P.M * P.E a) := by
  rw [C,E,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,neg_sub]

theorem relation {a b : Four R} {U : Submodule R (I → R)} {v : I → R} (ha : a.q = 1)
    (hM : ∀ w ∈ U, P.M *ᵥ w ∈ U)
    (hE : P.E a *ᵥ v ∈ U) (hB : P.B a *ᵥ v ∈ U) :
    P.wedge a b *ᵥ v ∈ U := by
  have hC : P.C a *ᵥ v ∈ U := by
    rw [P.C_eq, neg_mulVec,← mulVec_mulVec]
    exact U.neg_mem (hM _ hE)
  have hA : P.A a *ᵥ v ∈ U := by
    have e := congrArg (fun m : Matrix I I R => m *ᵥ v) (P.alt a)
    simp only [wedge,ha,one_smul,add_mulVec,smul_mulVec,zero_mulVec] at e
    rw [add_assoc,add_assoc] at e
    rw [eq_neg_of_add_eq_zero_left e]
    exact U.neg_mem (U.add_mem (U.smul_mem _ hB) (U.add_mem (U.smul_mem _ hC) (U.smul_mem _ hE)))
  simp only [wedge,add_mulVec,smul_mulVec]
  exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ hA) (U.smul_mem _ hB)) (U.smul_mem _ hC))
    (U.smul_mem _ hE)
end Test

namespace Frame
variable (F : Frame R I T W) (x y z : T → R) (J : Matrix I I R)

def probe : Test R I := ⟨F.act x,F.act y,F.act z,bracket (F.act x) (F.act z) * J⟩
def zone := (F.out x).mulVecLin.range

variable [DecidableEq W]
variable (h : Fintype.card I = 2 * Fintype.card W)
  (hi : bracket (F.act x) (F.act y) * J = 1)
include h hi

theorem endo :
    (F.probe x y z J).M * F.out x = F.out x * (-(F.back z * J * F.out x)) := by
  simp only [probe]
  rw [F.commute,Matrix.sub_mul,Matrix.sub_mul, Matrix.mul_assoc (F.out z),
    Matrix.mul_assoc (F.out z),
    (F.square h hi).2.1,Matrix.mul_zero,zero_sub,Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

theorem outer :
    (F.probe x y z J).M * F.out y =
    F.out z - F.out x * (F.back z * J * F.out y) := by
  simp only [probe]
  rw [F.commute,Matrix.sub_mul,Matrix.sub_mul, Matrix.mul_assoc (F.out z),
    Matrix.mul_assoc (F.out z),
    (F.square h hi).1, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem stable (v : I → R) (hv : v ∈ F.zone x) :
    (F.probe x y z J).M *ᵥ v ∈ F.zone x := by
  obtain ⟨w,rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec,F.endo x y z J h hi,← mulVec_mulVec]
  exact ⟨_,rfl⟩

omit h hi [DecidableEq W] in
theorem defect (t : T) : F.out x *ᵥ F.E.col t = x t • F.B.col t - F.act x *ᵥ F.B.col t := by
  have e := congrArg (fun M : Matrix I T R => M.col t) (F.gap x)
  rw [col_sub,Pi.sub_apply] at e
  have c : (F.B * diagonal x).col t = x t • F.B.col t := by
    ext i
    rw [col_apply,mul_diagonal,Pi.smul_apply,smul_eq_mul,col_apply,mul_comm]
  rw [c] at e
  exact e

theorem tested (t : T) (b : Four R) :
    (F.probe x y z J).wedge ⟨1,x t,y t,z t⟩ b *ᵥ F.B.col t ∈ F.zone x := by
  apply Test.relation _ rfl (F.stable x y z J h hi)
  · refine ⟨F.E.col t,?_⟩
    rw [mulVecLin_apply, F.defect]
    simp only [probe,Test.E,one_smul,sub_mulVec,smul_mulVec,one_mulVec]
  let M := (F.probe x y z J).M
  have e : (F.probe x y z J).B ⟨1,x t,y t,z t⟩ *ᵥ F.B.col t =
      M *ᵥ (F.out y *ᵥ F.E.col t) - F.out z *ᵥ F.E.col t := by
    rw [F.defect,F.defect]
    simp only [Test.B,one_smul,Test.D,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec, mulVec_sub,mulVec_smul,M,probe]
    abel
  rw [e,mulVec_mulVec,show M = _ from rfl, F.outer x y z J h hi,sub_mulVec,← mulVec_mulVec,
    sub_right_comm,sub_self,zero_sub]
  exact Submodule.neg_mem _ ⟨_,rfl⟩

end Frame
end Tapes.Rect
