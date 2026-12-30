module
public import Tapes.Normalization

/-! Exterior and tail relations after evaluating at a moving plane section. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {R : Type} [CommRing R] [Fintype I] [DecidableEq I]

namespace Four
def scale (c : R) (a : Four R) : Four R := ⟨c*a.q,c*a.r,c*a.y,c*a.z⟩
def mix (u : Ax → R) (f : Ax → Four R) : Four R :=
  ⟨∑ x, u x * (f x).q,∑ x, u x * (f x).r,∑ x, u x * (f x).y,∑ x, u x * (f x).z⟩
end Four

namespace Test
variable (P : Test R I)
theorem wedge_mix (u : Ax → R) (f : Ax → Four R) (a : Four R) :
    ∑ x, u x • P.wedge (f x) a = P.wedge (Four.mix u f) a := by
  simp only [wedge,A,B,C,E,Four.mix,sum_smul,smul_add,smul_sub,Finset.smul_sum,
    smul_smul,sum_add_distrib,sum_sub_distrib,mul_left_comm]
theorem wedge_scale (c : R) (a b : Four R) :
    P.wedge (Four.scale c a) b = c • P.wedge a b := by
  simp only [wedge,A,B,C,E,Four.scale,smul_add,smul_sub,smul_smul,
    mul_left_comm,mul_comm]

def tail (G : Chart R) (t : R) (x : Ax) : Matrix I I R :=
  G.line t x • (1 : Matrix I I R) + G.slope x • P.M

theorem tail_comm (G : Chart R) (t : R) (x y : Ax) :
    P.tail G t x * P.tail G t y = P.tail G t y * P.tail G t x := by
  simp only [tail,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_one,smul_add,smul_smul,mul_comm]
  abel

theorem point (G : Chart R) (t : R) (b : Four R) :
    ∑ x, P.tail G t x * P.wedge (G.forms t x) b = 0 := by
  have H (i j : Bit) : ∑ x, G.dual i j x • P.wedge (G.forms t x) b =
      P.wedge (Four.mk
        ((if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) +
         (if i = 1 then 1 else 0) * (if j = 1 then 1 else 0))
        ((if i = 1 then 1 else 0) * (if j = 0 then 1 else 0) +
         t * ((if i = 0 then 1 else 0) * (if j = 1 then 1 else 0)))
        ((if i = 0 then 1 else 0) * (if j = 1 then 1 else 0))
        ((if i = 1 then 1 else 0) * (if j = 1 then 1 else 0))) b := by
    rw [P.wedge_mix]
    simp only [Four.mix,Chart.forms,Chart.q,Chart.r,Chart.y,Chart.z,mul_add,
      mul_left_comm (G.dual _ _ _) t,sum_add_distrib,← mul_sum,G.duality]
  have F (x : Ax) :
      P.tail G t x * P.wedge (G.forms t x) b =
        (G.dual 0 1 x • P.wedge (G.forms t x) b - t • (G.dual 1 0 x • P.wedge (G.forms t x) b))
        + P.M * (G.dual 1 1 x • P.wedge (G.forms t x) b -
          G.dual 0 0 x • P.wedge (G.forms t x) b) := by
    simp only [tail,Chart.line,Chart.slope,sub_smul,Matrix.add_mul,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,Matrix.mul_sub,Matrix.mul_smul]
  simp only [F,sum_add_distrib,← Matrix.mul_sum,sum_sub_distrib,← Finset.smul_sum,H]
  simp [wedge,A,B,C,E,Matrix.mul_sub,Matrix.mul_add,smul_add,smul_sub,
    smul_neg,smul_smul,mul_comm]
  abel

theorem annihilate {f : Ax → Four R} {V : Ax → Matrix I I R}
    (unit : ∑ x, (f x).q • V x = 1) (hx : ∑ x, (f x).r • V x = P.X)
    (hy : ∑ x, (f x).y • V x = P.Y) (hz : ∑ x, (f x).z • V x = P.Z)
    (eq : P.M * bracket P.X P.Y = bracket P.X P.Z) (b : Four R) :
    ∑ x, P.wedge (f x) b * V x = 0 := by
  have hA : ∑ x, P.A (f x) * V x = 0 := by
    calc
      _ = P.X * (∑ x, (f x).z • V x) - P.M * P.X * (∑ x, (f x).y • V x)
          - P.D * (∑ x, (f x).r • V x) := by
        simp only [A,Matrix.sub_mul,Matrix.smul_mul,sum_sub_distrib,Matrix.mul_sum,Matrix.mul_smul]
      _ = 0 := by
        rw [hz,hy,hx,D,Matrix.sub_mul]
        rw [bracket,bracket,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc] at eq
        linear_combination (norm := abel) -eq
  have hB : ∑ x, P.B (f x) * V x = 0 := by
    calc
      _ = P.D * (∑ x, (f x).q • V x) + P.M * (∑ x, (f x).y • V x)
          - (∑ x, (f x).z • V x) := by
        simp only [B,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,sum_sub_distrib,
          sum_add_distrib,Matrix.mul_sum,Matrix.mul_smul]
      _ = 0 := by rw [unit,hy,hz,D,Matrix.mul_one,sub_add_cancel,sub_self]
  have hE : ∑ x, P.E (f x) * V x = 0 := by
    calc
      _ = (∑ x, (f x).r • V x) - P.X * (∑ x, (f x).q • V x) := by
        simp only [E,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sum_sub_distrib,Matrix.mul_sum,
          Matrix.mul_smul]
      _ = 0 := by rw [hx,unit,Matrix.mul_one,sub_self]
  have hC : ∑ x, P.C (f x) * V x = 0 := by
    simp only [P.C_eq,Matrix.neg_mul,Matrix.mul_assoc,Finset.sum_neg_distrib,
      ← Matrix.mul_sum,hE,Matrix.mul_zero,neg_zero]
  simp only [wedge,Matrix.add_mul,Matrix.smul_mul,sum_add_distrib,← Finset.smul_sum,
    hA,hB,hC,hE,smul_zero,add_zero]
end Test
end Tapes.Rect
