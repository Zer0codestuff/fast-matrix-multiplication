module
public import Tapes.Sweep

/-! All graded relations of the individual products evaluate in a single rank-n image. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n d : ℕ} {R : Type} [CommRing R]
namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  (N : Normal O P A B) (f : L →+* R) (t : R)

theorem score_eq (l : Terms n) (g : Ax → L) :
    ∑ x, f (P.a x l) * f (g x) = f (P.score g l) := by
  simp only [Batch.score,map_sum,map_mul,mul_comm]

include N in
theorem mixed (l : Terms n) :
    Four.mix (fun x => f (P.a x l)) ((A.map f).forms t) =
    Four.scale (f (P.score A.q l))
      ⟨1,rx f t P A l, f (P.normed A A.y l), f (P.normed A A.z l)⟩ := by
  have E (g : Ax → L) : f (P.score A.q l) * f (P.normed A g l) = f (P.score g l) := by
    rw [← map_mul,P.scale_prod A g N.regular]
  simp only [Four.mix,Chart.forms,Chart.map_q,Chart.map_r,Chart.map_y,Chart.map_z,
    Four.scale,rx,joinAt,Pi.add_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,
    mul_one,mul_add,mul_left_comm (f (P.a _ _)) t,mul_left_comm (f (P.score _ _)) t,
    sum_add_distrib,← mul_sum,score_eq,E]

theorem col_eq (l : Terms n) :
    N.S.map f *ᵥ (P.b.map f).col l = f ((N.s l)⁻¹) • (N.F.extend f).B.col l := by
  have he : N.S.map f *ᵥ (P.b.map f).col l = (N.S.map f * P.b.map f).col l := rfl
  rw [he,← Matrix.map_mul]
  ext i
  simp only [Frame.extend,N.left,col_apply,Matrix.map_apply,Matrix.mul_diagonal,Pi.smul_apply,
    smul_eq_mul,← map_mul]
  rw [mul_left_comm,inv_mul_cancel₀ (N.sn l),mul_one]

theorem product_row (b : Ax) (l : Terms n) :
    (N.reader f t).run f 0 (rowRel P.cols b l) ∈ (N.F.extend f).zone (rx f t P A) := by
  let G := A.map f
  let D := N.test f t
  let v := (N.F.extend f).B.col l
  have he := (N.F.extend f).tested (rx f t P A) (f ∘ P.normed A A.y) (f ∘ P.normed A A.z)
    (N.Jinv.map f) (size n) (N.test_inv f t) l (G.forms t b)
  have hc (a : Ax) : ((P.cols a).map f).col l = f (P.a a l) • (P.b.map f).col l := by
    ext i
    simp [Batch.cols]
  rw [Reader.run_row]
  simp only [reader,hc,mulVec_smul,N.col_eq]
  have E (x : Ax) :
      f (P.a x l) • f (N.s l)⁻¹ • (D.wedge (G.forms t x) (G.forms t b) *ᵥ v) =
      (f (P.a x l) • D.wedge (G.forms t x) (G.forms t b)) *ᵥ (f (N.s l)⁻¹ • v) := by
    rw [smul_mulVec,mulVec_smul]
  change (∑ x, f (P.a x l) • f (N.s l)⁻¹ • (D.wedge (G.forms t x) (G.forms t b) *ᵥ v)) ∈ _
  simp only [E,← Matrix.sum_mulVec,D.wedge_mix]
  unfold G
  rw [N.mixed f t l,Test.wedge_scale,smul_mulVec,mulVec_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he)

theorem read_bound {v : Raw L (Lane n) d} (h : Rel P.cols v) :
    ∃ c : Fin n → R, vary f t N.U N.W *ᵥ c = (N.reader f t).run f d v := by
  rw [← N.test_out]
  exact (N.reader f t).respects f P.cols ((N.F.extend f).zone (rx f t P A))
    ((N.F.extend f).stable (rx f t P A) (f ∘ P.normed A A.y) (f ∘ P.normed A A.z)
      (N.Jinv.map f) (size n) (N.test_inv f t)) (N.product_row f t) h

theorem orthogonal :
    vary f t N.V N.ZV * N.Jinv.map f * vary f t N.U N.W = 0 := by
  rw [← N.test_back,← N.test_out]
  exact ((N.F.extend f).square (size n) (x:=rx f t P A) (y:=f ∘ P.normed A A.y)
    (N.test_inv f t)).2.1

theorem second_pair :
    vary f t N.V N.ZV * N.Jinv.map f * N.W.map f = 1 := by
  have e : (N.F.extend f).out (f ∘ P.normed A A.y) = N.W.map f := by
    simp only [Frame.extend,W,Frame.out,Matrix.map_mul,diagonal_map (map_zero f),Function.comp_def]
  rw [← N.test_back,← e]
  exact ((N.F.extend f).square (size n) (x:=rx f t P A) (y:=f ∘ P.normed A A.y)
    (N.test_inv f t)).1
end Normal
end Tapes.Rect
