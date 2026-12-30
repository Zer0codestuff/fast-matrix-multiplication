module
public import Tapes.Bands

/-! Complementary minors of the two polynomial pencils. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Part (s : Finset (Fin n)) := Bit × ↥s
abbrev OrderOn (s : Finset (Fin n)) := Fin n ≃ Part s

def orderOn {s : Finset (Fin n)} (hs : 2*s.card = n) : OrderOn s :=
  Fintype.equivOfCardEq (by simp [Part,Bit,hs])

variable {s r : Finset (Fin n)}
def loc (x : Part s) : Lane n := (x.1,x.2.val)
theorem loc_inj : Function.Injective (loc (s:=s)) := by
  rintro ⟨i,h⟩ ⟨j,l⟩ he
  simp [loc] at he
  exact Prod.ext he.1 he.2

def window (R : Type) [CommRing R] (e : OrderOn s) : Matrix (Lane n) (Fin n) R :=
  Matrix.of fun i j => if i = loc (e j) then 1 else 0
theorem window_map (f : R →+* S) (e : OrderOn s) :
    (window R e).map f = window S e := by
  ext i j; simp [window,apply_ite f]

theorem window_pair (e : OrderOn s) (f : OrderOn r) (i j : Fin n) :
    ((window R e)ᵀ * window R f) i j = if loc (e i) = loc (f j) then 1 else 0 := by
  simp [window,Matrix.mul_apply,Function.swap,eq_comm]

theorem window_id (e : OrderOn s) : (window R e)ᵀ * window R e = 1 := by
  ext i j; simp only [window_pair,loc_inj.eq_iff,e.injective.eq_iff,Matrix.one_apply]

theorem window_zero (e : OrderOn s) (f : OrderOn r) (h : Disjoint s r) :
    (window R e)ᵀ * window R f = 0 := by
  ext i j
  rw [window_pair,Matrix.zero_apply,ite_eq_right]
  intro he
  have E : (e i).2.val = (f j).2.val := congrArg Prod.snd he
  exact disjoint_left.mp h (e i).2.property (E.symm ▸ (f j).2.property)

theorem window_full (e : OrderOn s) (f : OrderOn r) (h : Disjoint s r) :
    (window R e).fromCols (window R f) * ((window R e)ᵀ.fromRows (window R f)ᵀ) = 1 := by
  rw [mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [Lane,Bit,two_mul])),
    fromRows_mul_fromCols,window_id,window_id,window_zero e f h,window_zero f e h.symm,
    fromBlocks_one]

theorem complementary_dvd (e : OrderOn s) (f : OrderOn r) (h : Disjoint s r)
    (X : Matrix (Lane n) (Fin n) R) (Y Z : Matrix (Fin n) (Lane n) R)
    (hy : Y * X = 1) (hz : Z * X = 0) :
    ((window R e)ᵀ * X).det ∣ (Z * window R f).det := by
  let A := window R e
  let D := window R f
  have eq : ((Y.fromRows Z * A.fromCols D) * ((Aᵀ.fromRows Dᵀ) * X.fromCols D)).det =
      (Z * D).det := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (Y.fromRows Z),window_full e f h,Matrix.mul_one,
      fromRows_mul_fromCols,hy,hz,det_fromBlocks_zero₂₁,det_one,one_mul]
  rw [det_mul,fromRows_mul_fromCols Aᵀ,window_zero e f h,window_id,det_fromBlocks_zero₁₂,
    det_one,mul_one] at eq
  exact ⟨_,eq.symm.trans (mul_comm _ _)⟩

namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)} (N : Normal O P A B)
  (φ : L →+* R) (t : R)

theorem shared_minor (e : OrderOn s) (f : OrderOn r) (h : Disjoint s r) :
    ((window R e)ᵀ * vary φ t N.U N.W).det ∣
    (((window R f)ᵀ * (N.Jinvᵀ * swapper L n).map φ) *
      vary φ t N.opposite.U N.opposite.W).det := by
  let Y := - ((N.F.extend φ).back (φ ∘ P.normed A A.y) * N.Jinv.map φ)
  have hy : Y * vary φ t N.U N.W = 1 := by
    rw [show Y = _ from rfl,Matrix.neg_mul,← N.test_out,
      ((N.F.extend φ).square (size n) (N.test_inv φ t)).2.2.2,neg_neg]
  have hv : vary φ t N.opposite.U N.opposite.W =
      (swapper L n).map φ * (vary φ t N.V N.ZV)ᵀ := by
    rw [N.oppositeU,N.oppositeW]
    simp only [vary,Matrix.map_mul,transpose_map,transpose_add,transpose_smul,
      Matrix.mul_add,Matrix.mul_smul]
  rw [hv,Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc ((N.Jinvᵀ).map φ),← Matrix.mul_assoc ((swapper L n).map φ),
    ← Matrix.map_mul,swapper_sq]
  simp only [show (1 : Panel L n).map φ = 1 by simp,Matrix.one_mul,transpose_map,
      ← transpose_mul,det_transpose]
  exact complementary_dvd e f h _ Y _ hy (N.orthogonal φ t)

end Normal
end Tapes.Rect
