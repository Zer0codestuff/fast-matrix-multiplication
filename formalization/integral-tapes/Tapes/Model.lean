module
public import Tapes.ReadZero

/-! Specialization of the entire moving plane, including its polynomial parameter. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {R : Type} [CommRing R] {n d : ℕ}

def rootMat (t : R) : PairMat R := !![0,t;1,0]
def smallTest (t : R) : Test R Bit :=
  ⟨rootMat t,block 0 1,block 1 1,rootMat t⟩
def bigTest (n : ℕ) (t : R) : Test R (Lane n) :=
  ⟨tile n (rootMat t),tile n (block 0 1),tile n (block 1 1),tile n (rootMat t)⟩
def model (n : ℕ) (G : Chart R) (t : R) : Reader R (Lane n) :=
  ⟨G,t,bigTest n t,tile n G.u⟩

theorem root_sum (t : R) : block 1 0 + t • block 0 1 = rootMat t := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> simp [rootMat,block]
theorem root_bracket (t : R) : bracket (rootMat t) (block 1 1) * hyper R = rootMat t := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [bracket,rootMat,block,hyper,Matrix.mul_apply,Fin.sum_univ_two,vecHead,vecTail]

theorem ring_smul (g : R →+* L) (x : R) (M : Matrix I J R) :
    (x • M).map g = g x • M.map g := by ext; simp
theorem ring_sub (g : R →+* L) (M N : Matrix I J R) :
    (M-N).map g = M.map g - N.map g := by ext; simp
theorem ring_add (g : R →+* L) (M N : Matrix I J R) :
    (M+N).map g = M.map g + N.map g := by ext; simp
theorem ring_comp (f : L →+* R) (g : R →+* L) (e : ∀ a, g (f a) = a) (M : Matrix I J L) :
    (M.map f).map g = M := by ext; simp only [Matrix.map_apply,e]
theorem ring_vec [Fintype J] (g : R →+* L) (M : Matrix I J R) (v : J → R) :
    g ∘ (M *ᵥ v) = M.map g *ᵥ (g ∘ v) := by
  ext i; simp [mulVec,dotProduct,map_sum]
theorem ring_vary (f : L →+* R) (g : R →+* L) (e : ∀ a, g (f a) = a)
    (t : R) (M N : Matrix I J L) :
    (vary f t M N).map g = M + g t • N := by
  rw [vary,ring_add,ring_smul,ring_comp _ _ e,ring_comp _ _ e]

structure FourDrops (O : ValuationSubring L) (g : R →+* L) (a : Four R) (b : Four (Red O)) : Prop where
  q : Falls O (g a.q) b.q
  r : Falls O (g a.r) b.r
  y : Falls O (g a.y) b.y
  z : Falls O (g a.z) b.z

structure TestDrops (O : ValuationSubring L) (g : R →+* L) (T : Test R I) (U : Test (Red O) I) : Prop where
  X : Drops O (T.X.map g) U.X
  Y : Drops O (T.Y.map g) U.Y
  Z : Drops O (T.Z.map g) U.Z
  M : Drops O (T.M.map g) U.M

theorem TestDrops.wedge [Fintype I] [DecidableEq I] {g : R →+* L}
    {T : Test R I} {U : Test (Red O) I} {a b : Four R} {a' b' : Four (Red O)}
    (e : TestDrops O g T U) (ha : FourDrops O g a a') (hb : FourDrops O g b b') :
    Drops O ((T.wedge a b).map g) (U.wedge a' b') := by
  simp only [Test.wedge,Test.A,Test.B,Test.C,Test.D,Test.E,ring_smul,ring_sub,ring_add,
    Matrix.map_mul,Matrix.map_one _ (map_zero g) (map_one g)]
  have m := e.M.mul e.X
  have p := e.Z.sub (e.M.mul e.Y)
  have i : Drops O (1 : Matrix I I L) 1 := Drops.one
  exact (((((e.X.smul ha.z).sub (m.smul ha.y)).sub (p.smul ha.r)).smul hb.q).add
    ((((p.smul ha.q).add (e.M.smul ha.y)).sub (i.smul ha.z)).smul hb.r) |>.add
      (((m.smul ha.q).sub (e.M.smul ha.r)).smul hb.y)).add
        (((i.smul ha.r).sub (e.X.smul ha.q)).smul hb.z)

namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  (N : Normal O P A B) (f : L →+* R) (g : R →+* L) (e : ∀ a, g (f a) = a)
  {t : R} {s : Red O} (h : Falls O (g t) s)
include e h

theorem test_drops : TestDrops O g (N.test f t) (bigTest n s) := by
  have hx : Drops O ((N.test f t).X.map g) (tile n (rootMat s)) := by
    rw [testX,ring_vary _ _ e,← root_sum,← tile_add,← tile_smul]
    exact N.dropsX.add (N.dropsY.smul h)
  have hz : Drops O ((N.test f t).Z.map g) (tile n (block 1 1)) := by
    rw [testZ,ring_comp _ _ e]
    exact N.dropsZ
  refine ⟨hx,?_,hz,?_⟩
  · rw [testY,ring_comp _ _ e]
    exact N.dropsY
  have H := (hx.bracket hz).mul N.inverse.2.2
  simp only [bracket,tile_mul,tile_sub] at H
  simp only [testM,bracket,Matrix.map_mul,ring_sub,ring_comp _ _ e]
  change Drops O _ (tile n (rootMat s))
  conv_rhs => rw [← root_bracket s]
  exact H

include N in
theorem form_drops (a : Ax) : FourDrops O g ((A.map f).forms t a) (B.forms s a) := by
  constructor <;> simp only [Chart.forms,Chart.map_q,Chart.map_r,Chart.map_y,Chart.map_z,
    map_add,map_mul,e]
  · exact N.reduces.q a
  · exact (N.reduces.base 1 0 a).add (h.mul (N.reduces.base 0 1 a))
  · exact N.reduces.base 0 1 a
  exact N.reduces.base 1 1 a

theorem tail_drops (x : Ax) :
    Drops O (((N.test f t).tail (A.map f) t x).map g) ((bigTest n s).tail B s x) := by
  have hd (i j : Bit) : g ((A.map f).dual i j x) = A.dual i j x := by
    simp only [Chart.dual,Chart.map, Matrix.map_apply,map_mul,e]
  simp only [Test.tail,ring_add,ring_smul,Matrix.map_one _ (map_zero g) (map_one g),Chart.line,
    Chart.slope,map_sub,map_mul,hd]
  exact (Drops.one.smul ((N.reduces.dual 0 1 x).sub (h.mul (N.reduces.dual 1 0 x)))).add
    ((N.test_drops f g e h).M.smul ((N.reduces.dual 1 1 x).sub (N.reduces.dual 0 0 x)))

theorem glyph_drops (w : Word (Lane n) d) :
    Links O (g ∘ (N.reader f t).glyph w) ((model n B s).glyph w) := by
  induction d with
  | zero =>
    simp only [Reader.glyph,reader,model,ring_vec]
    have k : Drops O ((N.S.map f).map g) (tile n B.u) := by
      rw [ring_comp _ _ e]; exact N.ss
    exact ((N.test_drops f g e h).wedge (N.form_drops f g e h _)
      (N.form_drops f g e h _)).mulVec (k.col _)
  | succ k ih =>
    rw [Reader.glyph,Reader.glyph,ring_vec]
    exact (N.tail_drops f g e h _).mulVec (ih _)

theorem run_drops {x : Raw L (Lane n) d} {y : Raw (Red O) (Lane n) d} (a : Links O x y) :
    Links O (g ∘ (N.reader f t).run f d x) ((model n B s).run (RingHom.id _) d y) := by
  intro i
  simp only [Reader.run,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,map_sum,map_mul,e,RingHom.id_apply]
  exact Falls.sum _ fun w _ => (a w).mul (N.glyph_drops f g e h w i)

end Normal
end Tapes.Rect
