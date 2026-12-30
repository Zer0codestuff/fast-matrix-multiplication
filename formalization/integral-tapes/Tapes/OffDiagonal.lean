module
public import Tapes.Transfer

/-! Normalize the two off-diagonal blocks together and reduce the exact commuting squares. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Shape
variable {n d : ℕ} {P : Batch L n} {D : Shape n}
  {T : Table O P D 2} {U : Table O P D 3} {V : Table O P D 4}

abbrev Side (K : Type) (D : Shape n) (d : ℕ) := Ax → D.Main d → Extra (d+1) → K
abbrev Joint (D : Shape n) :=
  (Ax × D.Main 2 × Extra 3) ⊕ (Ax × D.Main 3 × Extra 4)

def slide (x : Ax) (a : Extra 3 → K) : Extra 4 → K :=
  send (fun j => pin (nextBox (p:=3) (q:=0) x j)) a

def along (x : Ax) (i : D.Main d) : D.Main (d+1) := (i.1,nextBox x i.2)

namespace Transfer
variable {T' : Table O P D d} {U' : Table O P D (d+1)}
def block (A : Transfer T' U') : Side L D d := fun x i v => A.M x (.inl i) (.inr v)
def ratio (A : Transfer T' U') (c : L) (a : Side (Red O) D d) : Prop :=
  ∀ x i, Links O (fun v => A.block x i v / c) (a x i)

theorem ratio.chosen {A : Transfer T' U'} {c : L} {a : Side (Red O) D d}
    (h : A.ratio c a) {x : Ax} {u : Box (d+3) d} (l : ↥D.good)
    (he : Rows.Chosen u.1.val u.2.val x) :
    a x (l,u) = 0 := by
  apply (h x (l,u)).unique
  intro v
  simp only [block,A.chosen x l u he,advance,pin_at,reduceCtorEq,ite_false,zero_div]
  exact Falls.zero

variable (A : Transfer T U) (B : Transfer U V)
def joint : Joint D → L
  | .inl (x,i,v) => A.block x i v
  | .inr (x,i,v) => B.block x i v

theorem leading :
    ∃ (c : L) (e : Side (Red O) D 2) (f : Side (Red O) D 3),
      A.ratio c e ∧ B.ratio c f ∧ (e ≠ 0 ∨ f ≠ 0) := by
  obtain ⟨i,x,v,h⟩ := A.forced
  have hn : A.joint B ≠ 0 := fun he => h (congrFun he (.inl (x,i,v)))
  obtain ⟨k,w,_,hw,hk⟩ := Falls.normalize O _ hn
  let e : Side (Red O) D 2 := fun x i v => w (.inl (x,i,v))
  let f : Side (Red O) D 3 := fun x i v => w (.inr (x,i,v))
  refine ⟨A.joint B k,e,f,fun x i v => hk (.inl (x,i,v)),fun x i v => hk (.inr (x,i,v)),?_⟩
  rcases k with ⟨x,i,v⟩|⟨x,i,v⟩
  · left; intro he
    change e x i v = 1 at hw
    rw [he] at hw
    exact zero_ne_one hw
  right; intro hf
  change f x i v = 1 at hw
  rw [hf] at hw
  exact zero_ne_one hw

variable {A B} {c : L} {e : Side (Red O) D 2} {f : Side (Red O) D 3}

theorem mixed (ha : A.ratio c e) (hb : B.ratio c f) (x y : Ax) (u : D.Main 2) :
    Links O (fun v => send (B.M x) (A.M y (.inl u)) (.inr v) / c)
      (f x (along y u) + slide x (e y u)) := by
  have hu : Links O (fun i => A.M y (.inl u) (.inl i)) (pin (along y u)) := by
    intro i
    have H := A.reduces y (.inl u) (.inl i)
    simp only [advance,pin_at,Sum.inl.injEq] at H
    simpa only [pin_at,along] using H
  have hv (j : Extra 3) : Links O (fun v => B.M x (.inr j) (.inr v))
      (pin (nextBox (p:=3) (q:=0) x j)) := by
    intro v
    have H := B.reduces x (.inr j) (.inr v)
    simp only [advance,pin_at,Sum.inr.injEq] at H
    rw [pin_at]
    exact H
  have H := (hu.send (hb x)).add ((ha y u).send hv)
  rw [send_pin] at H
  unfold slide
  convert H using 1
  ext v
  simp only [block,send_apply,Fintype.sum_sum_type,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_div,div_mul_eq_mul_div,← mul_div_assoc]
  simp only [div_eq_mul_inv,sum_mul]

theorem reduced_square (ha : A.ratio c e) (hb : B.ratio c f) (x y : Ax) (u : D.Main 2) :
    f x (along y u) + slide x (e y u) = f y (along x u) + slide y (e x u) := by
  have H := mixed ha hb x y u
  rw [A.square B x y] at H
  exact H.unique (mixed ha hb y x u)
end Transfer
end Tapes.Rect
