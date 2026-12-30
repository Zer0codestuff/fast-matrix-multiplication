module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Ring

/-! Exact signed crossing on the ordinary four-cycle. -/
@[expose] public section
namespace Tapes.Crossing
open Finset
open scoped Classical
variable {X Y R : Type} [Fintype X] [Fintype Y] [CommRing R]

abbrev Site (X R : Type) := X → X → X → R
abbrev Path (X : Type) := (X × X) × X × X

def weight (A B C D : Site X R) (a b c d : X) (p : Path X) :=
  A a p.1.1 p.1.2 * B b p.1.2 p.2.1 * C c p.2.1 p.2.2 * D d p.2.2 p.1.1

def Cross (X R : Type) [Fintype X] [CommRing R] : Prop :=
  ∃ A B C D : Site X R, ∀ a b c d,
    ∑ p, weight A B C D a b c d p = if a = c ∧ b = d then 1 else 0

def A : Site (Fin 3) ℤ := fun a x y =>
  if ([[1,3],[2,6],[4,5,8]] : List (List ℕ))[a.val]!.contains (3*x.val+y.val) then 1 else 0
def B : Site (Fin 3) ℤ := fun b x y =>
  if ([[1,3],[2,7],[0,5]] : List (List ℕ))[b.val]!.contains (3*x.val+y.val) then 1
  else if b = 2 ∧ x = 2 ∧ y = 2 then -1 else 0
def C : Site (Fin 3) ℤ := fun c x y =>
  if ([[0,7],[0,5],[4]] : List (List ℕ))[c.val]!.contains (3*x.val+y.val) then 1
  else if c = 2 ∧ [2,6].contains (3*x.val+y.val) then -1 else 0
def D : Site (Fin 3) ℤ := fun d x y =>
  if ([[0,8],[4,6],[2,3]] : List (List ℕ))[d.val]!.contains (3*x.val+y.val) then 1
  else if d = 0 ∧ x = 2 ∧ y = 1 then -1 else 0

set_option maxHeartbeats 1500000 in
theorem ternary : Cross (Fin 3) ℤ := by
  refine ⟨A,B,C,D,?_⟩
  suffices H : ∀ a b c d, ∑ p, weight A B C D a b c d p =
      (if a = c ∧ b = d then 1 else 0) by
    intro a b c d
    by_cases h : a = c ∧ b = d <;> simpa only [h,ite_true,ite_false] using H a b c d
  decide +kernel

theorem square : Cross (X × X) ℤ := by
  let A : Site (X × X) ℤ := fun a x y => if x.1 = a.2 ∧ y.1 = a.1 ∧ x.2 = y.2 then 1 else 0
  let B : Site (X × X) ℤ := fun b y z => if y.2 = b.1 ∧ z.2 = b.2 ∧ y.1 = z.1 then 1 else 0
  let C : Site (X × X) ℤ := fun c z w => if z.1 = c.1 ∧ w.1 = c.2 ∧ z.2 = w.2 then 1 else 0
  let D : Site (X × X) ℤ := fun d w x => if w.2 = d.2 ∧ x.2 = d.1 ∧ w.1 = x.1 then 1 else 0
  refine ⟨A,B,C,D,fun a b c d => ?_⟩
  rw [sum_eq_single (((a.2,b.1),(a.1,b.1)),(a.1,b.2),(a.2,b.2))]
  · simp [weight,A,B,C,D,Prod.ext_iff, and_assoc, and_left_comm, and_comm,
      ← ite_and]
  · rintro ⟨⟨⟨x,u⟩,⟨y,v⟩⟩,⟨z,t⟩,⟨w,r⟩⟩ _ ne
    simp [weight,A,B,C,D,← ite_and] at *
    grind
  simp

private def regroup : Path (X × Y) ≃ Path X × Path Y where
  toFun p := ((((p.1.1.1,p.1.2.1),p.2.1.1,p.2.2.1)),((p.1.1.2,p.1.2.2),p.2.1.2,p.2.2.2))
  invFun p := (((p.1.1.1,p.2.1.1),(p.1.1.2,p.2.1.2)),(p.1.2.1,p.2.2.1),(p.1.2.2,p.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem Cross.prod (h : Cross X R) (k : Cross Y R) : Cross (X × Y) R := by
  obtain ⟨a,b,c,d,h⟩ := h
  obtain ⟨e,f,g,l,k⟩ := k
  let pair (u : Site X R) (v : Site Y R) : Site (X × Y) R :=
    fun z x y => u z.1 x.1 y.1 * v z.2 x.2 y.2
  refine ⟨pair a e,pair b f,pair c g,pair d l,fun w x y z => ?_⟩
  trans ∑ p : Path X × Path Y, weight a b c d w.1 x.1 y.1 z.1 p.1 *
    weight e f g l w.2 x.2 y.2 z.2 p.2
  · apply Fintype.sum_equiv regroup
    intro p
    simp only [regroup,Equiv.coe_fn_mk,weight,pair]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul,h,k]
  simp [Prod.ext_iff,← ite_and,and_assoc,and_left_comm,and_comm]

theorem Cross.reindex (h : Cross X R) (e : Y ≃ X) : Cross Y R := by
  obtain ⟨a,b,c,d,H⟩ := h
  let u (f : Site X R) : Site Y R := fun i j k => f (e i) (e j) (e k)
  refine ⟨u a,u b,u c,u d,fun w x y z => ?_⟩
  have E := H (e w) (e x) (e y) (e z)
  simp only [e.injective.eq_iff] at E
  rw [← E]
  exact Fintype.sum_equiv ((e.prodCongr e).prodCongr (e.prodCongr e)) _ _ (fun _ => rfl)

theorem family (R : Type) [CommRing R] (k s : ℕ) : Cross (Fin (3^k * s^2)) R := by
  have Z (n : ℕ) : Cross (Fin (3^n * s^2)) ℤ := by
    induction n with
    | zero => exact (square (X := Fin s)).reindex (Fintype.equivOfCardEq (by simp [pow_two]))
    | succ n ih =>
      apply (ternary.prod ih).reindex
      apply Fintype.equivOfCardEq
      simp only [Fintype.card_fin,Fintype.card_prod,pow_succ]
      ring
  obtain ⟨a,b,c,d,H⟩ := Z k
  let u (f : Site (Fin (3^k * s^2)) ℤ) := fun i j l => (f i j l : R)
  refine ⟨u a,u b,u c,u d,fun w x y z => ?_⟩
  by_cases h : w = y ∧ x = z <;> simpa [weight,u,h] using congrArg (Int.cast : ℤ → R) (H w x y z)

end Tapes.Crossing
