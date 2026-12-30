module
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A returned tensor for opposite demands on a four-cycle. -/
@[expose] public section
noncomputable section
namespace Tapes.Return
open Finset
open scoped Classical
variable {X R : Type} [Fintype X] [CommRing R]

abbrev Tag (X : Type) := X ⊕ X
abbrev Port (X : Type) := X × Option X

def ac : Tag X → Option X
  | .inl h => some h
  | .inr _ => none

def bd : Tag X → Option X
  | .inl _ => none
  | .inr h => some h

def delta (R : Type) [CommRing R] {Y : Type} (x y : Y) : R := if x = y then 1 else 0

def catalyst (R : Type) [CommRing R] (a b c d : Option X) : R :=
  ∑ t : Tag X, delta R a (ac t) * delta R b (bd t) * delta R c (ac t) * delta R d (bd t)

/-- The old tag either supplies a physical label and enforces equality of
the two incident wires, or receives the second outgoing label. -/
def site (R : Type) [CommRing R] (x y : X) (p : Port X) : Option X → R
  | some h => delta R x y * delta R p (h,none)
  | none => delta R p (x,some y)

def routed (R : Type) [CommRing R] (a b c d : Port X) (t : Tag X) :=
  ∑ u : X, ∑ v : X, ∑ w : X, ∑ z : X,
    site R z u a (ac t) * site R u v b (bd t) *
    site R w v c (ac t) * site R z w d (bd t)

theorem exchange (R : Type) [CommRing R] (a b c d : Port X) :
    ∑ t : Tag X, routed R a b c d t =
      delta R a.1 c.1 * delta R b.1 d.1 * catalyst R a.2 b.2 c.2 d.2 := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  obtain ⟨k,c⟩ := c
  obtain ⟨l,d⟩ := d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [routed,site,ac,bd,catalyst,Fintype.sum_sum_type,delta,Prod.ext_iff,
      mul_ite,ite_and] <;> grind

section
variable {K : Type} [Field K]

theorem minor (K : Type) [Field K] (i j : Tag X) :
    catalyst K (ac i) (bd i) (ac j) (bd j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [catalyst,Fintype.sum_sum_type,ac,bd,delta,mul_ite]

def hasRankAtMost (X K : Type) [Fintype X] [Field K] (r : ℕ) :=
  ∃ A B C D : Fin r → Option X → K, ∀ a b c d,
    catalyst K a b c d = ∑ t, A t a * B t b * C t c * D t d

theorem rankLower (K : Type) [Field K] {r : ℕ} (h : hasRankAtMost X K r) :
    2 * Fintype.card X ≤ r := by
  obtain ⟨A,B,C,D,h⟩ := h
  let L : Matrix (Tag X) (Fin r) K := Matrix.of fun i t => A t (ac i) * B t (bd i)
  let M : Matrix (Fin r) (Tag X) K := Matrix.of fun t j => C t (ac j) * D t (bd j)
  have E : L * M = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← minor K i j,h]
    simp [L,M,mul_assoc]
  have bound := Matrix.rank_mul_le_left L M
  rw [E,Matrix.rank_one] at bound
  simpa [Tag,two_mul] using bound.trans (Matrix.rank_le_card_width L)

theorem rankUpper (X K : Type) [Fintype X] [Field K] :
    hasRankAtMost X K (2 * Fintype.card X) := by
  let e : Fin (2 * Fintype.card X) ≃ Tag X := Fintype.equivOfCardEq (by simp [Tag,two_mul])
  let A := fun t x => delta K x (ac (e t))
  let B := fun t x => delta K x (bd (e t))
  refine ⟨A,B,A,B,fun a b c d => ?_⟩
  exact (Equiv.sum_comp e (fun t =>
    delta K a (ac t) * delta K b (bd t) * delta K c (ac t) * delta K d (bd t))).symm

end
theorem binary (K : Type) [Field K] :
    IsLeast {r | hasRankAtMost (Fin 2) K r} 4 ∧
    ∀ a b c d : Port (Fin 2), ∑ t : Tag (Fin 2), routed K a b c d t =
      delta K a.1 c.1 * delta K b.1 d.1 * catalyst K a.2 b.2 c.2 d.2 := by
  refine ⟨⟨?_,?_⟩,exchange K⟩
  · simpa using rankUpper (Fin 2) K
  intro r hr
  simpa using rankLower K (X := Fin 2) (r := r) hr

end Tapes.Return
