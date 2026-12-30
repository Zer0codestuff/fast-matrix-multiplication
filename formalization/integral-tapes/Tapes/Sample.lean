module
public import Tapes.Graded

/-! A three-column specialization at each width index, valid also in characteristic two. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

theorem bits (i : Bit) : i = 0 ∨ i = 1 := by revert i; decide

namespace Sample
open Module
variable {n d : ℕ}

abbrev a : Ax := (0,0)
abbrev b : Ax := (0,1)
abbrev c : Ax := (1,0)
abbrev e : Ax := (1,1)

def letter (s : Fin 3) : Ax := if s = 0 then a else if s = 1 then b else c
def scale (K : Type) [Field K] (s : Fin 3) (i : Bit) : K :=
  if s = 0 then (if i = 1 then 1 else 0)
  else if s = 1 then (if i = 0 then 1 else 0)
  else (if i = 0 then 1 else -1)

def packet (K : Type) [Field K] (n : ℕ) : Slices K (Lane n) (Fin 3 × Fin n) :=
  fun x => Matrix.of fun i t =>
    if x = letter t.1 ∧ i.2 = t.2 then scale K t.1 i.1 else 0

local notation "G" => packet K n
local notation "s" => seed (packet K n)
local notation "m" => up (packet K n)

variable (K) (h : Fin n)
theorem pair (x : Ax) (l : Fin 3) :
    scale K l 0 • s (letter l) x (0,h) + scale K l 1 • s (letter l) x (1,h) = 0 := by
  have H := seed_row G x (l,h)
  simp only [packet,Matrix.of_apply,Fintype.sum_prod_type (α₁:=Bit) (α₂:=Fin n),Fin.sum_univ_two,
    ite_and,ite_smul,zero_smul] at H
  simpa only [packet,sum_ite_irrel,sum_ite_eq',mem_univ,ite_true,sum_add_distrib,sum_const_zero] using H

theorem killA (x : Ax) : s a x (1,h) = 0 := by
  simpa [scale,letter] using pair K h x 0
theorem killB (x : Ax) : s b x (0,h) = 0 := by
  simpa [scale,letter] using pair K h x 1
theorem sameC (x : Ax) : s c x (1,h) = s c x (0,h) := by
  have H := pair K h x 2
  simp [scale,letter,← sub_eq_add_neg] at H
  exact (sub_eq_zero.mp H).symm

def p := s a e (0,h)
def q := s b e (1,h)
def r := s c e (0,h)

theorem ab0 (i : Bit) : s a b (i,h) = 0 := by
  rcases bits i with rfl|rfl
  · rw [seed_skew,killB,neg_zero]
  · exact killA K h b
theorem ac0 (i : Bit) : s a c (i,h) = 0 := by
  rcases bits i with rfl|rfl
  · rw [seed_skew,← sameC,seed_skew,killA,neg_zero,neg_zero]
  · exact killA K h c
theorem bc0 (i : Bit) : s b c (i,h) = 0 := by
  rcases bits i with rfl|rfl
  · exact killB K h c
  · rw [seed_skew,sameC,seed_skew,killB,neg_zero,neg_zero]

theorem casesAx (x : Ax) : x = a ∨ x = b ∨ x = c ∨ x = e := by
  rcases x with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem special (S : Submodule K (Piece G 0)) (hp : ∀ l, p K l ∈ S)
    (hq : ∀ l, q K l ∈ S) (hr : ∀ l, r K l ∈ S) (v : Piece G 0) : v ∈ S := by
  apply seeded G S _ v
  rintro x y ⟨i,l⟩
  have ae : s a e (i,l) ∈ S := by
    rcases bits i with rfl|rfl
    · exact hp l
    · rw [killA]; exact S.zero_mem
  have be : s b e (i,l) ∈ S := by
    rcases bits i with rfl|rfl
    · rw [killB]; exact S.zero_mem
    · exact hq l
  have ce : s c e (i,l) ∈ S := by
    rcases bits i with rfl|rfl
    · exact hr l
    · rw [sameC]; exact hr l
  have ca := seed_skew G c a (i,l)
  have cb := seed_skew G c b (i,l)
  have ba := seed_skew G b a (i,l)
  have ea := seed_skew G e a (i,l)
  have eb := seed_skew G e b (i,l)
  have ec := seed_skew G e c (i,l)
  rcases casesAx x with rfl|rfl|rfl|rfl <;> rcases casesAx y with rfl|rfl|rfl|rfl <;>
    simp only [seed_alt,ca,cb,ba,ea,eb,ec,ab0,bc0,ac0,neg_zero,S.zero_mem,S.neg_mem_iff,ae,be,ce]

theorem point (x : Ax) (i : Bit) : m a (s a x (i,h)) + m b (s b x (i,h)) +
    (m c (s c x (i,h)) + m e (s e x (i,h))) = 0 := by
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two] using seed_point G x (i,h)

theorem ep : m e (p K h) = 0 := by
  have H := point K h a 0
  rw [seed_alt,seed_skew _ b,ab0,seed_skew _ c,ac0,seed_skew _ e] at H
  simpa [p] using H
theorem eq' : m e (q K h) = 0 := by
  have H := point K h b 1
  rw [ab0,seed_alt,seed_skew _ c,bc0,seed_skew _ e] at H
  simpa [q] using H
theorem er : m e (r K h) = 0 := by
  have H := point K h c 0
  rw [ac0,bc0,seed_alt,seed_skew _ e] at H
  simpa [r] using H
theorem ap : m a (p K h) = -(m c (r K h)) := by
  have H := point K h e 0
  rw [killB,seed_alt] at H
  apply eq_neg_of_add_eq_zero_left
  simpa [p,r] using H
theorem bq : m b (q K h) = -(m c (r K h)) := by
  have H := point K h e 1
  rw [killA,seed_alt,sameC] at H
  apply eq_neg_of_add_eq_zero_left
  simpa [q,r] using H
end Sample
end Tapes.Rect
