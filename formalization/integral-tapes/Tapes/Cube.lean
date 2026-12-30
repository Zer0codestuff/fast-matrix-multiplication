module
public import Tapes.Products

/-! The four degree-zero generators at the multiplication tensor. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

variable {n d : ℕ}
def rev (i : Bit) : Bit := if i = 0 then 1 else 0
def turn (x : Ax) : Ax := (rev x.1,rev x.2)
theorem rev_rev (i : Bit) : rev (rev i) = i := by revert i; decide
theorem turn_turn (x : Ax) : turn (turn x) = x := by revert x; decide
theorem rev_val (i : Bit) : (rev i).val = 1-i.val := by revert i; decide
def sign (K : Type) [Field K] (i : Bit) : K := if i = 0 then 1 else -1
def parity (K : Type) [Field K] (x : Ax) : K := sign K x.1 * sign K x.2
def eps (K : Type) [Field K] (i j : Bit) : K := if i = j then 0 else sign K i
theorem sign_rev (i : Bit) : sign K (rev i) = -sign K i := by
  rcases bits i with rfl|rfl <;> simp [sign,rev]
theorem sign_sq (i : Bit) : sign K i * sign K i = 1 := by
  rcases bits i with rfl|rfl <;> simp [sign]
theorem parity_turn (x : Ax) : parity K (turn x) = parity K x := by
  simp only [parity,turn,sign_rev,neg_mul_neg]
theorem parity_sq (x : Ax) : parity K x * parity K x = 1 := by
  rw [parity,mul_mul_mul_comm,sign_sq,sign_sq,mul_one]
theorem eps_flip (i j : Bit) : eps K i j = -eps K j i := by
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> simp [eps,sign]

def jump [Fintype I] (x : Ax) : Raw K I d →ₗ[K] Raw K I (d+1) :=
  parity K x • tick (turn x)

namespace Cube
variable (K) (h : Fin n)
local notation "G" => target K n
local notation "s" => seed (target K n)

theorem row (r : Bit) (b : Ax) : s (0,r) b (0,h) + s (1,r) b (1,h) = 0 := by
  have H := seed_row G b (r,h)
  simp only [target,Matrix.of_apply,Fintype.sum_prod_type,ite_smul,one_smul,zero_smul,
    ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at H
  simpa only [target,Fin.sum_univ_two] using H

theorem same (i j k r : Bit) : s (j,r) (k,r) (i,h) = 0 := by
  have h0 := row K h r (0,r)
  have h1 := row K h r (1,r)
  rw [seed_alt,zero_add] at h0
  rw [seed_alt,add_zero] at h1
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> rcases bits k with rfl|rfl <;>
    first | apply seed_alt | assumption | (rw [seed_skew, h0,neg_zero]) |
      (rw [seed_skew,h1,neg_zero])

def stone (i j k : Bit) : Raw K (Lane n) 0 :=
  sign K (rev i) • atom (j,0) (k,1) (rev i,h)
def peb (i j k : Bit) := takeQ G (stone K h i j k)

theorem front (i j k : Bit) : peb K h i j k = peb K h j i k := by
  have H := eq_neg_of_add_eq_zero_left (row K h 0 (k,1))
  unfold seed at H
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [peb,stone,sign,rev,H]

theorem back (i j k : Bit) : peb K h i j k = peb K h k j i := by
  have H := eq_neg_of_add_eq_zero_left (row K h 1 (j,0))
  rw [seed_skew,seed_skew _ (1,1)] at H
  replace H := neg_injective H
  unfold seed at H
  rcases bits i with rfl|rfl <;> rcases bits k with rfl|rfl <;>
    simp [peb,stone,sign,rev,H]

def trip (i : ℕ) : Bit × Bit × Bit :=
  (if i ≥ 3 then 1 else 0,if i ≥ 2 then 1 else 0,if i ≥ 1 then 1 else 0)
def root (i : ℕ) := stone K h (trip i).1 (trip i).2.1 (trip i).2.2
theorem sorted (i j k : Bit) :
    peb K h i j k = takeQ G (root K h (i.val+j.val+k.val)) := by
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> rcases bits k with rfl|rfl
  · rfl
  · rfl
  · exact (front K h 0 1 0).trans (back K h 1 0 0)
  · rfl
  · exact back K h 1 0 0
  · exact front K h 1 0 1
  · exact back K h 1 1 0
  · rfl

theorem binary (i j k : Bit) :
    s (j,0) (k,1) (i,h) = sign K i • takeQ G (root K h ((rev i).val+j.val+k.val)) := by
  rw [← sorted,peb,stone,map_smul,rev_rev,smul_smul,sign_sq,one_smul]
  rfl
theorem value (a b : Ax) (i : Bit) :
    s a b (i,h) = (sign K i * eps K a.2 b.2) •
      takeQ G (root K h ((rev i).val + a.1.val + b.1.val)) := by
  obtain ⟨j,r⟩ := a
  obtain ⟨k,t⟩ := b
  rcases bits r with rfl|rfl <;> rcases bits t with rfl|rfl
  · simp [same,eps]
  · simp [binary,eps,sign]
  · rw [seed_skew,binary]
    simp [eps,sign,add_right_comm]
  · simp [same,eps]
end Cube
end Tapes.Rect
