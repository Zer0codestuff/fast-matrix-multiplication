module
public import Tapes.Cube

/-! Moving one bit at a time between a tail and the cubic factor. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

variable {d n : ℕ} [Fintype I]

def step (G : Slices K I J) (x : Ax) : Piece G d →ₗ[K] Piece G (d+1) :=
  parity K x • up G (turn x)
theorem step_comm (G : Slices K I J) (x y : Ax) (v : Piece G d) :
    step G x (step G y v) = step G y (step G x v) := by
  simp only [step,LinearMap.smul_apply,map_smul,smul_smul]
  rw [up_comm,mul_comm]
theorem step_takeQ (G : Slices K I J) (x : Ax) (v : Raw K I d) :
    step G x (takeQ G v) = takeQ G (jump x v) := by
  simp only [step,jump,LinearMap.smul_apply,map_smul,up_takeQ]
theorem step_turn (G : Slices K I J) (x : Ax) (v : Piece G d) :
    parity K x • step G (turn x) v = up G x v := by
  rw [step,parity_turn,turn_turn,LinearMap.smul_apply,smul_smul,parity_sq,one_smul]

def digit (i : ℕ) : Bit := if i = 0 then 0 else 1
theorem digit_add (i : ℕ) : i-1 + (digit i).val = i := by
  by_cases h : i = 0 <;> simp [h,digit]
  omega
def tree (K : Type) [Field K] (h : Fin n) : (d : ℕ) → ℕ → ℕ → Raw K (Lane n) d
  | 0,i,_ => Cube.root K h i
  | k+1,i,j => jump (digit i,digit j) (tree K h k (i-1) (j-1))

namespace Tree
variable (K) (h : Fin n)
local notation "G" => target K n
def node (d i j : ℕ) := takeQ G (tree K h d i j)

theorem origin (r i k : Bit) :
    step G (1,r) (node K h 0 (i.val+k.val) 0) =
    step G (0,r) (node K h 0 (i.val+k.val+1) 0) := by
  have H := seed_point G (k,r) (rev i,h)
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Cube.value,rev_rev,
    map_smul,Fin.val_zero,Fin.val_one,add_zero,add_right_comm i.val 1 k.val] at H
  rcases bits r with rfl|rfl <;> rcases bits i with rfl|rfl <;>
    simp [eps,sign,rev] at H <;>
    simp [step,turn,parity,sign,rev,node,tree] <;> abel_nf at H ⊢ <;> grind

def Horizontal (d : ℕ) := ∀ (i k j : ℕ) (x y z : Bit),
  i ≤ d+3 → k ≤ d+3 → j ≤ d → i+x.val = k+y.val →
  step G (x,z) (node K h d i j) = step G (y,z) (node K h d k j)
def Moves (d : ℕ) := ∀ (i k j l : ℕ) (x y r s : Bit),
  i ≤ d+3 → k ≤ d+3 → j ≤ d → l ≤ d → i+x.val = k+y.val → j+r.val = l+s.val →
  step G (x,r) (node K h d i j) = step G (y,s) (node K h d k l)

theorem horiz (f : ∀ (i j : ℕ) (z : Bit), i < d+3 → j ≤ d →
    step G (1,z) (node K h d i j) = step G (0,z) (node K h d (i+1) j)) :
    Horizontal K h d := by
  intro i k j x y z hi hk hj he
  rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
    simp only [Fin.val_one,Fin.val_zero,Nat.add_zero] at he
  · rw [he]
  · rw [he]; exact (f k j z (by omega) hj).symm
  · rw [← he]; exact f i j z (by omega) hj
  rw [Nat.add_right_cancel he]

theorem start : Moves K h 0 := by
  have H : Horizontal K h 0 := by
    apply horiz
    intro i j z hi hj
    have e : j = 0 := by omega
    subst j
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl|rfl|rfl
    · exact origin K h z 0 0
    · exact origin K h z 0 1
    exact origin K h z 1 1
  intro i k j l x y r s hi hk hj hl e g
  have ej : j = l := by omega
  have er : r = s := Fin.ext (by omega)
  subst s l
  exact H i k j x y r hi hk hj e

theorem of_moves (M : Moves K h d) (i j : ℕ) (x y : Bit)
    (hi : i ≤ d+3) (hj : j ≤ d) :
    step G (x,y) (node K h d i j) = node K h (d+1) (i+x.val) (j+y.val) := by
  have e (i j : ℕ) : node K h (d+1) i j =
      step G (digit i,digit j) (node K h d (i-1) (j-1)) := by
    rw [node,tree,← step_takeQ]; rfl
  rw [e]
  exact M _ _ _ _ _ _ _ _ hi (by have := x.isLt; unfold Bit at x; omega) hj
    (by have := y.isLt; unfold Bit at y; omega) (digit_add _).symm (digit_add _).symm

theorem next_horiz (M : Moves K h d) : Horizontal K h (d+1) := by
  apply horiz
  intro i j z hi hj
  let a := digit i
  let b := digit j
  have H := M (i-1) (i-1+1) (j-1) (j-1) 1 0 z z (by omega) (by omega) (by omega)
    (by omega) (by simp) rfl
  have e := congrArg (step G (a,b)) H
  rw [step_comm,step_comm G (a,b) (0,z),
    of_moves K h M _ _ a b (by omega) (by omega),
    of_moves K h M _ _ a b (by omega) (by omega)] at e
  simpa only [a,b,add_right_comm (i-1) 1 (digit i).val,digit_add] using e

theorem choose_bits (t : ℕ) (ht : t ≤ d+5) :
    ∃ (l : ℕ) (a b : Bit), l ≤ d+3 ∧ t = l + a.val + b.val := by
  refine ⟨t-2,digit (t-1),digit t,by omega,?_⟩
  rw [show t-2 = t-1-1 by omega,digit_add,digit_add]

theorem next_vert (M : Moves K h d) (i j : ℕ) (x : Bit)
    (hi : i ≤ d+1+3) (hj : j ≤ d) :
    step G (x,1) (node K h (d+1) i j) =
    step G (x,0) (node K h (d+1) i (j+1)) := by
  have H := next_horiz K h M
  have small : ∀ a : Bit, a.val ≤ 1 := by decide
  obtain ⟨l,a,b,hl,he⟩ := choose_bits (d:=d) (i+x.val) (by have := small x; omega)
  have ea := small a
  have eb := small b
  rw [H i (l+a.val) j x b 1 hi (by omega) (by omega) he,
    H i (l+b.val) (j+1) x a 0 hi (by omega) (by omega) (by omega)]
  have g := step_comm G (b,1) (a,0) (node K h d l j)
  rw [of_moves K h M _ _ a 0 hl hj,of_moves K h M _ _ b 1 hl hj] at g
  simpa only [Fin.val_one, Fin.val_zero,Nat.add_zero] using g

theorem moves (d : ℕ) : Moves K h d := by
  induction d with
  | zero => exact start K h
  | succ d ih =>
    intro i k j l x y r s hi hk hj hl e f
    rw [next_horiz K h ih i k j x y r hi hk hj e]
    rcases bits r with rfl|rfl <;> rcases bits s with rfl|rfl <;>
      simp only [Fin.val_zero,Fin.val_one,Nat.add_zero] at f
    · rw [f]
    · rw [f]; exact (next_vert K h ih k l y hk (by omega)).symm
    · rw [← f]; exact next_vert K h ih k j y hk (by omega)
    rw [Nat.add_right_cancel f]

theorem advance (x : Ax) {i j : ℕ} (hi : i ≤ d+3) (hj : j ≤ d) :
    step G x (node K h d i j) = node K h (d+1) (i+x.1.val) (j+x.2.val) :=
  of_moves K h (moves K h d) i j x.1 x.2 hi hj

end Tree
end Tapes.Rect
