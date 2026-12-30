module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Ordered coefficients of the 16 general product and 40 Gram product tape.
x and y are independent entries from the left and right block rows. -/
@[expose] public section
namespace Tapes.Gram
abbrev Row (K : Type) := Fin 4 → K
abbrev Rows (K : Type) := Fin 4 → Row K
abbrev Edge := Fin 6
def l : Edge → Fin 4 := ![0,0,0,1,1,2]
def r : Edge → Fin 4 := ![1,2,3,2,3,3]

variable {K : Type} [CommRing K]

def walsh (x : Row K) : Row K :=
  ![x 0+x 1+x 2+x 3,x 0-x 1+x 2-x 3,x 0+x 1-x 2-x 3,x 0-x 1-x 2+x 3]

def forms (u v : Row K) : Rows K :=
  ![![4*u 0,-2*v 1,-u 2-v 2,u 3-v 3],
    ![4*v 0,8*u 1,-2*u 2+2*v 2,-2*u 3-2*v 3],
    ![4*u 0+4*v 0,4*u 1-4*v 1,-8*u 2,-4*v 3],
    ![4*u 0-4*v 0,-4*u 1-4*v 1,-4*v 2,8*u 3]]

def packet (x y : Rows K) : Rows K :=
  fun s g => walsh (forms (fun i => x i 0) (fun i => x i 1) s) g *
    walsh (forms (fun i => y i 2) (fun i => y i 3) s) g

def channel : Edge → Fin 4 := ![1,2,3,3,2,1]

def combine (e : Edge) (p : Rows K) : K :=
  let v := fun s => walsh (p s) (channel e)
  (![ -64*v 0-16*v 1+4*v 2+4*v 3,
      -128*v 0-16*v 1+16*v 2+8*v 3,
      -128*v 0-16*v 1+8*v 2+16*v 3,
       64*v 0+32*v 1-16*v 2-8*v 3,
      -64*v 0-32*v 1+8*v 2+16*v 3,
      -64*v 0-16*v 1+16*v 2+16*v 3] : Edge → K) e

def wedge (x y : Row K) := x 0*y 3 - x 1*y 2

private theorem transform (u v : Row K) :
    walsh (fun g => walsh u g * walsh v g) =
      ![4*(u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3),
        4*(u 0*v 1+u 1*v 0+u 2*v 3+u 3*v 2),
        4*(u 0*v 2+u 2*v 0+u 1*v 3+u 3*v 1),
        4*(u 0*v 3+u 3*v 0+u 1*v 2+u 2*v 1)] := by
  funext i
  fin_cases i <;> simp [walsh] <;> ring

set_option maxHeartbeats 3200000 in
theorem packetIdentity (x y : Rows K) (e : Edge) :
    combine e (packet x y) = 1536 * (wedge (x (l e)) (y (r e)) -
      wedge (x (r e)) (y (l e))) := by
  unfold combine packet
  simp only [transform]
  fin_cases e <;> simp [forms,channel,l,r,wedge] <;> ring

abbrev Support := Fin 4 ⊕ Edge

def gather (x : Rows K) : Support → Row K
  | .inl i => x i
  | .inr e => x (l e) + x (r e)

def polar (u : Row K) : Row K :=
  ![u 0+u 3,u 0-u 3,u 1+u 2,u 1-u 2]

def squares (x y : Rows K) (s : Support) (h : Fin 4) :=
  polar (gather x s) h * polar (gather y s) h

def split (x y : Row K) := wedge x y + wedge y x

def complete (g : Support → Row K) (s : Support) :=
  g s 0 - g s 1 - g s 2 + g s 3

theorem polarization (x y : Rows K) (s : Support) :
    complete (squares x y) s = 2 * split (gather x s) (gather y s) := by
  simp [complete,squares,polar,split,wedge]
  ring

/-- After clearing denominators the decoder works in every commutative ring.
The second packet is the transpose of the first with the two row variables exchanged. -/
def decode (p pt : Rows K) (g : Support → Row K) (e : Edge) : K :=
  combine e p - combine e pt +
    768 * (complete g (.inr e) - complete g (.inl (l e)) - complete g (.inl (r e)))

theorem edgeIdentity (x y : Rows K) (e : Edge) :
    decode (packet x y) (packet y x) (squares x y) e =
      3072 * split (x (l e)) (y (r e)) := by
  rw [decode,packetIdentity,packetIdentity,polarization,polarization,polarization]
  simp [split,wedge,gather]
  ring

theorem budget : Fintype.card (Fin 4 × Fin 4) = 16 ∧
    Fintype.card (Support × Fin 4) = 40 := by decide

theorem cover (i j : Fin 4) :
    i = j ∨ ∃ e, (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i) := by
  revert i j
  decide

section
variable {F : Type} [Field F] [CharZero F]

def chart (u : F) (x : Row F) : Row F :=
  ![x 0+u*x 1,x 2+u*x 3,(-x 2+u*x 3)/2,(x 0-u*x 1)/2]

theorem descent (u : F) (hu : u^2 = -1) (x y : Row F) :
    split (chart u x) (chart u y) = x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 := by
  simp [split,wedge,chart]
  linear_combination -(x 1*y 1+x 3*y 3) * hu

/-- The diagonal uses one support. Each upper triangle entry uses one edge.
The reverse entries follow by exchanging the two row variables. -/
theorem gramTape (x y : Rows F) :
    (∀ i, complete (squares x y) (.inl i) / 2 = split (x i) (y i)) ∧
    (∀ e, decode (packet x y) (packet y x) (squares x y) e / 3072 =
      split (x (l e)) (y (r e))) := by
  constructor
  · intro i
    rw [polarization]
    simp only [gather]
    field_simp
  intro e
  rw [edgeIdentity]
  field_simp

theorem ordinary (u : F) (hu : u^2 = -1) (x y : Rows F) :
    let a := chart u ∘ x
    let b := chart u ∘ y
    let dot := fun i j => x i 0*y j 0+x i 1*y j 1+x i 2*y j 2+x i 3*y j 3
    (∀ i, complete (squares a b) (.inl i) / 2 = dot i i) ∧
    (∀ e, decode (packet a b) (packet b a) (squares a b) e / 3072 = dot (l e) (r e)) := by
  simpa only [Function.comp_apply,descent u hu] using gramTape (chart u ∘ x) (chart u ∘ y)

end
section
open Finset
variable {F J : Type} [Field F] [CharZero F] [Fintype J]

/-- Each column index contributes one scalar to a fixed block matrix entry.
The sums on the input side are entries of whole matrix products. -/
def generalBlock (x y : J → Rows F) : Rows F := fun s g => ∑ j, packet (x j) (y j) s g
def squareBlock (x y : J → Rows F) : Support → Row F :=
  fun s g => ∑ j, squares (x j) (y j) s g

omit [CharZero F] in
private theorem combineSum (p : J → Rows F) (e : Edge) :
    combine e (fun s g => ∑ j, p j s g) = ∑ j, combine e (p j) := by
  fin_cases e <;> simp [combine,walsh,channel,← mul_sum,sum_add_distrib,sum_sub_distrib]

omit [CharZero F] in
private theorem completeSum (x y : J → Rows F) (s : Support) :
    complete (squareBlock x y) s = ∑ j, complete (squares (x j) (y j)) s := by
  simp [complete,squareBlock,sum_add_distrib,sum_sub_distrib]

theorem blocks (x y : J → Rows F) :
    (∀ i, complete (squareBlock x y) (.inl i) / 2 = ∑ j, split (x j i) (y j i)) ∧
    (∀ e, decode (generalBlock x y) (generalBlock y x) (squareBlock x y) e / 3072 =
      ∑ j, split (x j (l e)) (y j (r e))) := by
  constructor
  · intro i
    rw [completeSum,sum_div]
    exact sum_congr rfl fun j _ => (gramTape (x j) (y j)).1 i
  intro e
  have E : decode (generalBlock x y) (generalBlock y x) (squareBlock x y) e =
      ∑ j, decode (packet (x j) (y j)) (packet (y j) (x j)) (squares (x j) (y j)) e := by
    unfold decode generalBlock
    rw [combineSum (fun j => packet (x j) (y j)),combineSum (fun j => packet (y j) (x j))]
    simp only [completeSum,sum_add_distrib,sum_sub_distrib]
    simp only [mul_sub,mul_sum,sum_sub_distrib]
  rw [E,sum_div]
  exact sum_congr rfl fun j _ => (gramTape (x j) (y j)).2 e

theorem ordinaryBlocks (u : F) (hu : u^2 = -1) (x y : J → Rows F) :
    let a := fun j => chart u ∘ x j
    let b := fun j => chart u ∘ y j
    let dot := fun i k => ∑ j, (x j i 0*y j k 0+x j i 1*y j k 1+x j i 2*y j k 2+x j i 3*y j k 3)
    (∀ i, complete (squareBlock a b) (.inl i) / 2 = dot i i) ∧
    (∀ e, decode (generalBlock a b) (generalBlock b a) (squareBlock a b) e / 3072 =
      dot (l e) (r e)) := by
  simpa only [Function.comp_apply,descent u hu] using
    blocks (fun j => chart u ∘ x j) (fun j => chart u ∘ y j)

end
end Tapes.Gram
