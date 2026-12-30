module
public import Tapes.Monomials

/-! The coordinate map to a grid of bidegree (d+3,d) and lifts of its coordinate vectors. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
variable {n d p q : ℕ}

abbrev Box (p q : ℕ) := Fin (p+1) × Fin (q+1)
abbrev Grid (n d : ℕ) := Fin n × Box (d+3) d

theorem bit_le (x : Bit) : x.val ≤ 1 := by revert x; decide
def nextBox (x : Ax) (u : Box p q) : Box (p+1) (q+1) :=
  (⟨u.1.val+x.1.val,by have := bit_le x.1; omega⟩,
   ⟨u.2.val+x.2.val,by have := bit_le x.2; omega⟩)
def nextGrid (x : Ax) (g : Grid n d) : Grid n (d+1) := (g.1,nextBox x g.2)
def birth (a b : Ax) (i : Lane n) : Grid n 0 :=
  (i.2,⟨(rev i.1).val+a.1.val+b.1.val,by
    have := bit_le (rev i.1); have := bit_le a.1; have := bit_le b.1; omega⟩,0)

def address : {d : ℕ} → Word (Lane n) d → Grid n d
  | 0,w => birth w.2.1 w.2.2.1 w.2.2.2
  | k+1,w => nextGrid (turn (w.1 0)) (address (d:=k) (Fin.tail w.1,w.2))
def orient (K : Type) [Field K] : {d : ℕ} → Word (Lane n) d → K
  | 0,w => sign K w.2.2.2.1 * eps K w.2.1.2 w.2.2.1.2
  | k+1,w => parity K (w.1 0) * orient K (d:=k) (Fin.tail w.1,w.2)

theorem address_cons (w : Word (Lane n) d) (x : Ax) :
    address (cons x w) = nextGrid (turn x) (address w) := by
  simp only [cons,address,Fin.cons_zero,Fin.tail_cons]
theorem orient_cons (w : Word (Lane n) d) (x : Ax) :
    orient K (cons x w) = parity K x * orient K w := by
  simp only [cons,orient,Fin.cons_zero,Fin.tail_cons]

def grid (K : Type) [Field K] (n d : ℕ) : Raw K (Lane n) d →ₗ[K] (Grid n d → K) :=
  send fun w => orient K w • pin (address w)
def shift (x : Ax) : (Grid n d → K) →ₗ[K] (Grid n (d+1) → K) := send fun g => pin (nextGrid x g)
theorem grid_pin (w : Word (Lane n) d) : grid K n d (pin w) = orient K w • pin (address w) :=
  send_pin _ _
theorem shift_pin (x : Ax) (g : Grid n d) :
    shift (K:=K) x (pin g) = pin (nextGrid x g) := send_pin _ _
theorem grid_atom (a b : Ax) (i : Lane n) :
    grid K n 0 (atom a b i) = (sign K i.1 * eps K a.2 b.2) • pin (birth a b i) :=
  grid_pin (headWord a b i)

theorem grid_jump (x : Ax) (v : Raw K (Lane n) d) :
    grid K n (d+1) (jump x v) = shift x (grid K n d v) := by
  suffices e : (grid K n (d+1)).comp (jump x) = (shift x).comp (grid K n d) from
    LinearMap.congr_fun e v
  apply send_ext
  intro w
  simp only [LinearMap.comp_apply,jump,LinearMap.smul_apply,tick_pin,map_smul,grid_pin,shift_pin,
    orient_cons,address_cons,turn_turn,parity_turn,smul_smul,← mul_assoc,parity_sq,one_mul]

def rep (K : Type) [Field K] (g : Grid n d) := tree K g.1 d g.2.1.val g.2.2.val

theorem grid_tree (h : Fin n) (i j : ℕ) (hi : i ≤ d+3) (hj : j ≤ d) :
    grid K n d (tree K h d i j) = pin (h,⟨i,by omega⟩,⟨j,by omega⟩) := by
  induction d generalizing i j with
  | zero =>
    have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have he : j = 0 := by omega
    subst j
    rcases hv with rfl|rfl|rfl|rfl <;>
      simp only [tree,Cube.root,Cube.stone,map_smul,grid_atom,smul_smul,← mul_assoc,sign_sq,one_mul,
        show eps K 0 1 = 1 by simp [eps,sign],one_smul] <;> rfl
  | succ d ih =>
    rw [tree,grid_jump,ih (i-1) (j-1) (by omega) (by omega),shift_pin]
    simp only [nextGrid,nextBox,digit_add]

theorem grid_rep (g : Grid n d) : grid K n d (rep K g) = pin g :=
  grid_tree g.1 g.2.1 g.2.2 (Nat.le_of_lt_succ g.2.1.isLt) (Nat.le_of_lt_succ g.2.2.isLt)

theorem grid_onto (K : Type) [Field K] (n d : ℕ) : Function.Surjective (grid K n d) := by
  intro v
  refine ⟨∑ g, v g • rep K g,?_⟩
  simp only [map_sum,map_smul,grid_rep,rebuild]

theorem project_word (w : Word (Lane n) d) :
    takeQ (target K n) (pin w) =
    orient K w • takeQ (target K n) (rep K (address w)) := by
  induction d with
  | zero =>
    obtain ⟨a,b,⟨i,h⟩,rfl⟩ := word_zero w
    exact Cube.value K h a b i
  | succ d ih =>
    obtain ⟨x,v,rfl⟩ := word_succ w
    rw [← tick_pin,← up_takeQ,ih,map_smul,← step_turn,smul_smul,mul_comm (orient K v),
      orient_cons,address_cons]
    exact congrArg (fun z => _ • z) (Tree.advance K (address v).1 (turn x)
      (Nat.le_of_lt_succ (address v).2.1.isLt) (Nat.le_of_lt_succ (address v).2.2.isLt))

theorem grid_kernel (K : Type) [Field K] (n d : ℕ) :
    LinearMap.ker (grid K n d) ≤ rels (target K n) d := by
  let f := takeQ (target K n) (d:=d)
  have he : f = (send (fun g => f (rep K g))).comp (grid K n d) := by
    apply send_ext
    intro w
    rw [LinearMap.comp_apply,grid_pin,map_smul,send_pin]
    exact project_word w
  intro v hv
  apply (takeQ_zero _).mp
  change f v = 0
  rw [he,LinearMap.comp_apply, LinearMap.mem_ker.mp hv,map_zero]

end Tapes.Rect
