module
public import Tapes.OffDiagonal

/-! Identify the reduced block equations with the two rows of the shifted rectangle. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Shape
namespace Rows
variable {n : ℕ} {D : Shape n}

def shortRow (v : Extra 3 → K) : Short K := fun i => v (i,0)
def longRow (v : Extra 4 → K) (t : Bit) : Long K := fun i => v (i,t)

set_option maxHeartbeats 1500000 in
theorem slide_row (x : Ax) (v : Extra 3 → K) (t : Bit) :
    longRow (slide x v) t = move x t (shortRow v) := by
  obtain ⟨a,b⟩ := x
  ext i
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    rcases bits t with rfl|rfl <;> fin_cases i <;>
    simp [longRow,slide,send_apply,Finset.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      move,put,high,low,shortRow,pin_at,nextBox]

def place (p q i j : ℕ) : Box p q := (Fin.ofNat _ i,Fin.ofNat _ j)
theorem place_val {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) :
    (place p q i j).1.val = i ∧ (place p q i j).2.val = j :=
  ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
theorem place_at {p q : ℕ} (u : Box p q) : place p q u.1.val u.2.val = u := by
  obtain ⟨a,b⟩ := place_val (Nat.le_of_lt_succ u.1.isLt) (Nat.le_of_lt_succ u.2.isLt)
  exact Prod.ext (Fin.ext a) (Fin.ext b)

theorem place_next {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (x : Ax) :
    nextBox x (place p q i j) = place (p+1) (q+1) (i+x.1.val) (j+x.2.val) := by
  obtain ⟨a,b⟩ := place_val hi hj
  obtain ⟨c,d⟩ := place_val (p:=p+1) (q:=q+1) (i:=i+x.1.val) (j:=j+x.2.val)
    (by have := bit_le x.1; omega) (by have := bit_le x.2; omega)
  apply Prod.ext <;> apply Fin.ext <;> simp only [nextBox,a,b,c,d]

def first (e : Side K D 2) (l : ↥D.good) : First K :=
  fun i j x => shortRow (e x (l,place 5 2 i j))
def second (f : Side K D 3) (l : ↥D.good) : Second K :=
  fun i j x => longRow (f x (l,place 6 3 i j))

variable {P : Batch L n} {T : Table O P D 2} {U : Table O P D 3} {V : Table O P D 4}
  {A : Transfer T U} {B : Transfer U V} {c : L} {e : Side (Red O) D 2} {f : Side (Red O) D 3}

theorem matching (ha : A.ratio c e) (hb : B.ratio c f) (l : ↥D.good) :
    Squares (first e l) (second f l) := by
  constructor
  · intro i j x hi hj hx
    have H := ha.chosen (u:=place 5 2 i j) (x:=x) l (by
      rw [(place_val hi hj).1,(place_val hi hj).2]; exact hx)
    rw [first,H]
    rfl
  · intro i j x hi hj hx t
    have H := hb.chosen (u:=place 6 3 i j) (x:=x) l (by
      rw [(place_val hi hj).1,(place_val hi hj).2]; exact hx)
    rw [second,H]
    rfl
  intro i j hi hj x y t
  have E := congrArg (fun v => longRow v t)
    (Transfer.reduced_square ha hb x y (l,place 5 2 i j))
  have add (a b : Extra 4 → Red O) : longRow (a+b) t = longRow a t + longRow b t := rfl
  simp only [along,add,slide_row,place_next hi hj] at E
  exact E

theorem inconsistent (ha : A.ratio c e) (hb : B.ratio c f) (hn : e ≠ 0 ∨ f ≠ 0) : False := by
  rcases hn with h|h
  · apply h
    funext x ⟨l,u⟩ ⟨v,j⟩
    have he := (matching ha hb l).first_zero u.1.val u.2.val
      (Nat.le_of_lt_succ u.1.isLt) (Nat.le_of_lt_succ u.2.isLt) x
    rw [first,place_at] at he
    rw [show j = 0 by apply Fin.ext; simp]
    exact congrFun he v
  apply h
  funext x ⟨l,u⟩ ⟨v,j⟩
  have he := (matching ha hb l).second_zero u.1.val u.2.val
    (Nat.le_of_lt_succ u.1.isLt) (Nat.le_of_lt_succ u.2.isLt) x j
  rw [second,place_at] at he
  exact congrFun he v
end Rows

theorem Limit.impossible {n : ℕ} {P : Batch L n} {D : Shape n} (H : Limit O P D) : False := by
  let A := H.start.transfer (by decide)
  let B := (H.start.grow (by decide)).transfer (by decide)
  obtain ⟨_,_,_,ha,hb,hn⟩ := A.leading B
  exact Rows.inconsistent ha hb hn

end Tapes.Rect
