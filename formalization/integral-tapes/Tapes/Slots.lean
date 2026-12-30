module
public import Tapes.Edges

/-! Index the full bands and the shifted rectangle uniformly in the last three degrees. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

namespace Shape
variable {n d : ℕ} {P : Batch L n} (D : Shape n)

abbrev Main (d : ℕ) := ↥D.good × Box (d+3) d
abbrev Extra (d : ℕ) := Fin (d+1) × Fin (d-2)
abbrev Slots (d : ℕ) := D.Main d ⊕ Extra d

def cell : D.Slots d → Grid n d
  | .inl u => (u.1.val,u.2)
  | .inr v => (D.bad,⟨D.a.val + v.1.val,by omega⟩,⟨D.b.val + v.2.val,by omega⟩)

theorem cell_injective : Function.Injective (D.cell (d:=d)) := by
  rintro (⟨i,u⟩|⟨i,j⟩) (⟨k,v⟩|⟨k,l⟩) he
  · simp [cell] at he; rw [he.1,he.2]
  · have eq : i.val = D.bad := congrArg Prod.fst he
    exact False.elim (D.apart (eq ▸ i.property))
  · have eq : D.bad = k.val := congrArg Prod.fst he
    exact False.elim (D.apart (eq.symm ▸ k.property))
  simp [cell,Fin.ext_iff] at he
  rw [Fin.ext he.1,Fin.ext he.2]

theorem cell_mem (u : D.Slots d) : D.contains (D.cell u) := by
  rcases u with u|u
  · exact Or.inl u.1.property
  right
  refine ⟨rfl,?_⟩
  simp only [cell]
  omega

theorem cell_onto {g : Grid n d} (h : D.contains g) : ∃ u, D.cell u = g := by
  obtain ⟨l,i,j⟩ := g
  rcases h with h|⟨e,hi,hi',hj,hj'⟩
  · exact ⟨.inl (⟨l,h⟩,i,j),rfl⟩
  simp only at e hi hi' hj hj'
  refine ⟨.inr (⟨i.val-D.a.val,by omega⟩,⟨j.val-D.b.val,by omega⟩),?_⟩
  simp [cell,e,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]

theorem cell_marks (h : Pattern O P D) (hl : 2 ≤ d) (hu : d ≤ 64) :
    (univ.image (D.cell (d:=d))) = marks (shadow O P d) := by
  ext g
  rw [h hl hu,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩; exact D.cell_mem u
  intro hg
  obtain ⟨u,he⟩ := D.cell_onto hg
  exact ⟨u,mem_univ _,he⟩

def advance (x : Ax) : D.Slots d → D.Slots (d+1)
  | .inl u => .inl (u.1,nextBox x u.2)
  | .inr v => .inr (⟨v.1.val+x.1.val,by have := bit_le x.1; omega⟩,
      ⟨v.2.val+x.2.val,by have := bit_le x.2; omega⟩)

theorem advance_cell (x : Ax) (u : D.Slots d) :
    D.cell (D.advance x u) = nextGrid x (D.cell u) := by
  rcases u with u|v
  · rfl
  simp [cell,advance,nextGrid,nextBox,add_assoc]

def letter {a b : ℕ} (u : Box a b) := (digit u.1.val,digit u.2.val)
def previous {a b : ℕ} (u : Box (a+1) (b+1)) : Box a b :=
  (⟨u.1.val-1,by omega⟩,⟨u.2.val-1,by omega⟩)

theorem advance_prev {a b : ℕ} (u : Box (a+1) (b+1)) :
    nextBox (letter u) (previous u) = u := by
  simp [nextBox,previous,letter,digit_add]

theorem picked {a b : ℕ} (u : Box a b) (x : Ax)
    (h : Rows.Chosen u.1.val u.2.val x) :
    letter (nextBox x u) = x ∧ previous (nextBox x u) = u := by
  have one (i : ℕ) (k : Bit) (hk : i = 0 ∨ k = 1) :
      digit (i+k.val) = k ∧ i+k.val-1 = i := by
    rcases hk with rfl|rfl
    · rcases bits k with rfl|rfl <;> decide
    simp [digit]
  obtain ⟨l,s⟩ := one _ _ h.1
  obtain ⟨r,t⟩ := one _ _ h.2
  exact ⟨Prod.ext l r,Prod.ext (Fin.ext s) (Fin.ext t)⟩
end Shape
end Tapes.Rect
