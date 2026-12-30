module
public import Tapes.Doubles

/-! Exhaustion of the ray patterns of a presentation with at most three terms. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

section
variable [FiniteDimensional K V] [IsAlgClosed K] {A B C D : Site K V Tri}
variable {s r u v : Tri}

theorem Game.threeMarked (g : Game A B C D)
    (a : Repeat A s) (b : Repeat B r) (c : Repeat C u) (d : Distinct D) : False := by
  by_cases e : s = r
  · subst r; exact g.doubleAdjacent a b
  by_cases f : r = u
  · subst u; exact g.rot.doubleAdjacent b c
  by_cases k : s = u
  · subst u; exact g.doubleOpposite a c
  exact g.opposite a c k d (Or.inr ⟨r,Ne.symm e,f,b⟩)

theorem Game.fourMarked (g : Game A B C D)
    (a : Repeat A s) (b : Repeat B r) (c : Repeat C u) (d : Repeat D v) : False := by
  by_cases e : s = r
  · subst r; exact g.doubleAdjacent a b
  by_cases f : r = u
  · subst u; exact g.rot.doubleAdjacent b c
  by_cases k : s = u
  · subst u; exact g.doubleOpposite a c
  rcases exhaust e k f v with rfl|rfl|rfl
  · exact g.rot.rot.rot.doubleAdjacent d a
  · exact g.rot.doubleOpposite b d
  exact g.rot.rot.doubleAdjacent c d

theorem Game.first (g : Game A B C D) (a : Repeat A s) : False := by
  rcases g.b.cases with db|⟨r,b⟩ <;> rcases g.c.cases with dc|⟨u,c⟩ <;>
    rcases g.d.cases with dd|⟨v,d⟩
  · exact g.single a db dc dd
  · by_cases e : s = v
    · subst v; exact g.rot.rot.rot.doubleAdjacent d a
    exact g.adjacent a db dc d e
  · by_cases e : s = u
    · subst u; exact g.doubleOpposite a c
    exact g.opposite a c e dd (Or.inl db)
  · exact g.rot.rot.threeMarked c d a db
  · by_cases e : r = s
    · subst r; exact g.doubleAdjacent a b
    exact g.rot.adjacent b dc dd a e
  · exact g.rot.rot.rot.threeMarked d a b dc
  · exact g.threeMarked a b c dd
  exact g.fourMarked a b c d

theorem noTri (w : Works A B C D) (n : Live A B C D) : False := by
  have g := game w n
  rcases g.a.cases with a|⟨_,h⟩
  case inr => exact g.first h
  rcases g.b.cases with b|⟨_,h⟩
  case inr => exact g.rot.first h
  rcases g.c.cases with c|⟨_,h⟩
  case inr => exact g.rot.rot.first h
  rcases g.d.cases with d|⟨_,h⟩
  case inr => exact g.rot.rot.rot.first h
  exact noDistinct w a b c d g.a.sound g.b.sound g.c.sound g.d.sound
    g.a.many g.b.many g.c.many g.d.many

end

theorem atLeastFour [FiniteDimensional K V] [IsAlgClosed K] {r : ℕ}
    (A B C D : Site K V (Fin r)) (w : Works A B C D) (n : Live A B C D) : 4 ≤ r := by
  have cases : 4 ≤ r ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with h|rfl|rfl|rfl|rfl
  · exact h
  · obtain ⟨a,b,c,d,h⟩ := n; simp [tally] at h
  · exfalso
    exact noScalar w n ⟨D.tag 0,fun t => ⟨1,by rw [one_smul,Subsingleton.elim t 0]⟩⟩
  · exact False.elim (noPair w n)
  exact False.elim (noTri w n)

end Tapes.Cycle
