module
public import Tapes.Triangles

/-! Any number of legs, with two disjoint W summands. Keep two legs
separate and test the others on their common diagonal. -/
@[expose] public section
noncomputable section
namespace Tapes.Triangles
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {q : ℕ}

abbrev Higher (J : Type) (q : ℕ) := Fin q → Fin q → (J → Fin q) → ℂ

structure Local (J : Type) (q : ℕ) where
  a : Bank q
  b : Bank q
  c : J → Bank q
  A : Bank q
  B : Bank q
  C : J → Bank q

def base (p : Local J q) (s : Fin 2) (z : J → Fin q) :=
  ∏ l, p.c l s (z l)

def excited (p : Local J q) (s : Fin 2) (z : J → Fin q) :=
  ∑ l, p.C l s (z l) * ∏ h ∈ univ.erase l, p.c h s (z h)

/-- The three summands distinguish the position of the unique excitation. -/
def higherOut (p : Local J q) : Higher J q := fun i j z =>
  ∑ s, (p.A s i*p.b s j*base p s z + p.a s i*p.B s j*base p s z +
    p.a s i*p.b s j*excited p s z)

def higherUnit (J : Type) (q : ℕ) : Higher J q := fun i j z =>
  if i = j ∧ ∀ l, j = z l then 1 else 0

def possible (J : Type) [Fintype J] (q : ℕ) :=
  higherUnit J q ∈ closure (Set.range (@higherOut J _ q))

theorem group [Nonempty J] (h : possible J q) : achievable q := by
  let f : Higher J q → Tensor q := fun t i j k => t i j (fun _ => k)
  have hc : Continuous f := by unfold f; fun_prop
  have sub : Set.range (@higherOut J _ q) ⊆ f ⁻¹' closure (Set.range (@out q)) := by
    rintro _ ⟨p,rfl⟩
    exact subset_closure ⟨⟨p.a,p.b,(fun s k => base p s (fun _ => k)),p.A,p.B,
      (fun s k => excited p s (fun _ => k))⟩,rfl⟩
  have H : f (higherUnit J q) ∈ closure (Set.range (@out q)) :=
    closure_minimal sub (isClosed_closure.preimage hc) h
  have E : f (higherUnit J q) = unit q := by
    funext i j k
    simp [f,higherUnit,unit]
  rwa [E] at H

theorem higherLower (J : Type) [Fintype J] :
    higherUnit J 2 ∈ Set.range (@higherOut J _ 2) := by
  let d : Bank 2 := fun s i => if s = i then 1 else 0
  refine ⟨⟨d,d,(fun _ => d),d,0,0⟩,?_⟩
  funext i j z
  unfold higherOut
  rw [sum_eq_single i]
  · by_cases h : i = j
    · subst j; simp [higherUnit,d,base,excited,prod_boole]
    simp [higherUnit,d,h,excited]
  · intro s _ ne; simp [d,ne]
  simp

/-- Two copies have exact subrank and complex border subrank two at every
order 2 + card J with J nonempty. -/
theorem allOrders (J : Type) [Fintype J] [Nonempty J] :
    IsGreatest {q | higherUnit J q ∈ Set.range (@higherOut J _ q)} 2 ∧
    IsGreatest {q | possible J q} 2 := by
  have up (n : ℕ) (h : possible J n) : n ≤ 2 := exactTwo.2.2 (group h)
  exact ⟨⟨higherLower J,fun n h => up n (subset_closure h)⟩,
    subset_closure (higherLower J),fun n h => up n h⟩

end Tapes.Triangles
