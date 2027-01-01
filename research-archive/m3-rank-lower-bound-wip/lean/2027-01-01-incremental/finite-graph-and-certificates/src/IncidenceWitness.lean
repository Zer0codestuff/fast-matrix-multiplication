import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Graph
namespace M3Graph

/-- Distinct C-neighbor witnesses and distinct AB-only witnesses occupy
disjoint literal labels in a single station. The witness types may be
arbitrary finite subtypes of the physical axis-index banks. -/
theorem station_row_capacity
    {Csel Bsel T C B : Type*} [Fintype Csel] [Fintype Bsel] [Fintype T]
    (c : T → Option C) (b : T → Option B)
    (ci : Csel → C) (bi : Bsel → B)
    (hci : Function.Injective ci) (hbi : Function.Injective bi)
    (f : Csel → T) (g : Bsel → T)
    (hf : ∀ x, c (f x)=some (ci x))
    (hg : ∀ y, c (g y)=none)
    (hb : ∀ y, b (g y)=some (bi y)) :
    Fintype.card Csel + Fintype.card Bsel ≤ Fintype.card T := by
  let F : Csel ⊕ Bsel → T := Sum.elim f g
  have hinj : Function.Injective F := by
    intro x y he
    cases x with
    | inl x => cases y with
      | inl y =>
        have hh : some (ci x)=some (ci y) := by rw [←hf x,←hf y]; exact congrArg c he
        exact congrArg Sum.inl (hci (Option.some.inj hh))
      | inr y =>
        exfalso
        have hh := congrArg c he
        change c (f x)=c (g y) at hh
        rw [hf,hg] at hh
        contradiction
    | inr x => cases y with
      | inl y =>
        exfalso
        have hh := congrArg c he
        change c (g x)=c (f y) at hh
        rw [hg,hf] at hh
        contradiction
      | inr y =>
        have hh : some (bi x)=some (bi y) := by rw [←hb x,←hb y]; exact congrArg b he
        exact congrArg Sum.inr (hbi (Option.some.inj hh))
  simpa using Fintype.card_le_of_injective F hinj

/-- At most one common B neighbor can form a triangle with a fixed
A-C edge: different B axes must produce different labels, whereas the
A-C pair has a unique shared label. -/
theorem station_triangle_capacity
    {J T C B : Type*} [Fintype J]
    (c : T → Option C) (b : T → Option B) (k : C)
    (bi : J → B) (hbi : Function.Injective bi)
    (f : J → T)
    (hc : ∀ j, c (f j)=some k)
    (hb : ∀ j, b (f j)=some (bi j))
    (unique : ∀ x y, c x=some k → c y=some k → x=y) :
    Fintype.card J ≤ 1 := by
  classical
  let F : J → Fin 1 := fun _ => 0
  simpa using (show Fintype.card J ≤ Fintype.card (Fin 1) by
    apply Fintype.card_le_of_injective F
    intro x y _
    apply hbi
    apply Option.some.inj
    rw [←hb x,←hb y,unique _ _ (hc x) (hc y)])
end M3Graph
