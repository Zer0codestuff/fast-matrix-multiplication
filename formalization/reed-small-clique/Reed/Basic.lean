module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V}

def Proper (G : SimpleGraph V) (c : V → Option C) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → c u ≠ none → c u ≠ c v

def holes (c : V → Option C) := univ.filter (fun v => c v = none)

@[simp] lemma mem_holes : x ∈ holes c ↔ c x = none := by simp [holes]

/-- Global optimality is kept even when sampling from a restricted pool. -/
structure Best (G : SimpleGraph V) (c : V → Option C) : Prop where
  good : Proper G c
  least : ∀ d : V → Option C, Proper G d → #(holes c) ≤ #(holes d)

def Gives (G : SimpleGraph V) (c : V → Option C) (y h : V) : Prop :=
  G.Adj h y ∧ c y ≠ none ∧ ∀ u, G.Adj h u → c u = c y → u = y

def move (c : V → Option C) (h y : V) : V → Option C :=
  fun u => if u = h then c y else if u = y then none else c u

omit [Fintype V] in
@[simp] lemma at_h : move c h y h = c y := by simp [move]
omit [Fintype V] in
lemma at_y (e : h ≠ y) : move c h y y = none := by simp [move, e.symm]
omit [Fintype V] in
lemma away (a : x ≠ h) (b : x ≠ y) : move c h y x = c x := by simp [move, a, b]

lemma fresh (p : Proper G c) (u : c h = none) {a : Option C} (ha : a ≠ none)
    (s : ∀ v, G.Adj h v → c v ≠ a) :
    ∃ d : V → Option C, Proper G d ∧ #(holes d) < #(holes c) := by
  let d := fun v => if v = h then a else c v
  refine ⟨d, ?_, ?_⟩
  · intro i j ij hi
    by_cases ei : i = h
    · subst i
      simpa [d, ij.ne.symm] using (s j ij).symm
    by_cases ej : j = h
    · subst j
      simpa [d, ei] using s i ij.symm
    simp only [d, ite_eq_right ei] at hi
    simpa [d, ei, ej] using p ij hi
  · apply card_lt_card
    refine ⟨fun i hi => ?_, fun sub => ?_⟩
    · by_cases e : i = h
      · exact mem_holes.mpr (e.symm ▸ u)
      simpa [d, e] using hi
    · simpa [d, ha] using sub (mem_holes.mpr u)

omit [Fintype V] in
lemma move_good (p : Proper G c) (g : Gives G c y h) : Proper G (move c h y) := by
  have one : ∀ i, G.Adj h i → move c h y i ≠ c y := by
    intro i hi
    by_cases e : i = y
    · subst i
      rw [at_y hi.ne]
      exact g.2.1.symm
    rw [away hi.ne.symm e]
    exact fun a => e (g.2.2 i hi a)
  intro i j ij ni
  by_cases a : i = h
  · subst i
    rw [at_h]
    exact (one j ij).symm
  by_cases b : j = h
  · subst j
    rw [at_h]
    exact one i ij.symm
  by_cases d : i = y
  · subst i
    exact (ni (at_y g.1.ne)).elim
  by_cases e : j = y
  · subst j
    rwa [at_y g.1.ne]
  rw [away a d] at ni ⊢
  rw [away b e]
  exact p ij ni

lemma move_best (p : Best G c) (u : c h = none) (g : Gives G c y h) :
    Best G (move c h y) := by
  refine ⟨move_good p.good g, fun d hd => le_trans ?_ (p.least d hd)⟩
  have sub : holes (move c h y) ⊆ insert y ((holes c).erase h) := by
    intro i hi
    by_cases a : i = h
    · subst i
      simp [g.2.1] at hi
    by_cases b : i = y
    · simp [b]
    simp [b, a, ← away (c := c) a b, mem_holes.mp hi]
  have lt := card_erase_add_one (mem_holes.mpr u)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans lt.le)

omit [Fintype V] in
lemma reverse (p : Proper G c) (g : Gives G c y h) : Gives G (move c h y) h y := by
  refine ⟨g.1.symm, by simpa using g.2.1, ?_⟩
  intro i yi e
  by_contra a
  rw [away a yi.ne.symm, at_h] at e
  exact p yi g.2.1 e.symm

omit [Fintype V] in
lemma undo (u : c h = none) (e : h ≠ y) : move (move c h y) y h = c := by
  funext i
  by_cases a : i = y
  · simp [a]
  by_cases b : i = h
  · simp [b, at_y e.symm, u]
  rw [away a b, away b a]

omit [Fintype V] in
lemma keep (g : Gives G c x z) (m : Gives G c y h) (b : x ≠ h) (d : x ≠ y)
    (ok : G.Adj z h → c y ≠ c x) : Gives G (move c h y) x z := by
  rw [Gives, away b d]
  refine ⟨g.1, g.2.1, fun i zi eq => ?_⟩
  by_cases a : i = h
  · subst i
    rw [at_h] at eq
    exact (ok zi eq).elim
  by_cases e : i = y
  · subst i
    rw [at_y m.1.ne] at eq
    exact (g.2.1 eq.symm).elim
  rw [away a e] at eq
  exact g.2.2 i zi eq

lemma recipients_adj (p : Best G c) (u : c h = none) (v : c j = none)
    (g : Gives G c y h) (l : Gives G c y j) (ne : h ≠ j) : G.Adj h j := by
  by_contra bad
  have q := move_best p u g
  have jy : j ≠ y := fun e => l.2.1 (e ▸ v)
  obtain ⟨d, hd, lt⟩ := fresh q.good ((away ne.symm jy).trans v) g.2.1 (by
    intro i ji
    have ih : i ≠ h := fun e => bad (e ▸ ji.symm)
    by_cases e : i = y
    · subst i
      rw [at_y g.1.ne]
      exact g.2.1.symm
    rw [away ih e]
    exact fun eq => e (l.2.2 i ji eq))
  exact lt.not_ge (q.least d hd)

/-- Two distinct recipients let us expose both donors as blanks. -/
lemma double (p : Best G c) (u : c h = none) (v : c j = none)
    (g : Gives G c y h) (l : Gives G c z j) (ne : h ≠ j) (yz : y ≠ z)
    (a : Gives G c x y) (b : Gives G c x z)
    (ay : c y ≠ c x) (az : c z ≠ c x)
    (ok : G.Adj j h → c y ≠ c z) : G.Adj y z := by
  have xh : x ≠ h := fun e => a.2.1 (e.symm ▸ u)
  have xj : x ≠ j := fun e => a.2.1 (e.symm ▸ v)
  have zh : z ≠ h := fun e => l.2.1 (e.symm ▸ u)
  have yj : y ≠ j := fun e => g.2.1 (e.symm ▸ v)
  have r := keep l g zh yz.symm ok
  have s := keep a g xh a.1.ne.symm (fun _ => ay)
  have t := keep b g xh a.1.ne.symm (fun _ => ay)
  have f : move c h y z ≠ move c h y x := by
    rwa [away zh yz.symm, away xh a.1.ne.symm]
  exact recipients_adj (move_best (move_best p u g) ((away ne.symm yj.symm).trans v) r)
    ((away yj yz).trans (at_y g.1.ne)) (at_y l.1.ne)
    (keep s r xj b.1.ne.symm (fun _ => f)) (keep t r xj b.1.ne.symm (fun _ => f)) yz

def nbr (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)
@[simp] lemma mem_nbr : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]
def free (c : V → Option C) (W : Finset V) (h : V) := c h = none ∧ h ∉ W
def R (G : SimpleGraph V) (c : V → Option C) (W : Finset V) (x : V) :=
  univ.filter (fun h => free c W h ∧ Gives G c x h)
variable {W : Finset V}
@[simp] lemma mem_R : h ∈ R G c W x ↔ free c W h ∧ Gives G c x h := by simp [R]
lemma R_sub : R G c W x ⊆ nbr G x :=
  fun _ e => mem_nbr.mpr (mem_R.mp e).2.1.symm
def Ds (G : SimpleGraph V) (c : V → Option C) (h : V) :=
  univ.filter (fun y => Gives G c y h)
@[simp] lemma mem_Ds : y ∈ Ds G c h ↔ Gives G c y h := by simp [Ds]

end Reed
