module
public import Tapes.Cut

/-! Separation of product labels and isolation of a single source term. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

abbrev Tri := Fin 3
theorem tri_cases (t : Tri) : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> decide
theorem three {i j : Tri} (h : i ≠ j) : ∃ k : Tri, k ≠ i ∧ k ≠ j := by
  revert i j
  decide
theorem exhaust {i j k : Tri} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : Tri) : u = i ∨ u = j ∨ u = k := by
  revert i j k u
  decide

def Sound (A : Site K V T) := ∀ t, A.tag t ≠ 0
def Distinct (A : Site K V T) := ∀ i j, i ≠ j → Apart K (A.tag i) (A.tag j)
def Off (A : Site K V T) (s : T) :=
  ∀ i j, i ≠ s → j ≠ s → i ≠ j → Apart K (A.tag i) (A.tag j)
def Solo (A : Site K V T) (s : T) :=
  ∀ i, i ≠ s → Apart K (A.tag i) (A.tag s)
def High (A : Site K V T) (s : T) (a : Form K V) :=
  ∀ i, a (A.tag i) = if s = i then 1 else 0
def Named (A : Site K V T) (s : T) := ∃ a, High A s a
def Repeat (A : Site K V T) (s : T) :=
  Named A s ∧ ∀ i j, i ≠ s → j ≠ s → ¬ Apart K (A.tag i) (A.tag j)

theorem Distinct.off (h : Distinct A) (s : T) : Off A s :=
  fun i j _ _ e => h i j e
theorem Distinct.solo (h : Distinct A) (s : T) : Solo A s := fun i e => h i s e
theorem Named.solo {s : T} (h : Named A s) (ha : Sound A) : Solo A s := by
  obtain ⟨a,h⟩ := h
  intro i hi
  apply Apart.flip _ (ha i)
  intro e
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp e
  have E := congrArg a hz
  simp [h i,h s,Ne.symm hi] at E

theorem Free.flip (h : Free A B) : Free B A := by
  intro s
  obtain ⟨a,b,h⟩ := h s
  exact ⟨b,a,fun t => (mul_comm _ _).trans (h t)⟩

theorem Distinct.free {A B : Site K V Tri} (ha : Distinct A) (hb : Sound B)
    (hn : ¬Scalar B) : Free A B := by
  intro s
  obtain ⟨r,hr⟩ : ∃ r, Apart K (B.tag s) (B.tag r) := by
    by_contra! h
    exact hn ⟨B.tag s,fun t => notApart (fun e => h t (e.flip (hb s)))⟩
  have hr' : r ≠ s := fun e => hr (e ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨u,ur,us⟩ := three hr'
  obtain ⟨a,hs,hu⟩ := (ha s u us.symm).read
  obtain ⟨b,hs',hrb⟩ := hr.read
  refine ⟨a,b,fun t => ?_⟩
  rcases exhaust hr' ur.symm us.symm t with rfl|rfl|rfl <;> simp [*,Ne.symm hr',Ne.symm us]

theorem markedFree {A B : Site K V Tri} {s : Tri} (ha : Named A s) (asnd : Sound A)
    (hb : Off B s) (bsnd : Sound B) : Free A B := by
  intro u
  by_cases hu : u = s
  · subst u
    obtain ⟨a,h⟩ := ha
    obtain ⟨b,hb⟩ := read_one (K:=K) (bsnd s)
    refine ⟨a,b,fun t => ?_⟩
    rw [h]; split <;> simp_all
  obtain ⟨v,hv,vs⟩ := three hu
  obtain ⟨a,hau,has⟩ := (ha.solo asnd u hu).read
  obtain ⟨b,hbu,hbv⟩ := (hb u v hu vs hv.symm).read
  refine ⟨a,b,fun t => ?_⟩
  rcases exhaust hu hv.symm vs.symm t with rfl|rfl|rfl <;> simp_all
  grind

theorem Repeat.off {A : Site K V Tri} {s t : Tri} (h : Repeat A s) (ha : Sound A)
    (hst : s ≠ t) : Off A t := by
  intro i j hi hj hij
  rcases exhaust hi hij hj.symm s with e|e|e
  · subst i
    exact (h.1.solo ha j hij.symm).flip (ha s)
  · contradiction
  · subst j
    exact h.1.solo ha i hij

theorem noOne [Fintype T] [IsAlgClosed K] (h : Works A B C D)
    {a b c d : Form K V} (hne : tally A B C D a b c d ≠ 0) (t : T)
    (hz : ∀ u, u ≠ t → ∀ i j k l,
     loop (A.run u a i) (B.run u b j) (C.run u c k) (D.run u d l) = 0) : False := by
  apply noPlain (A:=A.run t a) (B:=B.run t b) (C:=C.run t c) (D:=D.run t d) hne
  intro i j k l
  rw [← h a b c d i j k l, sum_eq_single t (fun u _ hu => hz u hu i j k l) (by simp)]

theorem tally_pick [Fintype T] {s : T} {a b : Form K V} (p : Pick A B s a b)
    (c d : Form K V) : tally A B C D a b c d = c (C.tag s) * d (D.tag s) := by
  unfold tally
  simp_rw [p _]
  simp

end Tapes.Cycle
