module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Tapes.Curve
public import Tapes.Widths

/-! Vanishing-ideal formulation of geometric border rank. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent
open Polynomial
variable {K A B D : Type} [Field K]

def rankLE (r : ℕ) (u : A × B × D → K) :=
  ∃ L : List ((A → K) × (B → K) × (D → K)), L.length ≤ r ∧
    ∀ i, u i = (L.map fun p => p.1 i.1 * p.2.1 i.2.1 * p.2.2 i.2.2).sum

def borderLE (r : ℕ) (u : A × B × D → K) :=
  ∀ P : MvPolynomial (A × B × D) K,
    (∀ v, rankLE r v → MvPolynomial.eval v P = 0) → MvPolynomial.eval u P = 0

theorem polynomialClosure [Infinite K] (r : ℕ) (f : A × B × D → K[X])
    (h : ∀ t : K, t ≠ 0 → rankLE r (fun i => eval t (f i))) :
    borderLE r (fun i => eval 0 (f i)) := by
  intro P van
  let g := MvPolynomial.eval₂Hom C f P
  have E (t : K) : eval t g = MvPolynomial.eval (fun i => eval t (f i)) P := by
    change evalRingHom t _ = _
    unfold g
    rw [MvPolynomial.map_eval₂Hom]
    have eq : (evalRingHom t).comp (C : K →+* K[X]) = RingHom.id K := by
      ext; simp
    rw [eq]
    rfl
  have zero : g = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    exact (E t).trans (van _ (h t ht.2))
  rw [← E,zero,eval_zero]

/-- Pullback by any three input charts, including the coordinate vectors
of the matrix spaces. The only infinitude requirement is on the test field. -/
theorem geometric [Infinite K] {T : Tape} {n : ℕ} {m : Bool} (h : valid T n m = true)
    (x : A → ℕ → K) (y : B → ℕ → K) (z : D → ℕ → K) :
    borderLE (if m then 3*n-1 else 3*n+1)
      (fun i : A × B × D => matrix n m (x i.1) (y i.2.1) (z i.2.2)) := by
  let f := fun i : A × B × D => curve T n m (x i.1) (y i.2.1) (z i.2.2)
  suffices H : borderLE (if m then 3*n-1 else 3*n+1) (fun i => eval 0 (f i)) by
    simpa only [f,atZero] using H
  apply polynomialClosure
  intro t ht
  let entry (p : Term) := ((fun a => linear t (x a) p.1),
    (fun b => linear t (y b) p.2.1),fun d => linear t (z d) p.2.2)
  refine ⟨T.map entry,?_,fun i => ?_⟩
  · have H := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
    rw [List.length_map]
    exact (beq_iff_eq.mp H).le
  rw [List.map_map]
  exact offZero h t ht _ _ _

def basis (K : Type) [Field K] {a b : ℕ} (p : Fin a × Fin b) (i : ℕ) : K :=
  if 10*(p.1.val+1)+(p.2.val+1) = i then 1 else 0

abbrev Cell (n : ℕ) := (Fin 2 × Fin n) × (Fin n × Fin 2) × (Fin 2 × Fin 2)

def mm (K : Type) [Field K] (n : ℕ) (m : Bool) (i : Cell n) :=
  matrix n m (basis K i.1) (basis K i.2.1) (basis K i.2.2)

theorem certified (n : ℕ) (m : Bool) (hn : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    ∃ T, valid T n m = true := by
  cases m
  · simp only [Bool.false_eq_true,ite_false] at hu
    have H : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,full1⟩
    · exact ⟨_,full2⟩
    · exact ⟨_,full3⟩
    · exact ⟨_,full4⟩
    · exact ⟨_,full5⟩
    · exact ⟨_,full6⟩
    exact ⟨_,full7⟩
  simp only [ite_true] at hu
  have H : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases H with rfl|rfl|rfl|rfl
  · exact ⟨_,corner1Valid⟩
  · exact ⟨_,corner2Valid⟩
  · exact ⟨_,corner3Valid⟩
  exact ⟨_,corner4Valid⟩

theorem throughSeven (K : Type) [Field K] [Infinite K] (n : ℕ) (m : Bool)
    (hn : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    borderLE (if m then 3*n-1 else 3*n+1) (mm K n m) := by
  obtain ⟨T,h⟩ := certified n m hn hu
  exact geometric h (basis K) (basis K) (basis K)

def isSlot {n : ℕ} (i : Cell n) (w : Key) : Bool :=
  10*(i.1.1.val+1)+(i.1.2.val+1) == w.a &&
  10*(i.2.1.1.val+1)+(i.2.1.2.val+1) == w.b &&
  10*(i.2.2.1.val+1)+(i.2.2.2.val+1) == w.c

def entry {n : ℕ} (m : Bool) (i : Cell n) : Bool :=
  i.1.1 == i.2.2.1 && i.1.2 == i.2.1.1 && i.2.1.2 == i.2.2.2 &&
    !(m && i.1.1.val == 0 && i.1.2.val == 0)

def correct (n : ℕ) (m : Bool) : Prop :=
  ∀ i : Cell n, ((target n m).filter (isSlot i)).length = if entry m i then 1 else 0

instance (n : ℕ) (m : Bool) : Decidable (correct n m) := by unfold correct; infer_instance

set_option maxHeartbeats 6000000 in
theorem coordinates : correct 1 true ∧ correct 2 true ∧ correct 3 true ∧ correct 4 true ∧
    correct 1 false ∧ correct 2 false ∧ correct 3 false ∧ correct 4 false ∧
    correct 5 false ∧ correct 6 false ∧ correct 7 false := by decide +kernel

theorem mmEntry (K : Type) [Field K] (n : ℕ) (m : Bool) (hn : 1 ≤ n)
    (hu : n ≤ if m then 4 else 7) (i : Cell n) :
    mm K n m i = if entry m i then 1 else 0 := by
  have H : correct n m := by
    obtain ⟨a,b,c,d,e,f,g,h,j,k,l⟩ := coordinates
    cases m <;> simp at hu <;> interval_cases n <;> assumption
  have val (L : List Key) :
      (L.map (mon (basis K i.1) (basis K i.2.1) (basis K i.2.2))).sum =
        ((L.filter (isSlot i)).length : K) := by
    induction L with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases hw : isSlot i w
      · simp [hw,mon,basis,show 10*(i.1.1.val+1)+(i.1.2.val+1) = w.a from by
          simp [isSlot] at hw; exact hw.1.1,
          show 10*(i.2.1.1.val+1)+(i.2.1.2.val+1) = w.b from by
          simp [isSlot] at hw; exact hw.1.2,
          show 10*(i.2.2.1.val+1)+(i.2.2.2.val+1) = w.c from by
          simp [isSlot] at hw; exact hw.2,add_comm]
      rw [ite_eq_right hw]
      simp [isSlot] at hw
      simp [mon,basis,← ite_and]
      exact fun c b a => hw a b c
  unfold mm matrix
  rw [val,H i]
  split <;> simp

/-- For any base field, including finite fields, test polynomial equations
after extending the literal multiplication tensor to its algebraic closure. -/
theorem everyField (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hn : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    borderLE (if m then 3*n-1 else 3*n+1) (mm (AlgebraicClosure K) n m) :=
  throughSeven (AlgebraicClosure K) n m hn hu

end Tapes.Laurent
