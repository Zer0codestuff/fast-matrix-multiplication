import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Exact ordinary matrix multiplication, as literal Brent coefficient identities.
The full lower bound 22 is a research target, not an asserted theorem. -/
open scoped BigOperators
namespace M3Foundation
universe u v w z
variable (K : Type u) [Field K]
/-- A tape of literal simple summands for the trilinear trace tensor. -/
structure MatrixTape (P Q S I : Type*) where
  U : I → Matrix P Q K
  V : I → Matrix Q S K
  W : I → Matrix S P K
variable {K} {P Q S I : Type*} [Fintype I]

/-- Every canonical coefficient of the target is prescribed; this is an
ordinary rank decomposition, without border degeneration or functional
agreement over just the base-field input points. -/
def MatrixTape.BrentExact (T : MatrixTape K P Q S I) : Prop := by
  classical
  exact ∀ p q q' s s' p',
    (∑ i, T.U i p q * T.V i q' s * T.W i s' p') =
      if p = p' ∧ q = q' ∧ s = s' then 1 else 0

def MatrixTape.rotate (T : MatrixTape K P Q S I) : MatrixTape K Q S P I :=
  ⟨T.V, T.W, T.U⟩

def MatrixTape.reverse (T : MatrixTape K P Q S I) : MatrixTape K P S Q I :=
  ⟨fun i => (T.W i).transpose, fun i => (T.V i).transpose, fun i => (T.U i).transpose⟩

theorem MatrixTape.BrentExact.rotate {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    T.rotate.BrentExact := by
  classical
  intro q s s' p p' q'
  have hh := h p' q' q s s' p
  simpa [MatrixTape.rotate, mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm,
    eq_comm] using hh

theorem MatrixTape.BrentExact.reverse {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    T.reverse.BrentExact := by
  classical
  intro p s s' q q' p'
  have hh := h p' q' q s' s p
  simpa [MatrixTape.reverse, mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm,
    eq_comm] using hh

/-- Scalar extension preserves every literal Brent identity, regardless of
characteristic. -/
def MatrixTape.map {L : Type*} [Field L] (f : K →+* L)
    (T : MatrixTape K P Q S I) : MatrixTape L P Q S I :=
  ⟨fun i => (T.U i).map f, fun i => (T.V i).map f, fun i => (T.W i).map f⟩

theorem MatrixTape.BrentExact.map {L : Type*} [Field L] (f : K →+* L)
    {T : MatrixTape K P Q S I} (h : T.BrentExact) : (T.map f).BrentExact := by
  classical
  intro p q q' s s' p'
  have hh := congrArg f (h p q q' s s' p')
  by_cases he : p = p' ∧ q = q' ∧ s = s'
  · simpa [MatrixTape.map, he, map_sum, map_mul] using hh
  · simpa [MatrixTape.map, he, map_sum, map_mul] using hh

/-- Length-21 exclusion is sufficient for the all-field statement, if
independently established over the algebraic closure. -/
theorem length21_exclusion_descent
    (h : ∀ T : MatrixTape (AlgebraicClosure K) (Fin 3) (Fin 3) (Fin 3) (Fin 21),
      ¬ T.BrentExact) :
    ∀ T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21), ¬ T.BrentExact := by
  intro T ht
  exact h (T.map (algebraMap K (AlgebraicClosure K))) (ht.map _)

/-- Add one zero simple summand. -/
def MatrixTape.padOne {r : ℕ} (T : MatrixTape K P Q S (Fin r)) :
    MatrixTape K P Q S (Fin (r+1)) :=
  ⟨fun i => if h : i.val < r then T.U ⟨i.val,h⟩ else 0,
   fun i => if h : i.val < r then T.V ⟨i.val,h⟩ else 0,
   fun i => if h : i.val < r then T.W ⟨i.val,h⟩ else 0⟩

theorem MatrixTape.BrentExact.padOne {r : ℕ}
    {T : MatrixTape K P Q S (Fin r)} (h : T.BrentExact) :
    T.padOne.BrentExact := by
  classical
  intro p q q' s s' p'
  rw [Fin.sum_univ_castSucc]
  simpa [MatrixTape.padOne, Fin.castSucc, Fin.last] using h p q q' s s' p'

/-- A length-21 exclusion also excludes every shorter ordinary tape. -/
theorem MatrixTape.BrentExact.padTo {r n : ℕ} (hn : r ≤ n)
    {T : MatrixTape K P Q S (Fin r)} (h : T.BrentExact) :
    ∃ T' : MatrixTape K P Q S (Fin n), T'.BrentExact := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨T,h⟩
  | succ n hn ih =>
    obtain ⟨T',h'⟩ := ih
    exact ⟨T'.padOne,h'.padOne⟩

theorem rank_atLeast22_of_length21
    (h : ∀ T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21), ¬T.BrentExact)
    (r : ℕ) (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin r)) (hT : T.BrentExact) :
    22 ≤ r := by
  by_contra! hr
  have hle : r ≤ 21 := by omega
  obtain ⟨T',h'⟩ := hT.padTo hle
  exact h T' h'

/-- The output test coefficient (literal trace contraction). -/
def MatrixTape.gamma [Fintype P] [Fintype S] (T : MatrixTape K P Q S I)
    (C : Matrix P S K) (i : I) : K := ∑ p, ∑ s, C p s * T.W i s p

/-- Native slice identity, in physical coordinates. It is the common
starting identity for all support, point-capacity, and plane arguments. -/
theorem MatrixTape.BrentExact.slice [DecidableEq Q] [Fintype P] [Fintype S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Matrix P S K) (p : P) (q q' : Q) (s : S) :
    (∑ i, T.gamma C i * T.U i p q * T.V i q' s) =
      if q = q' then C p s else 0 := by
  classical
  calc
    (∑ i, T.gamma C i * T.U i p q * T.V i q' s) =
        ∑ i, ∑ a, ∑ b, C a b * (T.U i p q * T.V i q' s * T.W i b a) := by
      simp only [MatrixTape.gamma, Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext a
      congr 1
      funext b
      ring
    _ = ∑ a, ∑ b, C a b * (∑ i, T.U i p q * T.V i q' s * T.W i b a) := by
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [h p q q' s]
      by_cases e : q = q'
      · subst q'
        simp [mul_ite, ite_and]
      · simp [e]

/-- Native column in the flattened second factor, from one physical test row. -/
noncomputable def rowLane (q : Q) (r : S → K) : Matrix Q S K := by
  classical
  exact fun q' s => if q = q' then r s else 0

/-- The literal second bank on the support of a test contains every native
row lane. No minimality or later capacity theorem is used. -/
theorem MatrixTape.BrentExact.rowLane_mem [Fintype P] [Fintype S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (C : Matrix P S K) (hs : ∀ i ∉ G, T.gamma C i = 0)
    (p : P) (q : Q) :
    rowLane q (C p) ∈ Submodule.span K (Set.range fun i : {i // i ∈ G} => T.V i) := by
  classical
  let M := Submodule.span K (Set.range fun i : {i // i ∈ G} => T.V i)
  have he : (∑ i, (T.gamma C i * T.U i p q) • T.V i) = rowLane q (C p) := by
    ext q' s
    simpa [rowLane, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h.slice C p q q' s
  rw [← he]
  apply M.sum_mem
  intro i hi
  by_cases hg : i ∈ G
  · exact M.smul_mem _ (Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩)
  · rw [hs i hg, zero_mul, zero_smul]
    exact M.zero_mem

/-- Independent row directions stay independent in each disjoint native lane. -/
theorem rowLane_independent [Fintype Q] {J : Type*} [Fintype J]
    {r : J → (S → K)} (hr : LinearIndependent K r) :
    LinearIndependent K (fun a : Q × J => rowLane a.1 (r a.2)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro g hg a
  apply hr (fun j => g (a.1,j)) _ a.2
  ext s
  have hh := congrFun (congrFun hg a.1) s
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rowLane, Matrix.zero_apply, mul_ite, mul_zero] at hh
  simpa [Pi.smul_apply, smul_eq_mul, eq_comm, Finset.sum_ite_irrel] using hh

/-- Native flattening support lower bound: h independent test rows on a
label bank require at least (inner dimension)*h actual labels. -/
theorem MatrixTape.BrentExact.native_row_mass
    [Fintype P] [Fintype Q] [Fintype S] {J : Type*} [Fintype J]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (G : Finset I)
    (C : J → Matrix P S K) (p : J → P)
    (hs : ∀ j i, i ∉ G → T.gamma (C j) i = 0)
    (hr : LinearIndependent K (fun j => C j (p j))) :
    Fintype.card Q * Fintype.card J ≤ G.card := by
  classical
  let M := Submodule.span K (Set.range fun i : {i // i ∈ G} => T.V i)
  let v : Q × J → M := fun a =>
    ⟨rowLane a.1 (C a.2 (p a.2)), h.rowLane_mem G (C a.2) (fun i hi => hs a.2 i hi) _ _⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp M.subtype
    exact rowLane_independent hr
  have hm := hv.fintype_card_le_finrank
  have hG : Module.finrank K M ≤ G.card := by
    change (Set.range (fun i : {i // i ∈ G} => T.V i)).finrank K ≤ G.card
    simpa using (finrank_range_le_card (R := K) (fun i : {i // i ∈ G} => T.V i))
  exact (by simpa [Fintype.card_prod] using hm.trans hG)

#print axioms rank_atLeast22_of_length21
#print axioms MatrixTape.BrentExact.padOne
#print axioms MatrixTape.BrentExact.padTo
#print axioms MatrixTape.BrentExact.slice
#print axioms MatrixTape.BrentExact.rowLane_mem
#print axioms MatrixTape.BrentExact.native_row_mass
#print axioms MatrixTape.BrentExact.rotate
#print axioms MatrixTape.BrentExact.reverse
#print axioms MatrixTape.BrentExact.map
#print axioms length21_exclusion_descent
end M3Foundation
