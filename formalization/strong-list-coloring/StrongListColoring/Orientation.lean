module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Signs, orientations and spanning Eulerian subgraphs. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open Finset MvPolynomial
open scoped Classical

variable {V E : Type*}

def graphPoly (R : Type*) [CommRing R] (s : Finset E) (D : E → V × V) :
    MvPolynomial V R := ∏ e ∈ s, (X (D e).1 - X (D e).2)

def counts (s : Finset E) (a : E → V) : V →₀ ℕ := ∑ e ∈ s, Finsupp.single (a e) 1

theorem counts_apply (s : Finset E) (a : E → V) (x : V) :
    counts s a x = #{e ∈ s | x = a e} := by
  simp [counts, Finsupp.single_apply, sum_boole]

def outDeg (s : Finset E) (D : E → V × V) := counts s (fun e => (D e).1)
def inDeg (s : Finset E) (D : E → V × V) := counts s (fun e => (D e).2)

def eulerian (s : Finset E) (D : E → V × V) :=
  s.powerset.filter fun t => outDeg t D = inDeg t D

def EE (s : Finset E) (D : E → V × V) := #{t ∈ eulerian s D | Even t.card}
def EO (s : Finset E) (D : E → V × V) := #{t ∈ eulerian s D | ¬ Even t.card}

def reverseAt (D : E → V × V) (t : Finset E) (e : E) :=
  if e ∈ t then (D e).swap else D e

theorem coeff_graphPoly (s : Finset E) (D : E → V × V) (d : V →₀ ℕ) :
    (graphPoly ℤ s D).coeff d =
      ∑ t ∈ s.powerset, if d = outDeg (s \ t) D + inDeg t D then (-1 : ℤ) ^ t.card else 0 := by
  have hx (a : E → V) (u : Finset E) :
      (∏ i ∈ u, X (a i) : MvPolynomial V ℤ) = monomial (counts u a) 1 :=
    (monomial_sum_one u _).symm
  unfold graphPoly
  rw [prod_sub (fun e => X (D e).1) (fun e => X (D e).2), coeff_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc, hx (fun e => (D e).1), hx (fun e => (D e).2), monomial_mul_monomial,
    show (-1 : MvPolynomial V ℤ) ^ t.card = C ((-1 : ℤ) ^ t.card) by simp,
    C_mul_monomial, coeff_monomial, mul_one, mul_one]
  rfl

/-- Alon and Tarsi's signed count, relative to the chosen orientation. -/
theorem alonTarsiIdentity (s : Finset E) (D : E → V × V) :
    (graphPoly ℤ s D).coeff (outDeg s D) = (EE s D : ℤ) - EO s D := by
  rw [coeff_graphPoly]
  have h : ∀ t ∈ s.powerset, outDeg s D = outDeg (s \ t) D + inDeg t D ↔
      outDeg t D = inDeg t D := by
    intro t ht
    have hh : outDeg (s \ t) D + outDeg t D = outDeg s D := sum_sdiff (mem_powerset.mp ht)
    rw [← hh, add_right_inj]
  unfold EE EO
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib, eulerian, sum_filter]
  refine sum_congr rfl fun t ht => ?_
  simp only [h t ht, neg_one_pow_eq_ite]
  by_cases he : Even t.card <;> simp [he]

theorem reverse_outDeg (s t : Finset E) (D : E → V × V) (ht : t ⊆ s) :
    outDeg s (reverseAt D t) = outDeg (s \ t) D + inDeg t D := by
  unfold outDeg inDeg counts
  rw [← sum_sdiff ht (f := fun e => Finsupp.single (reverseAt D t e).1 (1 : ℕ))]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun e he => by simp [reverseAt, (mem_sdiff.mp he).2])
    (sum_congr rfl fun e he => by simp [reverseAt, he])

theorem reverse_graphPoly (s t : Finset E) (D : E → V × V) (ht : t ⊆ s) :
    graphPoly ℤ s (reverseAt D t) = C ((-1 : ℤ) ^ t.card) * graphPoly ℤ s D := by
  have h (e : E) : (X (reverseAt D t e).1 - X (reverseAt D t e).2 : MvPolynomial V ℤ) =
      (if e ∈ t then -1 else 1) * (X (D e).1 - X (D e).2) := by
    by_cases he : e ∈ t <;> simp [he, reverseAt]
  simp_rw [graphPoly, h, prod_mul_distrib]
  rw [← prod_filter, show s.filter (· ∈ t) = t by ext e; simp; exact fun h => ht h,
    prod_const, map_pow, map_neg, map_one]

/-- Every nonzero coefficient gives an actual orientation with unequal counts. -/
theorem alonTarsiOrientation (s : Finset E) (D : E → V × V) (d : V →₀ ℕ)
    (hd : (graphPoly ℤ s D).coeff d ≠ 0) :
    ∃ t ⊆ s, outDeg s (reverseAt D t) = d ∧ EE s (reverseAt D t) ≠ EO s (reverseAt D t) := by
  have h := hd
  rw [coeff_graphPoly] at h
  obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hsub := mem_powerset.mp ht
  have hdeg : outDeg s (reverseAt D t) = d := by
    rw [reverse_outDeg _ _ _ hsub]
    split at hne
    · exact ‹d = _›.symm
    · contradiction
  refine ⟨t, hsub, hdeg, fun he => ?_⟩
  have heq := alonTarsiIdentity s (reverseAt D t)
  rw [hdeg, reverse_graphPoly _ _ _ hsub, coeff_C_mul, he, sub_self] at heq
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd heq

theorem graphPoly_homogeneous (R : Type*) [CommRing R] (s : Finset E) (D : E → V × V) :
    (graphPoly R s D).IsHomogeneous s.card := by
  simpa [graphPoly] using IsHomogeneous.prod s
    (fun e => X (D e).1 - X (D e).2 : E → MvPolynomial V R) (fun _ => 1)
    (fun e _ => (isHomogeneous_X R _).sub (isHomogeneous_X R _))

end StrongListColoring
