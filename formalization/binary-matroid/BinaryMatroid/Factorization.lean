/-
Adapted from Sebastian Pokutta, Extended formulations: the core, CC BY 4.0.
https://lemmata.iol.berlin/abs/2612.00001
https://creativecommons.org/licenses/by/4.0/
Local port to Lean 4.38. Modules combined and restricted to the factorization proof.
-/
module

public import BinaryMatroid.SDPFarkas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonnegative factorizations and ranks

A matrix is a function of a row index in `I` and a column index in `J`; neither index type has to
be finite. Factorizations go through a finite index type `κ`, and ranks count its elements. A rank
is `⊤` when no factorization exists, for instance for a matrix with a negative entry.
-/

namespace BinaryMatroid.Lifts

variable {I J κ : Type*} [Fintype κ]

/-- `T` and `U` form a **nonnegative factorization** of `M`: both are entrywise nonnegative and
`M = T U`, that is, `M i j = ∑ k, T i k * U k j`. The number of elements of `κ` is the size of the
factorization. -/
def IsNonnegFactorization (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) : Prop :=
  (∀ i k, 0 ≤ T i k) ∧ (∀ k j, 0 ≤ U k j) ∧ ∀ i j, M i j = ∑ k, T i k * U k j

/-- `T`, `U` and the shift `μ` form an **LP factorization** of `M`: they are entrywise
nonnegative and `M = T U + μ 𝟙ᵀ`, that is, `M i j = ∑ k, T i k * U k j + μ i`. The shift adds the
same nonnegative number to all entries of a row and does not count towards the size. -/
def IsLPFactorization (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ)
    (μ : I → ℝ) : Prop :=
  (∀ i k, 0 ≤ T i k) ∧ (∀ k j, 0 ≤ U k j) ∧ (∀ i, 0 ≤ μ i) ∧
    ∀ i j, M i j = ∑ k, T i k * U k j + μ i

/-- The **nonnegative rank** of `M`: the least size of a nonnegative factorization of `M`, and
`⊤` if there is none. -/
noncomputable def nonnegRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ),
    IsNonnegFactorization M T U), (r : ℕ∞)

/-- The **LP rank** of `M`: the least size of an LP factorization of `M`, and `⊤` if there is
none. -/
noncomputable def lpRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
    IsLPFactorization M T U μ), (r : ℕ∞)

end BinaryMatroid.Lifts

/-!
# Polyhedra and LP formulations of a matrix

A polyhedron is cut out of an affine subspace by finitely many affine inequalities; the equations
of the subspace are free, and only the inequalities count. An LP formulation of a matrix realizes
its columns by points of a polyhedron and its rows by affine functions that are nonnegative on
the polyhedron.
-/

namespace BinaryMatroid.Lifts

variable {I J κ F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The **polyhedron** cut out of the affine subspace `L` by the inequalities `0 ≤ s k x`. -/
def polyhedron (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) : Set F :=
  {x | x ∈ L ∧ ∀ k, 0 ≤ s k x}

/-- An **LP formulation** of the matrix `M`: the points `p j` lie in the polyhedron
`polyhedron L s`, the affine functions `w i` are nonnegative on it, and `w i (p j) = M i j`. Its
size is the number of inequalities, the number of elements of `κ`. -/
def IsLPFormulation (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) : Prop :=
  (∀ j, p j ∈ polyhedron L s) ∧ (∀ i, ∀ x ∈ polyhedron L s, 0 ≤ w i x) ∧
    ∀ i j, w i (p j) = M i j

/-- The `k`-th coordinate, as an affine function on `κ → ℝ`. -/
def coord (k : κ) : (κ → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ).toAffineMap

/-- The affine function `x ↦ ∑ k, c k * x k + c₀` on `κ → ℝ`. -/
def affineForm [Fintype κ] (c : κ → ℝ) (c₀ : ℝ) : (κ → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ k, c k • (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ (κ → ℝ) c₀

end BinaryMatroid.Lifts

/-!
# Extensions of sets and extension complexity

An extension of a set `P` is a polyhedron in another space together with an affine map whose image
of the polyhedron is `P`. Its size is the number of inequalities of the polyhedron; equations are
free. The extension complexity of `P` is the least size of an extension of `P`.
-/

namespace BinaryMatroid.Lifts

variable {E F I J κ ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The **slack matrix** of the points `v j` with respect to the affine functions `h i`: its entry
at `(i, j)` is `h i (v j)`. For `h i x = b i - ⟨a i, x⟩` this is the slack of the point `v j` in
the inequality `⟨a i, x⟩ ≤ b i`. -/
def slackMatrix (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) : Matrix I J ℝ :=
  fun i j => h i (v j)

/-- The affine subspace of the common zeros of a family of affine functions. -/
def zeroLocus (g : ι → F →ᵃ[ℝ] ℝ) : AffineSubspace ℝ F where
  carrier := {x | ∀ i, g i x = 0}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ h₁ h₂ h₃ i
    have e₁ := h₁ i
    have e₂ := h₂ i
    have e₃ := h₃ i
    rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, e₁, e₂, e₃]
    simp

/-- The polyhedron `polyhedron L s` with the affine map `π` is an **extension** of the set `P`:
the image of the polyhedron under `π` is `P`. Its size is the number of inequalities, the number
of elements of `κ`. -/
def IsExtension (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] E) : Prop :=
  π '' polyhedron L s = P

/-- The set `P` has an extension with `r` inequalities, in some `ℝ^d`. -/
def HasExtension (P : Set E) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (π : (Fin d → ℝ) →ᵃ[ℝ] E), IsExtension P L s π

/-- The **extension complexity** of the set `P`: the least number of inequalities of an extension
of `P`, and `⊤` if `P` has no extension. -/
noncomputable def xc (P : Set E) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasExtension P r), (r : ℕ∞)

/-- The **extension complexity of a pair** `P ⊆ Q`: the least extension complexity of a set `K`
with `P ⊆ K ⊆ Q`. -/
noncomputable def xcPair (P Q : Set E) : ℕ∞ :=
  ⨅ (K : Set E) (_ : P ⊆ K ∧ K ⊆ Q), xc K

/-- The equation `h i x = ∑ k, T i k * y k + μ i` in the variables `(x, y)`, as an affine function
that vanishes on its solutions. -/
def liftEq [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ) (μ : I → ℝ) (i : I) :
    (E × (κ → ℝ)) →ᵃ[ℝ] ℝ :=
  (h i).comp AffineMap.fst - (affineForm (T i) (μ i)).comp AffineMap.snd

/-- The **relaxation defined by a factorization**: the set of all `x` for which some `y ≥ 0`
satisfies `h i x = ∑ k, T i k * y k + μ i` for all `i`. -/
def factorRelaxation [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ) (μ : I → ℝ) : Set E :=
  {x | ∃ y : κ → ℝ, (∀ k, 0 ≤ y k) ∧ ∀ i, h i x = ∑ k, T i k * y k + μ i}

end BinaryMatroid.Lifts

/-!
# Semidefinite factorizations, formulations and extensions

The semidefinite counterparts of the notions of the linear side. A factorization writes the
entries of a matrix as traces of products of positive semidefinite matrices of a fixed size; a
spectrahedron replaces the inequalities of a polyhedron by one condition, that an affine function
with values in the symmetric matrices of that size is positive semidefinite. Sizes are sizes of
these matrices.
-/

namespace BinaryMatroid.Lifts

variable {E F I J κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [Fintype κ]

/-- `A` and `B` form a **PSD factorization** of `M`: the matrices `A i` and `B j` are positive
semidefinite and `M i j = tr (A i * B j)`. The size of the factorization is the size of these
matrices, the number of elements of `κ`. -/
def IsPSDFactorization (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, M i j = (A i * B j).trace

/-- `A`, `B` and the shift `μ` form an **SDP factorization** of `M`: the matrices `A i` and `B j`
are positive semidefinite, `μ` is nonnegative and `M i j = tr (A i * B j) + μ i`. The shift does
not count towards the size. -/
def IsSDPFactorization (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ)
    (μ : I → ℝ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ (∀ i, 0 ≤ μ i) ∧
    ∀ i j, M i j = (A i * B j).trace + μ i

/-- The **PSD rank** of `M`: the least size of a PSD factorization of `M`, and `⊤` if there is
none. -/
noncomputable def psdRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
    IsPSDFactorization M A B), (r : ℕ∞)

/-- The **SDP rank** of `M`: the least size of an SDP factorization of `M`, and `⊤` if there is
none. -/
noncomputable def sdpRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ)
    (μ : I → ℝ), IsSDPFactorization M A B μ), (r : ℕ∞)

/-- The **spectrahedron** cut out of the affine subspace `L` by the condition that the matrix
`P x` is positive semidefinite, for an affine map `P` into the matrices indexed by `κ`. -/
def spectrahedron (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ) : Set F :=
  {x | x ∈ L ∧ (P x).PosSemidef}

/-- An **SDP formulation** of the matrix `M`: the points `p j` lie in the spectrahedron
`spectrahedron L P`, the affine functions `w i` are nonnegative on it, and `w i (p j) = M i j`.
Its size is the size of the matrices `P x`, the number of elements of `κ`. -/
def IsSDPFormulation (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) : Prop :=
  (∀ j, p j ∈ spectrahedron L P) ∧ (∀ i, ∀ x ∈ spectrahedron L P, 0 ≤ w i x) ∧
    ∀ i j, w i (p j) = M i j

/-- The spectrahedron `spectrahedron L P` with the affine map `π` is a **PSD extension** of the
set `S`: the image of the spectrahedron under `π` is `S`. Its size is the number of elements
of `κ`. -/
def IsPSDExtension (S : Set E) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (π : F →ᵃ[ℝ] E) : Prop :=
  π '' spectrahedron L P = S

/-- The set `S` has a PSD extension of size `r`, in some `ℝ^d`. -/
def HasPSDExtension (S : Set E) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (P : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (π : (Fin d → ℝ) →ᵃ[ℝ] E), IsPSDExtension S L P π

/-- The **semidefinite extension complexity** of the set `S`: the least size of a PSD extension
of `S`, and `⊤` if `S` has no PSD extension. -/
noncomputable def xcPSD (S : Set E) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasPSDExtension S r), (r : ℕ∞)

/-- The **semidefinite extension complexity of a pair** `S ⊆ Q`: the least semidefinite extension
complexity of a set `K` with `S ⊆ K ⊆ Q`. -/
noncomputable def xcPSDPair (S Q : Set E) : ℕ∞ :=
  ⨅ (K : Set E) (_ : S ⊆ K ∧ K ⊆ Q), xcPSD K

/-- The affine function `X ↦ tr (C * X) + c₀` on the matrices indexed by `κ`. -/
def traceForm (C : Matrix κ κ ℝ) (c₀ : ℝ) : Matrix κ κ ℝ →ᵃ[ℝ] ℝ :=
  ((Matrix.traceLinearMap κ ℝ ℝ).comp (LinearMap.mulLeft ℝ C)).toAffineMap +
    AffineMap.const ℝ (Matrix κ κ ℝ) c₀

/-- The **semidefinite relaxation defined by a factorization**: the set of all `x` for which some
positive semidefinite `Y` satisfies `h i x = tr (A i * Y) + μ i` for all `i`. -/
def psdRelaxation (h : I → E →ᵃ[ℝ] ℝ) (A : I → Matrix κ κ ℝ) (μ : I → ℝ) : Set E :=
  {x | ∃ Y : Matrix κ κ ℝ, Y.PosSemidef ∧ ∀ i, h i x = (A i * Y).trace + μ i}

end BinaryMatroid.Lifts

/-!
# Nonnegative rank and LP rank: the basic interface

Factorizations can be reindexed and padded, so the rank is at most `r` exactly when there is a
factorization indexed by `Fin r`, and a factorization with any finite index type bounds the rank
by the number of its indices. A nonnegative factorization is an LP factorization without shift,
and the shift of an LP factorization is one more nonnegative factor.
-/

namespace BinaryMatroid.Lifts

variable {I J κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M : Matrix I J ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}

/-- Comparing with `ℕ∞` through the natural numbers above. -/
theorem enat_le_of_forall_nat {a b : ℕ∞} (h : ∀ r : ℕ, b ≤ r → a ≤ r) : a ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact h n le_rfl

/-- A lower bound on a quantity with values in `ℕ∞`, in the form used in statements: if every
natural number `r` above the quantity satisfies `b ≤ r`, then every natural number below `b` is
below the quantity. -/
theorem natCast_lt_of_forall_le {x : ℕ∞} {b : ℝ} (h : ∀ r : ℕ, x ≤ r → b ≤ r) (k : ℕ)
    (hk : (k : ℝ) < b) : (k : ℕ∞) < x := by
  by_contra hx
  exact absurd (h k (not_lt.mp hx)) (not_le.mpr hk)

/-- A nonnegative factorization is an LP factorization with zero shift. -/
theorem isNonnegFactorization_iff :
    IsNonnegFactorization M T U ↔ IsLPFactorization M T U 0 := by
  simp [IsNonnegFactorization, IsLPFactorization]

/-- The entries of a matrix with an LP factorization are nonnegative. -/
theorem IsLPFactorization.nonneg (h : IsLPFactorization M T U μ) (i : I) (j : J) :
    0 ≤ M i j := by
  rw [h.2.2.2 i j]
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.2.1 k j)) (h.2.2.1 i)

/-- The entries of a matrix with a nonnegative factorization are nonnegative. -/
theorem IsNonnegFactorization.nonneg (h : IsNonnegFactorization M T U) (i : I) (j : J) :
    0 ≤ M i j :=
  (isNonnegFactorization_iff.mp h).nonneg i j

/-- An LP factorization can be reindexed along a bijection of the inner index. -/
theorem IsLPFactorization.reindex (h : IsLPFactorization M T U μ) (e : κ' ≃ κ) :
    IsLPFactorization M (fun i k => T i (e k)) (fun k j => U (e k) j) μ :=
  ⟨fun i k => h.1 i _, fun k j => h.2.1 _ j, h.2.2.1, fun i j => by
    rw [h.2.2.2 i j, Equiv.sum_comp e (fun k => T i k * U k j)]⟩

/-- An LP factorization can be padded with zero factors. -/
theorem IsLPFactorization.sumInl (h : IsLPFactorization M T U μ) :
    IsLPFactorization (κ := κ ⊕ κ') M (fun i => Sum.elim (T i) fun _ => 0)
      (fun k j => Sum.elim (fun k => U k j) (fun _ => 0) k) μ :=
  ⟨fun i k => by cases k <;> simp [h.1], fun k j => by cases k <;> simp [h.2.1], h.2.2.1,
    fun i j => by simp [Fintype.sum_sum_type, h.2.2.2 i j]⟩

/-- An LP factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsLPFactorization.exists_fin (h : IsLPFactorization M T U μ) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (T' : Matrix I (Fin r) ℝ) (U' : Matrix (Fin r) J ℝ), IsLPFactorization M T' U' μ := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨_, _, (h.sumInl (κ' := Fin (r - Fintype.card κ))).reindex
    (Fintype.equivFinOfCardEq hcard).symm⟩

/-- The LP rank is at most `r` exactly when there is an LP factorization of size `r`. -/
theorem lpRank_le_iff {r : ℕ} : lpRank M ≤ r ↔
    ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
      IsLPFactorization M T U μ := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (T : Matrix I (Fin r') ℝ) (U : Matrix (Fin r') J ℝ) (μ : I → ℝ),
        IsLPFactorization M T U μ) → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨T, U, μ, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      obtain ⟨T', U', hf'⟩ := hf.exists_fin (r := r) (by simpa using hle')
      exact hno ⟨T', U', μ, hf'⟩
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ lpRank M := le_iInf₂ hlt
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ r := h1.trans h
    have h3 : r + 1 ≤ r := by exact_mod_cast h2
    omega
  · rintro ⟨T, U, μ, hf⟩
    exact iInf₂_le r ⟨T, U, μ, hf⟩

/-- An LP factorization bounds the LP rank by its size. -/
theorem IsLPFactorization.lpRank_le (h : IsLPFactorization M T U μ) :
    lpRank M ≤ Fintype.card κ := by
  obtain ⟨T', U', h'⟩ := h.exists_fin le_rfl
  exact lpRank_le_iff.mpr ⟨T', U', μ, h'⟩

/-- A nonnegative factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsNonnegFactorization.exists_fin (h : IsNonnegFactorization M T U) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (T' : Matrix I (Fin r) ℝ) (U' : Matrix (Fin r) J ℝ), IsNonnegFactorization M T' U' := by
  obtain ⟨T', U', h'⟩ := (isNonnegFactorization_iff.mp h).exists_fin hr
  exact ⟨T', U', isNonnegFactorization_iff.mpr h'⟩

/-- The nonnegative rank is at most `r` exactly when there is a nonnegative factorization of
size `r`. -/
theorem nonnegRank_le_iff {r : ℕ} : nonnegRank M ≤ r ↔
    ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ), IsNonnegFactorization M T U := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (T : Matrix I (Fin r') ℝ) (U : Matrix (Fin r') J ℝ),
        IsNonnegFactorization M T U) → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨T, U, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hf.exists_fin (r := r) (by simpa using hle'))
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ nonnegRank M := le_iInf₂ hlt
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ r := h1.trans h
    have h3 : r + 1 ≤ r := by exact_mod_cast h2
    omega
  · rintro ⟨T, U, hf⟩
    exact iInf₂_le r ⟨T, U, hf⟩

/-- A nonnegative factorization bounds the nonnegative rank by its size. -/
theorem IsNonnegFactorization.nonnegRank_le (h : IsNonnegFactorization M T U) :
    nonnegRank M ≤ Fintype.card κ :=
  nonnegRank_le_iff.mpr (h.exists_fin le_rfl)

/-- The shift of an LP factorization is one more nonnegative factor, paired with the row of
ones. -/
theorem IsLPFactorization.toNonneg (h : IsLPFactorization M T U μ) :
    IsNonnegFactorization (κ := κ ⊕ Unit) M (fun i => Sum.elim (T i) fun _ => μ i)
      (fun k j => Sum.elim (fun k => U k j) (fun _ => 1) k) :=
  ⟨fun i k => by cases k <;> simp [h.1, h.2.2.1], fun k j => by cases k <;> simp [h.2.1],
    fun i j => by simp [Fintype.sum_sum_type, h.2.2.2 i j]⟩

namespace Proof

/-- The LP rank is at most the nonnegative rank. -/
theorem lpRank_le_nonnegRank (M : Matrix I J ℝ) : lpRank M ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨T, U, 0, isNonnegFactorization_iff.mp h⟩

/-- The nonnegative rank is at most the LP rank plus one. -/
theorem nonnegRank_le_lpRank_add_one (M : Matrix I J ℝ) : nonnegRank M ≤ lpRank M + 1 := by
  induction hl : lpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨T, U, μ, h⟩ := lpRank_le_iff.mp hl.le
    have := h.toNonneg.nonnegRank_le
    simpa using this

end Proof
end BinaryMatroid.Lifts

/-!
# PSD rank and SDP rank

The interface of the two semidefinite ranks, parallel to that of the nonnegative rank and the LP
rank: factorizations can be reindexed and padded, a PSD factorization is an SDP factorization
without shift, the shift is one more block of size one, and a nonnegative factorization is a PSD
factorization by diagonal matrices.
-/

namespace BinaryMatroid.Lifts

open Matrix

variable {I J I' J' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M N : Matrix I J ℝ} {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} {μ : I → ℝ}

/-- A PSD factorization is an SDP factorization with zero shift. -/
theorem isPSDFactorization_iff :
    IsPSDFactorization M A B ↔ IsSDPFactorization M A B 0 := by
  simp [IsPSDFactorization, IsSDPFactorization]

/-- The entries of a matrix with an SDP factorization are nonnegative. -/
theorem IsSDPFactorization.nonneg (h : IsSDPFactorization M A B μ) (i : I) (j : J) :
    0 ≤ M i j := by
  rw [h.2.2.2 i j]
  exact add_nonneg (Proof.trace_mul_nonneg (h.1 i) (h.2.1 j)) (h.2.2.1 i)

/-- The trace does not change under reindexing along a bijection. -/
theorem trace_submatrix_equiv (e : κ' ≃ κ) (X : Matrix κ κ ℝ) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k => X k k)

/-- An SDP factorization can be reindexed along a bijection of the index of the matrices. -/
theorem IsSDPFactorization.reindex (h : IsSDPFactorization M A B μ) (e : κ' ≃ κ) :
    IsSDPFactorization M (fun i => (A i).submatrix e e) (fun j => (B j).submatrix e e) μ :=
  ⟨fun i => (h.1 i).submatrix e, fun j => (h.2.1 j).submatrix e, h.2.2.1, fun i j => by
    rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, h.2.2.2 i j]⟩

/-- A block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem posSemidef_fromBlocks_diag {X : Matrix κ κ ℝ} {Y : Matrix κ' κ' ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  refine Proof.posSemidef_of_quadratic ?_ fun z => ?_
  · rw [Matrix.fromBlocks_transpose, Proof.transpose_eq_of_posSemidef hX,
      Proof.transpose_eq_of_posSemidef hY, Matrix.transpose_zero, Matrix.transpose_zero]
  · have h1 := Proof.quadratic_nonneg hX (z ∘ Sum.inl)
    have h2 := Proof.quadratic_nonneg hY (z ∘ Sum.inr)
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    simp only [dotProduct, Function.comp_apply] at h1 h2
    linarith

/-- The trace of a product of block diagonal matrices. -/
theorem trace_fromBlocks_mul (X X' : Matrix κ κ ℝ) (Y Y' : Matrix κ' κ' ℝ) :
    (Matrix.fromBlocks X 0 0 Y * Matrix.fromBlocks X' 0 0 Y').trace =
      (X * X').trace + (Y * Y').trace := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- An SDP factorization can be padded with zero blocks. -/
theorem IsSDPFactorization.sumInl (h : IsSDPFactorization M A B μ) :
    IsSDPFactorization (κ := κ ⊕ κ') M (fun i => Matrix.fromBlocks (A i) 0 0 0)
      (fun j => Matrix.fromBlocks (B j) 0 0 0) μ :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) Matrix.PosSemidef.zero,
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) Matrix.PosSemidef.zero, h.2.2.1, fun i j => by
      rw [trace_fromBlocks_mul, h.2.2.2 i j]
      simp⟩

/-- An SDP factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsSDPFactorization.exists_fin (h : IsSDPFactorization M A B μ) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (A' : I → Matrix (Fin r) (Fin r) ℝ) (B' : J → Matrix (Fin r) (Fin r) ℝ),
      IsSDPFactorization M A' B' μ := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨_, _, (h.sumInl (κ' := Fin (r - Fintype.card κ))).reindex
    (Fintype.equivFinOfCardEq hcard).symm⟩

/-- The SDP rank is at most `r` exactly when there is an SDP factorization of size `r`. -/
theorem sdpRank_le_iff {r : ℕ} : sdpRank M ≤ r ↔
    ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ) (μ : I → ℝ),
      IsSDPFactorization M A B μ := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (A : I → Matrix (Fin r') (Fin r') ℝ)
        (B : J → Matrix (Fin r') (Fin r') ℝ) (μ : I → ℝ), IsSDPFactorization M A B μ) →
        ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨A, B, μ, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      obtain ⟨A', B', hf'⟩ := hf.exists_fin (r := r) (by simpa using hle')
      exact hno ⟨A', B', μ, hf'⟩
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ sdpRank M := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · rintro ⟨A, B, μ, hf⟩
    exact iInf₂_le r ⟨A, B, μ, hf⟩

/-- An SDP factorization bounds the SDP rank by its size. -/
theorem IsSDPFactorization.sdpRank_le (h : IsSDPFactorization M A B μ) :
    sdpRank M ≤ Fintype.card κ := by
  obtain ⟨A', B', h'⟩ := h.exists_fin le_rfl
  exact sdpRank_le_iff.mpr ⟨A', B', μ, h'⟩

/-- A PSD factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsPSDFactorization.exists_fin (h : IsPSDFactorization M A B) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (A' : I → Matrix (Fin r) (Fin r) ℝ) (B' : J → Matrix (Fin r) (Fin r) ℝ),
      IsPSDFactorization M A' B' := by
  obtain ⟨A', B', h'⟩ := (isPSDFactorization_iff.mp h).exists_fin hr
  exact ⟨A', B', isPSDFactorization_iff.mpr h'⟩

/-- The PSD rank is at most `r` exactly when there is a PSD factorization of size `r`. -/
theorem psdRank_le_iff {r : ℕ} : psdRank M ≤ r ↔
    ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
      IsPSDFactorization M A B := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (A : I → Matrix (Fin r') (Fin r') ℝ)
        (B : J → Matrix (Fin r') (Fin r') ℝ), IsPSDFactorization M A B) →
        ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨A, B, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hf.exists_fin (r := r) (by simpa using hle'))
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ psdRank M := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · rintro ⟨A, B, hf⟩
    exact iInf₂_le r ⟨A, B, hf⟩

/-- A PSD factorization bounds the PSD rank by its size. -/
theorem IsPSDFactorization.psdRank_le (h : IsPSDFactorization M A B) :
    psdRank M ≤ Fintype.card κ :=
  psdRank_le_iff.mpr (h.exists_fin le_rfl)

/-- The shift of an SDP factorization is one more block of size one. -/
theorem IsSDPFactorization.toPSD (h : IsSDPFactorization M A B μ) :
    IsPSDFactorization (κ := κ ⊕ Unit) M
      (fun i => Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal fun _ => μ i))
      (fun j => Matrix.fromBlocks (B j) 0 0 1) :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) (Matrix.PosSemidef.diagonal fun _ => h.2.2.1 i),
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) Matrix.PosSemidef.one, fun i j => by
      rw [trace_fromBlocks_mul, h.2.2.2 i j]
      simp [Matrix.trace]⟩

namespace Proof

/-- The SDP rank is at most the PSD rank. -/
theorem sdpRank_le_psdRank (M : Matrix I J ℝ) : sdpRank M ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, h⟩ := psdRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨A, B, 0, isPSDFactorization_iff.mp h⟩

/-- The PSD rank is at most the SDP rank plus one. -/
theorem psdRank_le_sdpRank_add_one (M : Matrix I J ℝ) : psdRank M ≤ sdpRank M + 1 := by
  induction hl : sdpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨A, B, μ, h⟩ := sdpRank_le_iff.mp hl.le
    simpa using h.toPSD.psdRank_le

end Proof
end BinaryMatroid.Lifts

/-!
# The factorization theorem

An LP formulation of a matrix with `r` inequalities gives an LP factorization of size `r`: by the
affine form of Farkas' lemma each row is a nonnegative combination of the constraints plus a
constant, and the columns are the slacks of the points. Conversely an LP factorization of size
`r` gives an LP formulation over the nonnegative orthant of `ℝ^r`.
-/

namespace BinaryMatroid.Lifts

variable {I J κ F : Type*} [AddCommGroup F] [Module ℝ F]

theorem coord_apply (k : κ) (x : κ → ℝ) : coord k x = x k := rfl

theorem affineForm_apply [Fintype κ] (c : κ → ℝ) (c₀ : ℝ) (x : κ → ℝ) :
    affineForm c c₀ x = ∑ k, c k * x k + c₀ := by
  simp [affineForm]

/-- Membership in a polyhedron. -/
theorem mem_polyhedron {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {x : F} :
    x ∈ polyhedron L s ↔ x ∈ L ∧ ∀ k, 0 ≤ s k x :=
  Iff.rfl

namespace Proof

variable [Fintype κ]

/-- **From a formulation to a factorization.** In an LP formulation of `M`, every row function is
a nonnegative combination of the constraints plus a nonnegative constant. With the slacks of the
points as the right factor this is an LP factorization of `M`. -/
theorem formulation_factorization (M : Matrix I J ℝ) (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) (h : IsLPFormulation M L s p w) :
    ∃ (T : Matrix I κ ℝ) (μ : I → ℝ), IsLPFactorization M T (fun k j => s k (p j)) μ := by
  classical
  by_cases hJ : IsEmpty J
  · exact ⟨fun _ _ => 0, fun _ => 0, fun _ _ => le_rfl, fun _ j => (hJ.false j).elim,
      fun _ => le_rfl, fun _ j => (hJ.false j).elim⟩
  · rw [not_isEmpty_iff] at hJ
    obtain ⟨j₀⟩ := hJ
    have hne : ∃ x ∈ L, ∀ k, 0 ≤ s k x := ⟨p j₀, (h.1 j₀).1, (h.1 j₀).2⟩
    have hF := fun i => affine_farkas_on L s (w i) hne (fun x hx hs => h.2.1 i x ⟨hx, hs⟩)
    choose T μ hT hμ hrep using hF
    exact ⟨T, μ, hT, fun k j => (h.1 j).2 k, hμ, fun i j => by
      rw [← h.2.2 i j, hrep i (p j) (h.1 j).1]⟩

/-- **From a factorization to a formulation.** An LP factorization `M = T U + μ 𝟙ᵀ` is an LP
formulation over the nonnegative orthant: the columns of `U` are the points and the rows of `T`,
shifted by `μ`, are the functions. -/
theorem factorization_formulation (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ)
    (μ : I → ℝ) (h : IsLPFactorization M T U μ) :
    IsLPFormulation M ⊤ coord (fun j k => U k j) (fun i => affineForm (T i) (μ i)) := by
  refine ⟨fun j => ⟨AffineSubspace.mem_top ℝ _ _, fun k => h.2.1 k j⟩, fun i x hx => ?_,
    fun i j => ?_⟩
  · rw [affineForm_apply]
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (hx.2 k)) (h.2.2.1 i)
  · rw [affineForm_apply, h.2.2.2 i j]

end Proof

/-- An LP formulation bounds the LP rank by its number of inequalities, whatever the ambient
space. -/
theorem IsLPFormulation.lpRank_le [Fintype κ] {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ} (h : IsLPFormulation M L s p w) :
    lpRank M ≤ Fintype.card κ := by
  obtain ⟨T, μ, hf⟩ := Proof.formulation_factorization M L s p w h
  exact hf.lpRank_le

namespace Proof

/-- **Formulation complexity.** The LP rank of `M` is at most `r` if and only if `M` has an LP
formulation with `r` inequalities in some `ℝ^d`. -/
theorem formulation_complexity (M : Matrix I J ℝ) (r : ℕ) :
    lpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsLPFormulation M L s p w := by
  constructor
  · intro h
    obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp h
    exact ⟨r, ⊤, coord, _, _, factorization_formulation M T U μ hf⟩
  · rintro ⟨d, L, s, p, w, h⟩
    simpa using h.lpRank_le

end Proof

end BinaryMatroid.Lifts

/-!
# The factorization theorem, semidefinite case

An SDP formulation of a matrix of size `r` gives an SDP factorization of size `r`: by Farkas'
lemma for spectrahedra each row function is, on the spectrahedron, the trace against a positive
semidefinite matrix plus a constant, and the matrices of the points are the right factor.
Conversely an SDP factorization is an SDP formulation over the cone of positive semidefinite
matrices itself.
-/

namespace BinaryMatroid.Lifts

open Matrix

variable {I J κ F F' : Type*} [Fintype κ] [AddCommGroup F] [Module ℝ F] [AddCommGroup F']
  [Module ℝ F']

omit [Fintype κ] in
theorem mem_spectrahedron {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {x : F} :
    x ∈ spectrahedron L G ↔ x ∈ L ∧ (G x).PosSemidef :=
  Iff.rfl

theorem traceForm_apply (C : Matrix κ κ ℝ) (c₀ : ℝ) (X : Matrix κ κ ℝ) :
    traceForm C c₀ X = (C * X).trace + c₀ := by
  simp [traceForm]

omit [Fintype κ] in
/-- An SDP formulation can be moved along a linear isomorphism of the ambient space. -/
theorem IsSDPFormulation.map_equiv {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation M L G p w) (φ : F ≃ₗ[ℝ] F') :
    IsSDPFormulation M (L.comap φ.symm.toAffineMap) (G.comp φ.symm.toAffineMap)
      (fun j => φ (p j)) (fun i => (w i).comp φ.symm.toAffineMap) := by
  refine ⟨fun j => ?_, fun i x hx => ?_, fun i j => ?_⟩
  · have := h.1 j
    simpa [mem_spectrahedron, AffineSubspace.mem_comap] using this
  · have hx' : φ.symm x ∈ spectrahedron L G := by
      simpa [mem_spectrahedron, AffineSubspace.mem_comap] using hx
    simpa using h.2.1 i _ hx'
  · simpa using h.2.2 i j

namespace Proof

/-- **From a formulation to a factorization.** In an SDP formulation of `M`, every row function
is, on the spectrahedron, the trace against a positive semidefinite matrix plus a nonnegative
constant. With the matrices of the points as the right factor this is an SDP factorization. -/
theorem sdp_formulation_factorization (M : Matrix I J ℝ) (L : AffineSubspace ℝ F)
    (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : J → F) (w : I → F →ᵃ[ℝ] ℝ)
    (h : IsSDPFormulation M L G p w) :
    ∃ (A : I → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A (fun j => G (p j)) μ := by
  classical
  by_cases hJ : IsEmpty J
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => Matrix.PosSemidef.zero, fun j => (hJ.false j).elim,
      fun _ => le_rfl, fun _ j => (hJ.false j).elim⟩
  · rw [not_isEmpty_iff] at hJ
    obtain ⟨j₀⟩ := hJ
    have hne : ∃ x ∈ L, (G x).PosSemidef := ⟨p j₀, (h.1 j₀).1, (h.1 j₀).2⟩
    have hF := fun i => sdp_farkas L G (w i) hne (fun x hx hp => h.2.1 i x ⟨hx, hp⟩)
    choose A μ hA hμ hrep using hF
    exact ⟨A, μ, hA, fun j => (h.1 j).2, hμ, fun i j => by
      rw [← h.2.2 i j, hrep i (p j) (h.1 j).1 (h.1 j).2]⟩

/-- **From a factorization to a formulation.** An SDP factorization `M i j = tr (A i * B j) + μ i`
is an SDP formulation over the cone of positive semidefinite matrices: the matrices `B j` are the
points, and the function of row `i` is `X ↦ tr (A i * X) + μ i`. -/
theorem sdp_factorization_formulation (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ)
    (B : J → Matrix κ κ ℝ) (μ : I → ℝ) (h : IsSDPFactorization M A B μ) :
    IsSDPFormulation M ⊤ (AffineMap.id ℝ (Matrix κ κ ℝ)) B (fun i => traceForm (A i) (μ i)) := by
  refine ⟨fun j => ⟨AffineSubspace.mem_top ℝ _ _, h.2.1 j⟩, fun i X hX => ?_, fun i j => ?_⟩
  · rw [traceForm_apply]
    exact add_nonneg (trace_mul_nonneg (h.1 i) hX.2) (h.2.2.1 i)
  · rw [traceForm_apply, h.2.2.2 i j]

end Proof

/-- An SDP formulation bounds the SDP rank by its size, whatever the ambient space. -/
theorem IsSDPFormulation.sdpRank_le {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation M L G p w) : sdpRank M ≤ Fintype.card κ := by
  obtain ⟨A, μ, hf⟩ := Proof.sdp_formulation_factorization M L G p w h
  exact hf.sdpRank_le

namespace Proof

/-- **Formulation complexity, semidefinite case.** The SDP rank of `M` is at most `r` if and only
if `M` has an SDP formulation of size `r` in some `ℝ^d`. -/
theorem sdp_formulation_complexity (M : Matrix I J ℝ) (r : ℕ) :
    sdpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulation M L G p w := by
  constructor
  · intro h
    obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp h
    let φ : Matrix (Fin r) (Fin r) ℝ ≃ₗ[ℝ]
        (Fin (Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ)) → ℝ) :=
      (Module.finBasis ℝ (Matrix (Fin r) (Fin r) ℝ)).equivFun
    exact ⟨_, _, _, _, _, (sdp_factorization_formulation M A B μ hf).map_equiv φ⟩
  · rintro ⟨d, L, G, p, w, h⟩
    simpa using h.sdpRank_le

end Proof

end BinaryMatroid.Lifts
