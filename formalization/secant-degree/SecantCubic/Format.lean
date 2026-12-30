import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Basic.Complex.Basic

/-!
# Unified Cubic Formats and Symmetric Tensor Varieties

Unified formalization of the three cubic tensor formats `kappa in {(3), (2,1), (1,1,1)}`
from Sections 1, 3, 5, and 6 of the manuscript:
- Color sets and multiplicities `kappa_c`
- Orbit normalizations `h_X`, `h_c`, and pair-symmetry factors `t_c`
- Admissible color pairs for skew pencils
- Raw symmetric multiset index spaces, pure tensors, secant varieties, equations, and
  directional budgets.
-/

noncomputable section

namespace SecantCubic

open Finset MvPolynomial

/-- The three cubic formats: Waring `(3)`, mixed `(2,1)`, and ordinary `(1,1,1)`. -/
inductive CubicFormat : Type
  | waring
  | mixed
  | ordinary
  deriving DecidableEq, Repr

namespace CubicFormat

/-- Number of distinct colors in the format. -/
def numColors : CubicFormat → ℕ
  | .waring => 1
  | .mixed => 2
  | .ordinary => 3

/-- Color index type for a cubic format. -/
abbrev Color (κ : CubicFormat) := Fin κ.numColors

/-- Multiplicity `kappa_c` of color `c`. -/
def mult : (κ : CubicFormat) → Color κ → ℕ
  | .waring, _ => 3
  | .mixed, ⟨0, _⟩ => 2
  | .mixed, ⟨1, _⟩ => 1
  | .ordinary, _ => 1

theorem mult_pos (κ : CubicFormat) (c : Color κ) : 1 ≤ κ.mult c := by
  cases κ with
  | waring => simp [mult]
  | mixed => fin_cases c <;> simp [mult]
  | ordinary => simp [mult]

theorem sum_mult (κ : CubicFormat) : ∑ c : Color κ, κ.mult c = 3 := by
  cases κ with
  | waring => decide
  | mixed => decide
  | ordinary => decide

/-- Internal orbit normalization `h_X = prod_e kappa_e!` for `X_2` slots (Section 5). -/
def hX (κ : CubicFormat) : ℕ := ∏ e : Color κ, (κ.mult e).factorial

/-- Internal orbit normalization `h_c = kappa_c` for `Y_c` slots (Section 5). -/
def hColor (κ : CubicFormat) (c : Color κ) : ℕ := κ.mult c

/-- Residual color multiplicity left in color `e` after removing one occurrence of color `c`. -/
def remMult (κ : CubicFormat) (c e : Color κ) : ℕ :=
  κ.mult e - if e = c then 1 else 0

/-- Same-color residual pair symmetry factor `t_c = prod_e (kappa_e - 1_{e=c})!` (Eq. 13). -/
def tColor (κ : CubicFormat) (c : Color κ) : ℕ :=
  ∏ e : Color κ, (κ.remMult c e).factorial

theorem sum_remMult (κ : CubicFormat) (c : Color κ) : ∑ e : Color κ, κ.remMult c e = 2 := by
  cases κ with
  | waring => fin_cases c; decide
  | mixed => fin_cases c <;> decide
  | ordinary => fin_cases c <;> decide

theorem hX_waring : CubicFormat.waring.hX = 6 := by decide
theorem hX_mixed : CubicFormat.mixed.hX = 2 := by decide
theorem hX_ordinary : CubicFormat.ordinary.hX = 1 := by decide

theorem hColor_waring (c : Color .waring) : CubicFormat.waring.hColor c = 3 := by
  fin_cases c; decide

theorem hColor_mixed :
    CubicFormat.mixed.hColor ⟨0, by decide⟩ = 2 ∧
    CubicFormat.mixed.hColor ⟨1, by decide⟩ = 1 := by
  decide

theorem hColor_ordinary (c : Color .ordinary) : CubicFormat.ordinary.hColor c = 1 := by
  fin_cases c <;> decide

theorem tColor_waring (c : Color .waring) : CubicFormat.waring.tColor c = 2 := by
  fin_cases c; decide

theorem tColor_mixed :
    CubicFormat.mixed.tColor ⟨0, by decide⟩ = 1 ∧
    CubicFormat.mixed.tColor ⟨1, by decide⟩ = 2 := by
  decide

theorem tColor_ordinary (c : Color .ordinary) : CubicFormat.ordinary.tColor c = 1 := by
  fin_cases c <;> decide

theorem tColor_pos (κ : CubicFormat) (c : Color κ) : 0 < κ.tColor c := by
  unfold tColor
  exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Unordered pair `(c1, c2)` left by deleting one occurrence of some color `d` from `kappa`. -/
def AllowedPair (κ : CubicFormat) (c₁ c₂ : Color κ) : Prop :=
  ∃ d : Color κ, ∀ e : Color κ,
    (if e = c₁ then 1 else 0) + (if e = c₂ then 1 else 0) + (if e = d then 1 else 0) = κ.mult e

instance (κ : CubicFormat) (c₁ c₂ : Color κ) : Decidable (κ.AllowedPair c₁ c₂) :=
  Fintype.decidableExistsFintype

theorem allowedPair_symm {κ : CubicFormat} {c₁ c₂ : Color κ} :
    κ.AllowedPair c₁ c₂ ↔ κ.AllowedPair c₂ c₁ := by
  constructor <;> rintro ⟨d, hd⟩ <;> refine ⟨d, fun e => ?_⟩ <;> specialize hd e <;> omega

theorem allowedPair_waring (c₁ c₂ : Color .waring) : CubicFormat.waring.AllowedPair c₁ c₂ := by
  fin_cases c₁; fin_cases c₂
  exact ⟨⟨0, by decide⟩, fun e => by fin_cases e; decide⟩

theorem allowedPair_mixed_iff (c₁ c₂ : Color .mixed) :
    CubicFormat.mixed.AllowedPair c₁ c₂ ↔ ¬(c₁ = ⟨1, by decide⟩ ∧ c₂ = ⟨1, by decide⟩) := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

theorem allowedPair_ordinary_iff (c₁ c₂ : Color .ordinary) :
    CubicFormat.ordinary.AllowedPair c₁ c₂ ↔ c₁ ≠ c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- The uniquely determined deleted color `d` for an allowed color pair `(c1, c2)`. -/
theorem deletedColor_unique {κ : CubicFormat} {c₁ c₂ d₁ d₂ : Color κ}
    (h₁ : ∀ e, (if e = c₁ then 1 else 0) + (if e = c₂ then 1 else 0) + (if e = d₁ then 1 else 0) = κ.mult e)
    (h₂ : ∀ e, (if e = c₁ then 1 else 0) + (if e = c₂ then 1 else 0) + (if e = d₂ then 1 else 0) = κ.mult e) :
    d₁ = d₂ := by
  by_contra hne
  have e₁ := h₁ d₁
  have e₂ := h₂ d₁
  simp [hne] at e₁ e₂
  omega

/-- Every color `c` can pair with at least one color `c'` to form an allowed pair
(used for auxiliary coordinates in Section 7). -/
theorem exists_allowed_partner (κ : CubicFormat) (c : Color κ) :
    ∃ c' : Color κ, κ.AllowedPair c c' := by
  cases κ with
  | waring => fin_cases c; exact ⟨⟨0, by decide⟩, by decide⟩
  | mixed => fin_cases c <;> exact ⟨⟨0, by decide⟩, by decide⟩
  | ordinary =>
    fin_cases c
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩

end CubicFormat

section SymmetricTensors

/-- Monotone tuples representing symmetric multi-indices of degree `k` in `d` variables. -/
abbrev MonotoneTuple (d k : ℕ) := {f : Fin k → Fin d // Monotone f}

/-- Raw symmetric multi-index basis for `V = bigotimes_c Sym^{kappa_c} V_c`. -/
abbrev SymBasisIdx (κ : CubicFormat) (D : κ.Color → ℕ) :=
  (c : κ.Color) → MonotoneTuple (D c) (κ.mult c)

/-- Balanced dimension vector assigning `d` to every color. -/
def balancedDim (κ : CubicFormat) (d : ℕ) : κ.Color → ℕ := fun _ => d

/-- Element of the ambient space `V_kappa(D)` in raw symmetric multiset coordinates. -/
abbrev SymTensor (κ : CubicFormat) (D : κ.Color → ℕ) := SymBasisIdx κ D → ℂ

/-- Tuple of factor vectors `(v_c)_{c in kappa}` with `v_c in C^{D_c}`. -/
abbrev SymFactors (κ : CubicFormat) (D : κ.Color → ℕ) := (c : κ.Color) → Fin (D c) → ℂ

/-- Pure tensor `bigotimes_c v_c^{kappa_c}` in raw symmetric coordinates. -/
def pureTensor {κ : CubicFormat} {D : κ.Color → ℕ} (v : SymFactors κ D) : SymTensor κ D :=
  fun idx => ∏ c : κ.Color, ∏ j : Fin (κ.mult c), v c ((idx c).val j)

/-- Linear combination of `r` pure tensors. -/
def secantSum {κ : CubicFormat} {D : κ.Color → ℕ} (r : ℕ)
    (z : Fin r → ℂ) (v : Fin r → SymFactors κ D) : SymTensor κ D :=
  fun idx => ∑ i : Fin r, z i * pureTensor (v i) idx

/-- Polynomials on `V_kappa(D)`. -/
abbrev CubicPoly (κ : CubicFormat) (D : κ.Color → ℕ) := MvPolynomial (SymBasisIdx κ D) ℂ

/-- Set of sums of `r` pure tensors in `V_kappa(D)`. -/
def secantSums (κ : CubicFormat) (D : κ.Color → ℕ) (r : ℕ) : Set (SymTensor κ D) :=
  {x | ∃ z v, x = secantSum r z v}

/-- Zariski closure `sigma_r` of sums of `r` pure tensors. -/
def secantClosure (κ : CubicFormat) (D : κ.Color → ℕ) (r : ℕ) : Set (SymTensor κ D) :=
  {x | ∀ q : CubicPoly κ D, (∀ y ∈ secantSums κ D r, eval y q = 0) → eval x q = 0}

/-- A homogeneous degree-`p` polynomial vanishing on `sigma_r`. -/
def CubicEquation (κ : CubicFormat) (D : κ.Color → ℕ) (r p : ℕ) (P : CubicPoly κ D) : Prop :=
  P.IsHomogeneous p ∧ ∀ x ∈ secantClosure κ D r, eval x P = 0

/-- No nonzero degree-`p` equation vanishes on `sigma_r`. -/
def CubicNoEquation (κ : CubicFormat) (D : κ.Color → ℕ) (r p : ℕ) : Prop :=
  ∀ P : CubicPoly κ D, CubicEquation κ D r p P → P = 0

theorem cubicEquation_closure_iff {κ : CubicFormat} {D : κ.Color → ℕ} {r : ℕ}
    (P : CubicPoly κ D) :
    (∀ x ∈ secantClosure κ D r, eval x P = 0) ↔
    ∀ (z : Fin r → ℂ) (v : Fin r → SymFactors κ D), eval (secantSum r z v) P = 0 := by
  constructor
  · intro h z v
    exact h _ (fun q hq => hq _ ⟨z, v, rfl⟩)
  · intro h x hx
    apply hx P
    rintro _ ⟨z, v, rfl⟩
    exact h z v

/-- Directional budget: `P` has degree at most `a` on every affine line in a direction from `X`. -/
def CubicBudget {κ : CubicFormat} {D : κ.Color → ℕ} (a : ℕ) (P : CubicPoly κ D) : Prop :=
  ∀ (T : SymTensor κ D) (v : SymFactors κ D), ∃ g : Polynomial ℂ, g.natDegree ≤ a ∧
    ∀ z : ℂ, eval (T + z • pureTensor v) P = g.eval z

theorem CubicBudget.mul {κ : CubicFormat} {D : κ.Color → ℕ} {a b : ℕ} {P Q : CubicPoly κ D}
    (hP : CubicBudget a P) (hQ : CubicBudget b Q) : CubicBudget (a + b) (P * Q) := by
  intro T v
  obtain ⟨f, hf, ef⟩ := hP T v
  obtain ⟨g, hg, eg⟩ := hQ T v
  exact ⟨f * g, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),
    fun z => by rw [map_mul, ef, eg, Polynomial.eval_mul]⟩

theorem CubicBudget.pow {κ : CubicFormat} {D : κ.Color → ℕ} {a : ℕ} {P : CubicPoly κ D}
    (hP : CubicBudget a P) (k : ℕ) : CubicBudget (a * k) (P ^ k) := by
  intro T v
  obtain ⟨f, hf, ef⟩ := hP T v
  exact ⟨f ^ k, by rw [Polynomial.natDegree_pow, mul_comm]; gcongr,
    fun z => by rw [map_pow, ef, Polynomial.eval_pow]⟩

/-- Existence of a nonzero homogeneous polynomial of degree `p` with directional budget `a`. -/
def HasBudgetForm (κ : CubicFormat) (D : κ.Color → ℕ) (a p : ℕ) : Prop :=
  ∃ P : CubicPoly κ D, P ≠ 0 ∧ P.IsHomogeneous p ∧ CubicBudget a P

/-- Existence of a nonzero equation of degree `p` vanishing on `sigma_r` in balanced dimension `d`. -/
def HasBalancedEquation (κ : CubicFormat) (d r p : ℕ) : Prop :=
  ∃ P : CubicPoly κ (balancedDim κ d), P ≠ 0 ∧ CubicEquation κ (balancedDim κ d) r p P

/-- First degree `alpha_r` of a nonzero equation in the ideal of `sigma_r` (with `top` for zero ideal). -/
def alphaDeg (κ : CubicFormat) (d r : ℕ) : WithTop ℕ :=
  sInf { p : WithTop ℕ | ∃ n : ℕ, p = n ∧ HasBalancedEquation κ d r n }

/-- `alphaDeg > k` means no nonzero equation of degree `<= k` exists. -/
theorem lt_alphaDeg_iff {κ : CubicFormat} {d r k : ℕ} :
    (k : WithTop ℕ) < alphaDeg κ d r ↔
    ∀ p ≤ k, CubicNoEquation κ (balancedDim κ d) r p := by
  constructor
  · intro h p hp P hP
    by_contra hne
    have hmem : (p : WithTop ℕ) ∈ { q : WithTop ℕ | ∃ n : ℕ, q = n ∧ HasBalancedEquation κ d r n } :=
      ⟨p, rfl, P, hne, hP⟩
    have hle : alphaDeg κ d r ≤ p := sInf_le hmem
    have hp' : (p : WithTop ℕ) ≤ k := WithTop.coe_le_coe.mpr hp
    exact not_lt_of_ge (hle.trans hp') h
  · intro h
    by_contra hle
    push Not at hle
    have hlt : alphaDeg κ d r < ((k + 1 : ℕ) : WithTop ℕ) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    obtain ⟨q, ⟨n, rfl, P, hne, hEq⟩, hqn⟩ := sInf_lt_iff.mp hlt
    have hn : n ≤ k := Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hqn)
    exact hne (h n hn P hEq)

/-- Exact value `alphaDeg = m` characterization. -/
theorem alphaDeg_eq_coe_iff {κ : CubicFormat} {d r m : ℕ} :
    alphaDeg κ d r = m ↔
    HasBalancedEquation κ d r m ∧ ∀ p < m, CubicNoEquation κ (balancedDim κ d) r p := by
  constructor
  · intro h
    have hmem : HasBalancedEquation κ d r m := by
      by_contra hno
      have hge : ((m + 1 : ℕ) : WithTop ℕ) ≤ alphaDeg κ d r := by
        apply le_sInf
        rintro q ⟨n, rfl, hn⟩
        by_contra hlt
        push Not at hlt
        have hnm : n ≤ m := Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt)
        rcases eq_or_lt_of_le hnm with rfl | hlt'
        · exact hno hn
        · have hle : alphaDeg κ d r ≤ n := sInf_le ⟨n, rfl, hn⟩
          rw [h] at hle
          exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hlt'
      rw [h] at hge
      exact Nat.not_succ_le_self m (WithTop.coe_le_coe.mp hge)
    refine ⟨hmem, fun p hp P hEq => ?_⟩
    by_contra hne
    have hle : alphaDeg κ d r ≤ p := sInf_le ⟨p, rfl, P, hne, hEq⟩
    rw [h] at hle
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hp
  · rintro ⟨hm, hno⟩
    apply le_antisymm
    · exact sInf_le ⟨m, rfl, hm⟩
    · apply le_sInf
      rintro q ⟨n, rfl, P, hne, hEq⟩
      by_contra hlt
      push Not at hlt
      exact hne (hno n (WithTop.coe_lt_coe.mp hlt) P hEq)

end SymmetricTensors

end SecantCubic
