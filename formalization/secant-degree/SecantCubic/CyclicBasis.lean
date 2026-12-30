import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Prod.Lex.Basic
import SecantThreshold.Generic
import Mathlib.Algebra.MvPolynomial.Expand


noncomputable section

namespace SecantCubic.Cyclic

open Finset Matrix MvPolynomial
open scoped Kronecker Classical

abbrev RatPoly2 := MvPolynomial (Fin 2) ℂ
abbrev RatField2 := FractionRing RatPoly2

def ι₂ : RatPoly2 →+* RatField2 := algebraMap RatPoly2 RatField2
def ιℂ : ℂ →+* RatField2 := ι₂.comp MvPolynomial.C

theorem ι₂_injective : Function.Injective ι₂ :=
  IsFractionRing.injective RatPoly2 RatField2

theorem ιℂ_injective : Function.Injective ιℂ :=
  ι₂_injective.comp (MvPolynomial.C_injective _ _)

def uVar : RatField2 := ι₂ (X 0)
def vVar : RatField2 := ι₂ (X 1)

theorem uVar_ne_zero : uVar ≠ 0 := by
  unfold uVar; rw [← map_zero ι₂]
  exact fun h => X_ne_zero (0 : Fin 2) (ι₂_injective h)

theorem vVar_ne_zero : vVar ≠ 0 := by
  unfold vVar; rw [← map_zero ι₂]
  exact fun h => X_ne_zero (1 : Fin 2) (ι₂_injective h)

def ζC (t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (t : ℂ))
def ζL (t : ℕ) : RatField2 := ιℂ (ζC t)

theorem ζC_prim {t : ℕ} (ht : 1 ≤ t) : IsPrimitiveRoot (ζC t) t :=
  Complex.isPrimitiveRoot_exp t (by omega)

theorem ζL_pow_t {t : ℕ} (ht : 1 ≤ t) : (ζL t) ^ t = 1 := by
  unfold ζL
  rw [← map_pow, (ζC_prim ht).pow_eq_one, map_one]

theorem ζL_ne_of_ne {t : ℕ} (ht : 1 ≤ t) {i j : Fin t} (h : i ≠ j) :
    (ζL t) ^ i.val ≠ (ζL t) ^ j.val := by
  intro heq
  unfold ζL at heq
  rw [← map_pow, ← map_pow] at heq
  have hc : (ζC t) ^ i.val = (ζC t) ^ j.val := ιℂ_injective heq
  exact h (Fin.ext ((ζC_prim ht).injOn_pow (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) hc))

/-- Polynomial basis matrices `Bpoly_{a, b}` in `Matrix (Fin t) (Fin t) RatPoly2`. -/
def Bpoly (t : ℕ) (a b : Fin t) : Matrix (Fin t) (Fin t) RatPoly2 :=
  Matrix.of fun i j =>
    if j.val = (i.val + b.val) % t then
      (X 0 : RatPoly2) ^ a.val * (X 1 : RatPoly2) ^ b.val * C ((ζC t) ^ (i.val * a.val))
    else 0

/-- Basis matrices `B_{a, b} = U^a * V^b` in `Matrix (Fin t) (Fin t) RatField2`. -/
def Bmat (t : ℕ) (a b : Fin t) : Matrix (Fin t) (Fin t) RatField2 :=
  (Bpoly t a b).map ι₂

theorem Bmat_apply (t : ℕ) (a b i j : Fin t) :
    Bmat t a b i j =
      if j.val = (i.val + b.val) % t then
        uVar ^ a.val * vVar ^ b.val * (ζL t) ^ (i.val * a.val)
      else 0 := by
  simp only [Bmat, Matrix.map_apply, Bpoly, of_apply]
  split_ifs
  · simp [uVar, vVar, ζL, ιℂ]
  · simp

theorem Bmat_zero_zero {t : ℕ} (ht : 1 ≤ t) :
    Bmat t ⟨0, ht⟩ ⟨0, ht⟩ = 1 := by
  ext i j
  rw [Bmat_apply]
  simp only [add_zero, Nat.mod_eq_of_lt i.isLt, pow_zero, mul_zero, mul_one, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
    simp [h, hne]

theorem Bmat_mul {t : ℕ} (ht : 1 ≤ t) (a b c d : Fin t) :
    Bmat t a b * Bmat t c d =
      ((ζL t) ^ (b.val * c.val) *
       (uVar ^ t) ^ ((a.val + c.val) / t) *
       (vVar ^ t) ^ ((b.val + d.val) / t)) •
      Bmat t ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Bmat_apply]
  let k₀ : Fin t := ⟨(i.val + b.val) % t, Nat.mod_lt _ ht⟩
  rw [Finset.sum_eq_single k₀]
  · rw [Bmat_apply, Bmat_apply]
    simp only [k₀, ite_true]
    have hmod_eq : ((i.val + b.val) % t + d.val) % t = (i.val + (b.val + d.val) % t) % t := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    rw [hmod_eq]
    by_cases hj : j.val = (i.val + (b.val + d.val) % t) % t
    · rw [ite_eq_left hj, ite_eq_left hj]
      have hu : uVar ^ a.val * uVar ^ c.val =
          (uVar ^ t) ^ ((a.val + c.val) / t) * uVar ^ ((a.val + c.val) % t) := by
        rw [← pow_add, ← pow_mul, ← pow_add, Nat.div_add_mod]
      have hv : vVar ^ b.val * vVar ^ d.val =
          (vVar ^ t) ^ ((b.val + d.val) / t) * vVar ^ ((b.val + d.val) % t) := by
        rw [← pow_add, ← pow_mul, ← pow_add, Nat.div_add_mod]
      have hζ_mod : ∀ n : ℕ, (ζL t) ^ n = (ζL t) ^ (n % t) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n t, pow_add, pow_mul, ζL_pow_t ht, one_pow, one_mul]
      have hζ : (ζL t) ^ (i.val * a.val) * (ζL t) ^ (((i.val + b.val) % t) * c.val) =
          (ζL t) ^ (b.val * c.val) * (ζL t) ^ (i.val * ((a.val + c.val) % t)) := by
        rw [← pow_add, ← pow_add, hζ_mod, hζ_mod (b.val * c.val + _)]
        congr 1
        have h1 : ((i.val + b.val) % t * c.val) % t = ((i.val + b.val) * c.val) % t := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : (i.val * ((a.val + c.val) % t)) % t = (i.val * (a.val + c.val)) % t := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        calc
          (i.val * a.val + (i.val + b.val) % t * c.val) % t
            = (i.val * a.val + ((i.val + b.val) % t * c.val) % t) % t := (Nat.add_mod_mod _ _ _).symm
          _ = (i.val * a.val + (i.val + b.val) * c.val) % t := by rw [h1, Nat.add_mod_mod]
          _ = (b.val * c.val + i.val * (a.val + c.val)) % t := by congr 1; ring
          _ = (b.val * c.val + (i.val * (a.val + c.val)) % t) % t := (Nat.add_mod_mod _ _ _).symm
          _ = (b.val * c.val + i.val * ((a.val + c.val) % t)) % t := by rw [← h2, Nat.add_mod_mod]
      calc
        uVar ^ a.val * vVar ^ b.val * ζL t ^ (i.val * a.val) *
            (uVar ^ c.val * vVar ^ d.val * ζL t ^ ((i.val + b.val) % t * c.val))
          = (uVar ^ a.val * uVar ^ c.val) * (vVar ^ b.val * vVar ^ d.val) *
            (ζL t ^ (i.val * a.val) * ζL t ^ ((i.val + b.val) % t * c.val)) := by ring
        _ = ((uVar ^ t) ^ ((a.val + c.val) / t) * uVar ^ ((a.val + c.val) % t)) *
            ((vVar ^ t) ^ ((b.val + d.val) / t) * vVar ^ ((b.val + d.val) % t)) *
            (ζL t ^ (b.val * c.val) * ζL t ^ (i.val * ((a.val + c.val) % t))) := by rw [hu, hv, hζ]
        _ = ζL t ^ (b.val * c.val) * (uVar ^ t) ^ ((a.val + c.val) / t) *
            (vVar ^ t) ^ ((b.val + d.val) / t) *
            (uVar ^ ((a.val + c.val) % t) * vVar ^ ((b.val + d.val) % t) *
              ζL t ^ (i.val * ((a.val + c.val) % t))) := by ring
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, mul_zero]
  · intro k _ hk
    have hne : k.val ≠ (i.val + b.val) % t := fun hv => hk (Fin.ext hv)
    rw [Bmat_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact (hm (mem_univ _)).elim

theorem Bmat_linearIndependent {t : ℕ} (ht : 1 ≤ t) :
    LinearIndependent RatField2 (fun p : Fin t × Fin t => Bmat t p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨a₀, b₀⟩
  let V : Matrix (Fin t) (Fin t) RatField2 := Matrix.vandermonde fun i : Fin t => (ζL t) ^ i.val
  let vec : Fin t → RatField2 := fun a => c (a, b₀) * uVar ^ a.val
  have hVvec : V *ᵥ vec = 0 := by
    funext i
    have hentry := congrArg (fun M : Matrix (Fin t) (Fin t) RatField2 =>
      M i ⟨(i.val + b₀.val) % t, Nat.mod_lt _ ht⟩) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Fintype.sum_prod_type] at hentry
    have honly : ∀ a : Fin t,
        (∑ b : Fin t, c (a, b) * Bmat t a b i ⟨(i.val + b₀.val) % t, Nat.mod_lt _ ht⟩) =
        c (a, b₀) * (uVar ^ a.val * vVar ^ b₀.val * (ζL t) ^ (i.val * a.val)) := by
      intro a
      rw [Finset.sum_eq_single b₀]
      · rw [Bmat_apply, ite_eq_left rfl]
      · intro b _ hbb
        have hne : (i.val + b₀.val) % t ≠ (i.val + b.val) % t := by
          intro hmod
          have h1 : b₀.val % t = b.val % t := by
            have hsum := congrArg (fun x => (x + (t - i.val)) % t) hmod
            simp only [Nat.mod_add_mod] at hsum
            have ha1 : i.val + b₀.val + (t - i.val) = b₀.val + t := by omega
            have ha2 : i.val + b.val + (t - i.val) = b.val + t := by omega
            rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at hsum
            exact hsum
          rw [Nat.mod_eq_of_lt b₀.isLt, Nat.mod_eq_of_lt b.isLt] at h1
          exact hbb (Fin.ext h1.symm)
        rw [Bmat_apply, ite_eq_right hne, mul_zero]
      · intro hm; exact (hm (mem_univ _)).elim
    simp_rw [honly] at hentry
    have hfac : vVar ^ b₀.val * (V *ᵥ vec) i = 0 := by
      rw [← hentry]
      simp only [mulVec, dotProduct, V, vandermonde_apply, vec, Finset.mul_sum, ← pow_mul]
      refine sum_congr rfl fun a _ => by ring
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ vVar_ne_zero)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Classical.byContradiction fun h => ζL_ne_of_ne ht h hij
  have hvec0 : vec = 0 := by
    have hinj := mulVec_injective_iff_isUnit.mpr
      ((V.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hV_det))
    exact hinj (by simpa using hVvec)
  have ha0 := congrFun hvec0 a₀
  exact (mul_eq_zero.mp ha0).resolve_right (pow_ne_zero _ uVar_ne_zero)

/-- `Bmat t` spans `Matrix (Fin t) (Fin t) RatField2` over `RatField2`. -/
theorem Bmat_span_eq_top {t : ℕ} (ht : 1 ≤ t) :
    Submodule.span RatField2 (Set.range (fun p : Fin t × Fin t => Bmat t p.1 p.2)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (Bmat_linearIndependent ht), Fintype.card_prod, Fintype.card_fin]
  simp [Module.finrank_matrix, Fintype.card_fin]

/-- Substitution `x ↦ u^t, y ↦ v^t` on `RatPoly2`. -/
def powSubst (t : ℕ) : RatPoly2 →+* RatPoly2 :=
  (MvPolynomial.aeval (fun i : Fin 2 => (X i : RatPoly2) ^ t)).toRingHom

theorem powSubst_injective {t : ℕ} (ht : 1 ≤ t) : Function.Injective (powSubst t) := by
  exact MvPolynomial.expand_injective ht

/-- Lifting `powSubst t` to an injective field hom `powLift t : RatField2 ->+* RatField2`. -/
def powLift (t : ℕ) (ht : 1 ≤ t) : RatField2 →+* RatField2 :=
  IsFractionRing.lift (g := ι₂.comp (powSubst t)) (ι₂_injective.comp (powSubst_injective ht))

theorem powLift_apply_num {t : ℕ} (ht : 1 ≤ t) (p : RatPoly2) :
    powLift t ht (ι₂ p) = ι₂ (powSubst t p) :=
  IsFractionRing.lift_algebraMap _ _

theorem powLift_injective {t : ℕ} (ht : 1 ≤ t) : Function.Injective (powLift t ht) :=
  RingHom.injective (powLift t ht)

/-- Polynomial-coordinate evaluation into `Matrix (Fin t) (Fin t) RatField2`. -/
def evalPoly (t : ℕ) (q : Fin t × Fin t → RatPoly2) : Matrix (Fin t) (Fin t) RatField2 :=
  ∑ p : Fin t × Fin t, ι₂ (powSubst t (q p)) • Bmat t p.1 p.2

theorem evalPoly_eq_zero_iff {t : ℕ} (ht : 1 ≤ t) (q : Fin t × Fin t → RatPoly2) :
    evalPoly t q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have h0 := Fintype.linearIndependent_iff.mp (Bmat_linearIndependent ht)
      (fun p => ι₂ (powSubst t (q p))) h
    funext p
    have hp := h0 p
    rw [← map_zero ι₂] at hp
    have hp' := ι₂_injective hp
    rw [← map_zero (powSubst t)] at hp'
    exact powSubst_injective ht hp'
  · intro h; subst h; simp [evalPoly]

/-- Multiplication on polynomial coordinates `(Fin t x Fin t -> RatPoly2)`. -/
def mulPoly (t : ℕ) (_ht : 1 ≤ t) (q₁ q₂ : Fin t × Fin t → RatPoly2) :
    Fin t × Fin t → RatPoly2 :=
  fun ⟨e, f⟩ =>
    ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
      if (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val then
        C ((ζC t) ^ (b.val * c.val)) *
          (X 0 : RatPoly2) ^ ((a.val + c.val) / t) * (X 1 : RatPoly2) ^ ((b.val + d.val) / t) *
          q₁ (a, b) * q₂ (c, d)
      else 0

theorem evalPoly_mul {t : ℕ} (ht : 1 ≤ t) (q₁ q₂ : Fin t × Fin t → RatPoly2) :
    evalPoly t q₁ * evalPoly t q₂ = evalPoly t (mulPoly t ht q₁ q₂) := by
  unfold evalPoly
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Bmat_mul ht]
  simp_rw [smul_smul, Fintype.sum_prod_type]
  symm
  ext i j
  simp only [mulPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hlhs : ∀ e f a b c d : Fin t,
      ι₂ (powSubst t (if (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val then
        C (ζC t ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
          (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d) else 0)) *
      Bmat t e f i j =
      if (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val then
        ι₂ (powSubst t (q₁ (a, b))) * ι₂ (powSubst t (q₂ (c, d))) *
          (ζL t ^ (b.val * c.val) * (uVar ^ t) ^ ((a.val + c.val) / t) *
            (vVar ^ t) ^ ((b.val + d.val) / t)) *
          Bmat t ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ i j
      else 0 := by
    intro e f a b c d
    by_cases h : (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val
    · rw [ite_eq_left h, ite_eq_left h]
      have he : e = ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ := Fin.ext h.1.symm
      have hf : f = ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ := Fin.ext h.2.symm
      rw [← he, ← hf]
      have hsub : powSubst t (C (ζC t ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
          (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d)) =
          C (ζC t ^ (b.val * c.val)) * ((X 0 : RatPoly2) ^ t) ^ ((a.val + c.val) / t) *
          ((X 1 : RatPoly2) ^ t) ^ ((b.val + d.val) / t) * powSubst t (q₁ (a, b)) * powSubst t (q₂ (c, d)) := by
        simp only [map_mul, map_pow, powSubst, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass,
          aeval_C, algebraMap_eq, aeval_X]
      rw [hsub]
      simp only [map_mul, map_pow, uVar, vVar]
      simp only [ζL, ιℂ, RingHom.comp_apply]
      ring
    · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero, zero_mul]
  have hcollapse :
      (∑ e : Fin t, ∑ f : Fin t, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
        if (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val then
          ι₂ (powSubst t (q₁ (a, b))) * ι₂ (powSubst t (q₂ (c, d))) *
            (ζL t ^ (b.val * c.val) * (uVar ^ t) ^ ((a.val + c.val) / t) *
              (vVar ^ t) ^ ((b.val + d.val) / t)) *
            Bmat t ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ i j
        else 0) =
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
        ι₂ (powSubst t (q₁ (a, b))) * ι₂ (powSubst t (q₂ (c, d))) *
          (ζL t ^ (b.val * c.val) * (uVar ^ t) ^ ((a.val + c.val) / t) *
            (vVar ^ t) ^ ((b.val + d.val) / t)) *
          Bmat t ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ i j := by
    let F (a b c d : Fin t) : RatField2 :=
      ι₂ (powSubst t (q₁ (a, b))) * ι₂ (powSubst t (q₂ (c, d))) *
        (ζL t ^ (b.val * c.val) * (uVar ^ t) ^ ((a.val + c.val) / t) *
          (vVar ^ t) ^ ((b.val + d.val) / t)) *
        Bmat t ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩ ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩ i j
    change (∑ e : Fin t, ∑ f : Fin t, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
      if (a.val + c.val) % t = e.val ∧ (b.val + d.val) % t = f.val then F a b c d else 0) =
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t, F a b c d
    trans (∑ p : (Fin t × Fin t) × (Fin t × Fin t),
      ∑ ef : Fin t × Fin t,
        if (p.1.1.val + p.2.1.val) % t = ef.1.val ∧ (p.1.2.val + p.2.2.val) % t = ef.2.val
        then F p.1.1 p.1.2 p.2.1 p.2.2 else 0)
    · conv_rhs => rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    · simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single ⟨(a.val + c.val) % t, Nat.mod_lt _ ht⟩]
      · rw [Finset.sum_eq_single ⟨(b.val + d.val) % t, Nat.mod_lt _ ht⟩]
        · simp
        · intro f _ hf; rw [ite_eq_right (fun h => hf (Fin.ext h.2.symm))]
        · intro hm; exact (hm (mem_univ _)).elim
      · intro e _ he
        refine sum_eq_zero fun f _ => ?_
        rw [ite_eq_right (fun h => he (Fin.ext h.1.symm))]
      · intro hm; exact (hm (mem_univ _)).elim
  have h1 : (∑ x : Fin t, ∑ y : Fin t,
      ι₂ (powSubst t (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
        if (a.val + c.val) % t = x.val ∧ (b.val + d.val) % t = y.val then
          C (ζC t ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
            (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d) else 0)) *
      Bmat t x y i j) =
      ∑ x : Fin t, ∑ y : Fin t, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ d : Fin t,
        ι₂ (powSubst t (if (a.val + c.val) % t = x.val ∧ (b.val + d.val) % t = y.val then
          C (ζC t ^ (b.val * c.val)) * (X 0 : RatPoly2) ^ ((a.val + c.val) / t) *
            (X 1 : RatPoly2) ^ ((b.val + d.val) / t) * q₁ (a, b) * q₂ (c, d) else 0)) *
        Bmat t x y i j := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp_rw [map_sum, Finset.sum_mul]
  rw [h1]
  simp_rw [hlhs]
  simpa only [mul_assoc] using hcollapse


end SecantCubic.Cyclic
