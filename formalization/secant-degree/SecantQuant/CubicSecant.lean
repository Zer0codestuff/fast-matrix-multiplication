import SecantQuant.OrderedNorm
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Cubic Secant Varieties, Minimal Equation Degrees, Polarization, and Covering Number

Unconditional formalization of the geometric and multilinear setting across all three cubic
formats `kappa in {(1,1,1), (2,1), (3)}` (`CubicFormat.fmt111`, `.fmt21`, `.fmt3`):
- Pure points `bigotimes_c v_c^{kappa_c}`, sums of `r` pure points, Zariski closure `sigma_r`,
  homogeneous equations, `CubicNoEquation`, and minimal equation degree `alphaDeg` (`alpha_r`).
- Polarized multilinear forms `CubicForm`, slot/internal invariance `CubicInv`, block
  symmetrizers `cubicProject`, covers `CubicCover`, survival `CubicSurvives`, and the worst-case
  covering number `W_cubic kappa p d`.
- Unconditional polarization (`cubic_polarization`), partition witness (`cubic_partition_witness`),
  covering-to-nonexistence bridge (`W_cubic_no_equation`), and `lt_alphaDeg_iff`.
-/

noncomputable section

namespace SecantQuant

open Finset MvPolynomial Equiv
open scoped Classical

section VarietiesAndAlpha

/-- Monotone tuples representing symmetric multi-indices of degree `k` in `d` variables. -/
abbrev MonotoneTuple (d k : ℕ) := {f : Fin k → Fin d // Monotone f}

/-- Raw symmetric multi-index basis for `V = bigotimes_c Sym^{kappa_c} V_c`. -/
abbrev SymBasisIdx (κ : CubicFormat) (D : Fin κ.numColors → ℕ) :=
  (c : Fin κ.numColors) → MonotoneTuple (D c) (κ.kappa c)

/-- Balanced dimension vector assigning `d` to every color. -/
def balancedDim (κ : CubicFormat) (d : ℕ) : Fin κ.numColors → ℕ := fun _ => d

/-- Element of the ambient space `V_kappa(D)` in raw symmetric multiset coordinates. -/
abbrev SymTensor (κ : CubicFormat) (D : Fin κ.numColors → ℕ) := SymBasisIdx κ D → ℂ

/-- Tuple of factor vectors `(v_c)_{c in kappa}` with `v_c in C^{D_c}`. -/
abbrev SymFactors (κ : CubicFormat) (D : Fin κ.numColors → ℕ) :=
  (c : Fin κ.numColors) → Fin (D c) → ℂ

/-- Pure tensor `bigotimes_c v_c^{kappa_c}` in raw symmetric coordinates. -/
def pureTensor {κ : CubicFormat} {D : Fin κ.numColors → ℕ} (v : SymFactors κ D) :
    SymTensor κ D :=
  fun idx => ∏ c : Fin κ.numColors, ∏ j : Fin (κ.kappa c), v c ((idx c).val j)

/-- Linear combination of `r` pure tensors. -/
def secantSum {κ : CubicFormat} {D : Fin κ.numColors → ℕ} (r : ℕ)
    (z : Fin r → ℂ) (v : Fin r → SymFactors κ D) : SymTensor κ D :=
  fun idx => ∑ i : Fin r, z i * pureTensor (v i) idx

/-- Polynomials on `V_kappa(D)`. -/
abbrev CubicPoly (κ : CubicFormat) (D : Fin κ.numColors → ℕ) :=
  MvPolynomial (SymBasisIdx κ D) ℂ

/-- Set of sums of `r` pure tensors in `V_kappa(D)`. -/
def secantSums (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (r : ℕ) : Set (SymTensor κ D) :=
  {x | ∃ z v, x = secantSum r z v}

/-- Zariski closure `sigma_r` of sums of `r` pure tensors. -/
def secantClosure (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (r : ℕ) : Set (SymTensor κ D) :=
  {x | ∀ q : CubicPoly κ D, (∀ y ∈ secantSums κ D r, eval y q = 0) → eval x q = 0}

/-- A homogeneous degree-`p` polynomial vanishing on `sigma_r`. -/
def CubicEquation (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (r p : ℕ) (P : CubicPoly κ D) : Prop :=
  P.IsHomogeneous p ∧ ∀ x ∈ secantClosure κ D r, eval x P = 0

/-- No nonzero degree-`p` equation vanishes on `sigma_r`. -/
def CubicNoEquation (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (r p : ℕ) : Prop :=
  ∀ P : CubicPoly κ D, CubicEquation κ D r p P → P = 0

theorem cubicEquation_closure_iff {κ : CubicFormat} {D : Fin κ.numColors → ℕ} {r : ℕ}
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

/-- Existence of a nonzero equation of degree `p` vanishing on `sigma_r` in balanced dimension `d`. -/
def HasBalancedEquation (κ : CubicFormat) (d r p : ℕ) : Prop :=
  ∃ P : CubicPoly κ (balancedDim κ d), P ≠ 0 ∧ CubicEquation κ (balancedDim κ d) r p P

/-- Least degree `alpha_r` of a nonzero homogeneous equation of `sigma_r` (`top` if none). -/
def alphaDeg (κ : CubicFormat) (d r : ℕ) : WithTop ℕ :=
  sInf { p : WithTop ℕ | ∃ n : ℕ, p = n ∧ HasBalancedEquation κ d r n }

/-- `k < alphaDeg κ d r` iff no nonzero homogeneous equation of degree `<= k` vanishes on `sigma_r`. -/
theorem lt_alphaDeg_iff {κ : CubicFormat} {d r k : ℕ} :
    (k : WithTop ℕ) < alphaDeg κ d r ↔
    ∀ p ≤ k, CubicNoEquation κ (balancedDim κ d) r p := by
  constructor
  · intro h p hp P hP
    by_contra hne
    have hmem : (p : WithTop ℕ) ∈
        { q : WithTop ℕ | ∃ n : ℕ, q = n ∧ HasBalancedEquation κ d r n } :=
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

/-- `k <= alphaDeg κ d r` iff no nonzero equation of degree `< k` vanishes on `sigma_r`. -/
theorem le_alphaDeg_of_noEquation {κ : CubicFormat} {d r k : ℕ}
    (h : ∀ p < k, CubicNoEquation κ (balancedDim κ d) r p) :
    (k : WithTop ℕ) ≤ alphaDeg κ d r := by
  apply le_sInf
  rintro q ⟨n, rfl, P, hne, hEq⟩
  by_contra hlt
  push Not at hlt
  exact hne (h n (WithTop.coe_lt_coe.mp hlt) P hEq)

end VarietiesAndAlpha

section PolarizedForms

variable {κ : CubicFormat} {D : Fin κ.numColors → ℕ} {T : Type}

/-- Raw word assigning a basis letter in `Fin (D c)` to each elementary position `(t, j)`. -/
abbrev CubicWord (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (T : Type) :=
  (c : Fin κ.numColors) → T × Fin (κ.kappa c) → Fin (D c)

/-- Multilinear form in raw word coordinates. -/
abbrev CubicForm (κ : CubicFormat) (D : Fin κ.numColors → ℕ) (T : Type) :=
  CubicWord κ D T → ℂ

/-- Action of a color-wise permutation on a word. -/
def moveCubicWord (π : (c : Fin κ.numColors) → Perm (T × Fin (κ.kappa c)))
    (w : CubicWord κ D T) : CubicWord κ D T :=
  fun c p => w c (π c p)

/-- Simultaneous slot permutation across all colors. -/
def slotPerm (σ : Perm T) : (c : Fin κ.numColors) → Perm (T × Fin (κ.kappa c)) :=
  fun _ => Equiv.prodCongr σ (Equiv.refl _)

/-- Within-slot internal permutation of copies of each color. -/
def internalPerm (τ : T → (c : Fin κ.numColors) → Perm (Fin (κ.kappa c))) :
    (c : Fin κ.numColors) → Perm (T × Fin (κ.kappa c)) :=
  fun c =>
    { toFun := fun ⟨t, j⟩ => (t, τ t c j)
      invFun := fun ⟨t, j⟩ => (t, (τ t c)⁻¹ j)
      left_inv := fun ⟨t, j⟩ => by simp
      right_inv := fun ⟨t, j⟩ => by simp }

/-- Block permutation supported on a subset of slots `S : Finset T`. -/
def blockPerm [DecidableEq T] (S : Finset T)
    (π : (c : Fin κ.numColors) → Perm (↥S × Fin (κ.kappa c))) :
    (c : Fin κ.numColors) → Perm (T × Fin (κ.kappa c)) :=
  fun c =>
    { toFun := fun p =>
        if h : p.1 ∈ S then
          let q := π c (⟨p.1, h⟩, p.2)
          (q.1.val, q.2)
        else p
      invFun := fun p =>
        if h : p.1 ∈ S then
          let q := (π c)⁻¹ (⟨p.1, h⟩, p.2)
          (q.1.val, q.2)
        else p
      left_inv := fun ⟨t, j⟩ => by
        by_cases ht : t ∈ S
        · simp only [dite_eq_left ht]
          have hmem : (π c (⟨t, ht⟩, j)).1.val ∈ S := (π c (⟨t, ht⟩, j)).1.property
          rw [dite_eq_left hmem]
          simp only [Subtype.coe_eta, Prod.mk.eta, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply]
        · simp only [dite_eq_right ht]
      right_inv := fun ⟨t, j⟩ => by
        by_cases ht : t ∈ S
        · simp only [dite_eq_left ht]
          have hmem : ((π c)⁻¹ (⟨t, ht⟩, j)).1.val ∈ S := ((π c)⁻¹ (⟨t, ht⟩, j)).1.property
          rw [dite_eq_left hmem]
          simp only [Subtype.coe_eta, Prod.mk.eta, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply]
        · simp only [dite_eq_right ht] }

/-- Full slot and internal symmetry of a polarized cubic form. -/
def CubicInv (f : CubicForm κ D T) : Prop :=
  (∀ σ : Perm T, ∀ w, f (moveCubicWord (slotPerm σ) w) = f w) ∧
  (∀ τ : T → (c : Fin κ.numColors) → Perm (Fin (κ.kappa c)),
    ∀ w, f (moveCubicWord (internalPerm τ) w) = f w)

/-- Sort a `Fin k -> Fin d` tuple into a `MonotoneTuple d k`. -/
def sortTuple {d k : ℕ} (g : Fin k → Fin d) : MonotoneTuple d k :=
  ⟨g ∘ Tuple.sort g, Tuple.monotone_sort g⟩

lemma sortTuple_comp_perm {d k : ℕ} (g : Fin k → Fin d) (σ : Perm (Fin k)) :
    sortTuple (g ∘ σ) = sortTuple g := by
  apply Subtype.ext
  have hsort : ∀ (u : Fin k → Fin d),
      (List.ofFn (u ∘ Tuple.sort u)).Pairwise (· ≤ ·) := fun u => by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact Tuple.monotone_sort u (Fin.mk_le_mk.mpr hij.le)
  have hperm_ofFn : ∀ (u : Fin k → Fin d) (τ : Perm (Fin k)),
      (List.ofFn (u ∘ τ)).Perm (List.ofFn u) := fun u τ => by
    rw [List.perm_iff_count]
    intro x
    rw [List.count_ofFn, List.count_ofFn]
    refine Finset.card_bij (fun i _ => τ i)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
        exact hi)
      (fun i₁ _ i₂ _ h => τ.injective h)
      (fun j hj => ⟨τ⁻¹ j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hj ⊢
        exact hj, by simp⟩)
  have hperm : (List.ofFn ((g ∘ σ) ∘ Tuple.sort (g ∘ σ))).Perm (List.ofFn (g ∘ Tuple.sort g)) :=
    ((hperm_ofFn (g ∘ σ) (Tuple.sort (g ∘ σ))).trans (hperm_ofFn g σ)).trans
      (hperm_ofFn g (Tuple.sort g)).symm
  have hlist := List.Perm.eq_of_pairwise' (hsort (g ∘ σ)) (hsort g) hperm
  funext j
  have := congrArg (fun l : List (Fin d) => l[j.val]?) hlist
  simpa [sortTuple, List.getElem?_ofFn, j.isLt] using this

/-- Sorted symmetric multi-index read from slot `t` of a word `w`. -/
def slotIdx (w : CubicWord κ D T) (t : T) : SymBasisIdx κ D :=
  fun c => sortTuple (fun j => w c (t, j))

/-- Multilinear evaluation of `f` on `u : T -> SymTensor κ D`. -/
def cubicEval [Fintype T] (f : CubicForm κ D T) (u : T → SymTensor κ D) : ℂ :=
  ∑ w : CubicWord κ D T, f w * ∏ t : T, u t (slotIdx w t)

/-- Diagonal evaluation `f(x, ..., x)` on `x : SymTensor κ D`. -/
def cubicDiag [Fintype T] (f : CubicForm κ D T) (x : SymTensor κ D) : ℂ :=
  cubicEval f (fun _ => x)

lemma cubicEval_perm [Fintype T] {f : CubicForm κ D T} (hf : CubicInv f)
    (σ : Perm T) (u : T → SymTensor κ D) :
    cubicEval f (u ∘ σ) = cubicEval f u := by
  unfold cubicEval
  let eW : CubicWord κ D T ≃ CubicWord κ D T :=
    { toFun := moveCubicWord (slotPerm σ⁻¹)
      invFun := moveCubicWord (slotPerm σ)
      left_inv := fun w => by funext c ⟨t, j⟩; simp [moveCubicWord, slotPerm]
      right_inv := fun w => by funext c ⟨t, j⟩; simp [moveCubicWord, slotPerm] }
  refine Fintype.sum_equiv eW _ _ fun w => ?_
  congr 1
  · exact (hf.1 σ⁻¹ w).symm
  · refine Fintype.prod_equiv σ _ _ fun t => ?_
    change u (σ t) (slotIdx w t) = u (σ t) (slotIdx (moveCubicWord (slotPerm σ⁻¹) w) (σ t))
    congr 1
    funext c
    simp [slotIdx, moveCubicWord, slotPerm]

/-- Block symmetrization projector `cubicProject S f` on a block `S : Finset T`. -/
def cubicProject [DecidableEq T] (S : Finset T) (f : CubicForm κ D T) : CubicForm κ D T :=
  let G := (c : Fin κ.numColors) → Perm (↥S × Fin (κ.kappa c))
  fun w => ((Fintype.card G : ℕ) : ℂ)⁻¹ * ∑ π : G, f (moveCubicWord (blockPerm S π) w)

/-- Sequential application of block projectors for a list of blocks. -/
def cubicProjections [DecidableEq T] : List (Finset T) → CubicForm κ D T → CubicForm κ D T
  | [], f => f
  | S :: L, f => cubicProjections L (cubicProject S f)

/-- Partition of a finite slot set `A` into nonempty blocks. -/
inductive CubicCover [DecidableEq T] : Finset T → List (Finset T) → Prop
  | nil : CubicCover ∅ []
  | cons {S A L} : S ⊆ A → S.Nonempty → CubicCover (A \ S) L → CubicCover A (S :: L)

/-- Existence of a surviving block cover of `univ` by at most `r` blocks. -/
def CubicSurvives [Fintype T] [DecidableEq T] (f : CubicForm κ D T) (r : ℕ) : Prop :=
  ∃ L : List (Finset T), CubicCover univ L ∧ L.length ≤ r ∧ cubicProjections L f ≠ 0

lemma singletons_cover [DecidableEq T] (A : Finset T) :
    ∃ L : List (Finset T), CubicCover A L ∧ L.length = A.card ∧ ∀ S ∈ L, S.card = 1 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], .nil, rfl, fun _ h => (List.not_mem_nil h).elim⟩
    · obtain ⟨L, hL, hlen, hcard⟩ := ih (A.erase a) (erase_ssubset ha)
      have hdiff : A \ {a} = A.erase a := by ext x; simp [and_comm]
      refine ⟨{a} :: L, .cons (singleton_subset_iff.mpr ha) (singleton_nonempty a) (hdiff ▸ hL),
        ?_, fun S hS => ?_⟩
      · rw [List.length_cons, hlen, card_erase_of_mem ha]
        have := card_pos.mpr ⟨a, ha⟩
        omega
      · rcases List.mem_cons.mp hS with rfl | hmem
        · exact card_singleton a
        · exact hcard S hmem

theorem cubicProject_singleton [DecidableEq T] {f : CubicForm κ D T}
    (hf : CubicInv f) (t : T) : cubicProject {t} f = f := by
  funext w
  let G := (c : Fin κ.numColors) → Perm (↥({t} : Finset T) × Fin (κ.kappa c))
  have hcard : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cubicProject
  have hterm : ∀ π : G, f (moveCubicWord (blockPerm {t} π) w) = f w := by
    intro π
    let τ : T → (c : Fin κ.numColors) → Perm (Fin (κ.kappa c)) := fun s c =>
      if s = t then
        { toFun := fun j => (π c (⟨t, mem_singleton_self t⟩, j)).2
          invFun := fun j => ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2
          left_inv := fun j => by
            have h1 : (π c (⟨t, mem_singleton_self t⟩, j)).1 = ⟨t, mem_singleton_self t⟩ :=
              Subtype.ext (mem_singleton.mp (π c (⟨t, mem_singleton_self t⟩, j)).1.property)
            have hpair : (⟨t, mem_singleton_self t⟩, (π c (⟨t, mem_singleton_self t⟩, j)).2) =
                π c (⟨t, mem_singleton_self t⟩, j) := Prod.ext h1.symm rfl
            change ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, (π c (⟨t, mem_singleton_self t⟩, j)).2)).2 = j
            rw [hpair]; simp
          right_inv := fun j => by
            have h1 : ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).1 = ⟨t, mem_singleton_self t⟩ :=
              Subtype.ext (mem_singleton.mp ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).1.property)
            have hpair : (⟨t, mem_singleton_self t⟩, ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2) =
                (π c)⁻¹ (⟨t, mem_singleton_self t⟩, j) := Prod.ext h1.symm rfl
            change (π c (⟨t, mem_singleton_self t⟩, ((π c)⁻¹ (⟨t, mem_singleton_self t⟩, j)).2)).2 = j
            rw [hpair]; simp }
      else 1
    have heq : moveCubicWord (blockPerm {t} π) w = moveCubicWord (internalPerm τ) w := by
      funext c ⟨s, j⟩
      by_cases hs : s = t
      · subst hs
        have h1 : (π c (⟨s, mem_singleton_self s⟩, j)).1 = ⟨s, mem_singleton_self s⟩ :=
          Subtype.ext (mem_singleton.mp (π c (⟨s, mem_singleton_self s⟩, j)).1.property)
        simp [moveCubicWord, blockPerm, internalPerm, τ, h1]
      · simp [moveCubicWord, blockPerm, internalPerm, τ, hs]
    rw [heq, hf.2 τ w]
  rw [sum_congr rfl fun π _ => hterm π, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Every nonzero `CubicInv` form of degree `p` survives with `p` singletons. -/
theorem cubicSurvives_self {p : ℕ} {f : CubicForm κ D (Fin p)} (hf : CubicInv f) (hne : f ≠ 0) :
    CubicSurvives f p := by
  obtain ⟨L, hL, hlen, hcards⟩ := singletons_cover (univ : Finset (Fin p))
  have hid : ∀ M : List (Finset (Fin p)), (∀ S ∈ M, S.card = 1) → cubicProjections M f = f := by
    intro M hM
    induction M with
    | nil => rfl
    | cons S M ih =>
      obtain ⟨t, rfl⟩ := card_eq_one.mp (hM S (List.mem_cons_self ..))
      change cubicProjections M (cubicProject {t} f) = f
      rw [cubicProject_singleton hf t]
      exact ih fun U hU => hM U (List.mem_cons_of_mem _ hU)
  refine ⟨L, hL, ?_, by rw [hid L hcards]; exact hne⟩
  rw [hlen, card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- Unconditional polarization of any homogeneous degree-`p` polynomial on `V_kappa(D)` to a
`CubicInv` multilinear form. -/
theorem cubic_polarization {p : ℕ} (P : CubicPoly κ D) (hP : P.IsHomogeneous p) :
    ∃ f : CubicForm κ D (Fin p), CubicInv f ∧ ∀ x : SymTensor κ D, cubicDiag f x = eval x P := by
  have one : ∀ m : ↥P.support,
      ∃ f : CubicForm κ D (Fin p), CubicInv f ∧
        ∀ x : SymTensor κ D, cubicDiag f x = eval x (monomial m.val (P.coeff m.val)) := by
    intro m
    have hdeg : ∑ idx : SymBasisIdx κ D, m.val idx = p := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp m.property)
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin p) =
      Fintype.card (Σ idx : SymBasisIdx κ D, Fin (m.val idx)) by simp [Fintype.card_sigma, hdeg])
    let w₀ : CubicWord κ D (Fin p) := fun c ⟨t, j⟩ => ((e t).1 c).val j
    let G := Perm (Fin p) × (Fin p → (c : Fin κ.numColors) → Perm (Fin (κ.kappa c)))
    let act (g : G) (w : CubicWord κ D (Fin p)) : CubicWord κ D (Fin p) :=
      moveCubicWord (slotPerm g.1) (moveCubicWord (internalPerm g.2) w)
    let c₀ := P.coeff m.val
    let f : CubicForm κ D (Fin p) := fun w =>
      ((Fintype.card G : ℕ) : ℂ)⁻¹ * ∑ g : G, if w = act g w₀ then c₀ else 0
    have hcardG : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro σ w
      unfold f
      congr 1
      let eqv : G ≃ G :=
        { toFun := fun ⟨π, τ⟩ => ⟨π * σ⁻¹, τ⟩
          invFun := fun ⟨π, τ⟩ => ⟨π * σ, τ⟩
          left_inv := fun ⟨π, τ⟩ => by ext <;> simp
          right_inv := fun ⟨π, τ⟩ => by ext <;> simp }
      refine Fintype.sum_equiv eqv _ _ fun ⟨π, τ⟩ => ?_
      have hiff : moveCubicWord (slotPerm σ) w = act ⟨π, τ⟩ w₀ ↔
          w = act (eqv ⟨π, τ⟩) w₀ := by
        constructor
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (σ⁻¹ t, j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (σ t, j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
      simp [hiff]
    · intro τ₀ w
      unfold f
      congr 1
      let eqv : G ≃ G :=
        { toFun := fun ⟨π, τ⟩ => ⟨π, fun t c => τ t c * (τ₀ (π⁻¹ t) c)⁻¹⟩
          invFun := fun ⟨π, τ⟩ => ⟨π, fun t c => τ t c * τ₀ (π⁻¹ t) c⟩
          left_inv := fun ⟨π, τ⟩ => by ext <;> simp
          right_inv := fun ⟨π, τ⟩ => by ext <;> simp }
      refine Fintype.sum_equiv eqv _ _ fun ⟨π, τ⟩ => ?_
      have hiff : moveCubicWord (internalPerm τ₀) w = act ⟨π, τ⟩ w₀ ↔
          w = act (eqv ⟨π, τ⟩) w₀ := by
        constructor
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (t, (τ₀ t c)⁻¹ j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (t, τ₀ t c j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
      simp [hiff]
    · intro x
      unfold cubicDiag cubicEval f
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      have hprod_act (g : G) : (∏ t : Fin p, x (slotIdx (act g w₀) t)) =
          ∏ t : Fin p, x (slotIdx w₀ t) := by
        have hslot : ∀ t : Fin p, slotIdx (act g w₀) t = slotIdx w₀ (g.1 t) := by
          intro t
          funext c
          exact sortTuple_comp_perm (fun j => w₀ c (g.1 t, j)) (g.2 (g.1 t) c)
        simp_rw [hslot]
        exact Equiv.prod_comp g.1 (fun t => x (slotIdx w₀ t))
      simp_rw [hprod_act]
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hcardG, one_mul]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      have hprod : (∏ t : Fin p, x (slotIdx w₀ t)) = ∏ idx : SymBasisIdx κ D, x idx ^ m.val idx := by
        have hw₀ : ∀ t : Fin p, slotIdx w₀ t = (e t).1 := by
          intro t; funext c
          apply Subtype.ext
          change ((e t).1 c).val ∘ Tuple.sort ((e t).1 c).val = ((e t).1 c).val
          rw [Tuple.sort_eq_refl_iff_monotone.mpr ((e t).1 c).property]; rfl
        simp_rw [hw₀]
        have he := Equiv.prod_comp e (fun b : Σ idx : SymBasisIdx κ D, Fin (m.val idx) => x b.1)
        rw [Fintype.prod_sigma] at he
        simpa using he
      rw [hprod]
  choose g hg he using one
  refine ⟨fun w => ∑ m : ↥P.support, g m w, ⟨?_, ?_⟩, ?_⟩
  · intro σ w; exact sum_congr rfl fun m _ => (hg m).1 σ w
  · intro τ w; exact sum_congr rfl fun m _ => (hg m).2 τ w
  · intro x
    conv_rhs => rw [P.as_sum, ← sum_attach, map_sum]
    unfold cubicDiag cubicEval
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun m _ => he m x

/-- Fiber-count bijection: two functions on a finite type with equal fiber sizes differ by a
permutation of the domain. -/
private lemma exists_perm_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (u₁ u₂ : α → β)
    (hcard : ∀ b : β, (univ.filter fun a => u₁ a = b).card = (univ.filter fun a => u₂ a = b).card) :
    ∃ π : Perm α, ∀ a, u₁ (π a) = u₂ a := by
  have heq_sub : ∀ b : β, Fintype.card {a : α // u₂ a = b} = Fintype.card {a : α // u₁ a = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard b]
  let eFib : ∀ b : β, {a : α // u₂ a = b} ≃ {a : α // u₁ a = b} :=
    fun b => Fintype.equivOfCardEq (heq_sub b)
  let π : Perm α :=
    (Equiv.sigmaFiberEquiv u₂).symm.trans ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv u₁))
  refine ⟨π, fun a => ?_⟩
  change u₁ ((eFib (u₂ a) ⟨a, rfl⟩).val) = u₂ a
  exact (eFib (u₂ a) ⟨a, rfl⟩).property

private lemma prod_X_eq_monomial {ι : Type*} (s : Finset ι) {σ : Type*}
    (f : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ ℂ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finsupp_sum_apply_eq_card {ι σ : Type*} [DecidableEq σ]
    (s : Finset ι) (f : ι → σ) (x : σ) :
    (∑ i ∈ s, Finsupp.single (f i) (1 : ℕ)) x = (s.filter fun i => f i = x).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, add_apply, ih, Finsupp.single_apply, Finset.filter_insert]
    by_cases hax : f a = x
    · rw [ite_eq_left hax.symm, ite_eq_left hax, Finset.card_insert_of_notMem (by simp [ha])]; omega
    · rw [ite_eq_right (Ne.symm hax), ite_eq_right hax, zero_add]

/-- Multilinear vanishing from vanishing on spans (via `MvPolynomial.funext`). -/
theorem cubicEval_span [Fintype T] {R : Type} [Fintype R] {f : CubicForm κ D T}
    (hf : CubicInv f) (V : R → SymTensor κ D)
    (hz : ∀ z : R → ℂ, cubicDiag f (fun idx => ∑ i, z i * V i idx) = 0) (b₀ : T → R) :
    cubicEval f (V ∘ b₀) = 0 := by
  let hist (b : T → R) : R →₀ ℕ := ∑ t : T, Finsupp.single (b t) 1
  let Q : MvPolynomial R ℂ :=
    ∑ b : T → R, C (cubicEval f (V ∘ b)) * ∏ t : T, MvPolynomial.X (b t)
  have hQ_eval : ∀ z : R → ℂ, eval z Q = 0 := by
    intro z
    rw [← hz z]
    unfold Q cubicDiag cubicEval
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
    simp_rw [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [Function.comp_apply]
    ring
  have hQ0 : Q = 0 := MvPolynomial.funext fun z => by rw [hQ_eval z, map_zero]
  have hQ_mon : Q = ∑ b : T → R, monomial (hist b) (cubicEval f (V ∘ b)) := by
    unfold Q hist
    refine sum_congr rfl fun b _ => ?_
    rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff := congrArg (fun P : MvPolynomial R ℂ => P.coeff (hist b₀)) hQ0
  rw [hQ_mon, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
  simp only [MvPolynomial.coeff_monomial, eq_comm (a := hist b₀)] at hcoeff
  let S := univ.filter fun b : T → R => hist b = hist b₀
  have hconst : ∀ b ∈ S, cubicEval f (V ∘ b) = cubicEval f (V ∘ b₀) := by
    intro b hb
    have hhist : hist b = hist b₀ := (mem_filter.mp hb).2
    have hfib : ∀ r : R, (univ.filter fun t : T => b₀ t = r).card =
        (univ.filter fun t : T => b t = r).card := by
      intro r
      have := congrArg (fun m : R →₀ ℕ => m r) hhist.symm
      simpa only [hist, finsupp_sum_apply_eq_card] using this
    obtain ⟨π, hπ⟩ := exists_perm_of_fiber_card_eq b₀ b hfib
    have hcomp : V ∘ b = (V ∘ b₀) ∘ π := funext fun t => by simp [hπ t]
    rw [hcomp, cubicEval_perm hf π (V ∘ b₀)]
  have hsum_eq : (∑ b : T → R, if hist b = hist b₀ then cubicEval f (V ∘ b) else 0) =
      (S.card : ℂ) * cubicEval f (V ∘ b₀) := by
    rw [← Finset.sum_filter, sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hcoeff
  have hSpos : (S.card : ℂ) ≠ 0 := by
    have hmem : b₀ ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨b₀, hmem⟩).ne'
  exact (mul_eq_zero.mp hcoeff).resolve_left hSpos

/-- Product group of block permutations for a cover `L`. -/
abbrev CoverGroup (κ : CubicFormat) {T : Type} (L : List (Finset T)) :=
  (i : Fin L.length) → (c : Fin κ.numColors) → Perm (↥(L[i]) × Fin (κ.kappa c))

/-- Recursive application of a `CoverGroup` element to a word (matching `cubicProjections` order). -/
def applyCoverGroup [DecidableEq T] :
    (L : List (Finset T)) → CoverGroup κ L → CubicWord κ D T → CubicWord κ D T
  | [], _, w => w
  | S :: L, g, w =>
      moveCubicWord (blockPerm S (g 0)) (applyCoverGroup L (fun i => g i.succ) w)

private lemma cubicCover_props [DecidableEq T] {A : Finset T} {L : List (Finset T)}
    (hL : CubicCover A L) :
    (∀ i : Fin L.length, L[i] ⊆ A) ∧
    (∀ i j : Fin L.length, i ≠ j → Disjoint (L[i]) (L[j])) ∧
    (∀ t ∈ A, ∃! i : Fin L.length, t ∈ L[i]) := by
  induction hL with
  | nil =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun _ ht => (Finset.notMem_empty _ ht).elim⟩
  | @cons S A L hSA _ hrest ih =>
    obtain ⟨hsub, hdisj, huniq⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hSA (fun j => (hsub j).trans sdiff_subset) i
    · intro i j hne
      revert hne
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hne
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun t htS htL =>
          (mem_sdiff.mp (hsub j' htL)).2 htS
      · exact Finset.disjoint_right.mpr fun t htS htL =>
          (mem_sdiff.mp (hsub i' htL)).2 htS
      · exact hdisj i' j' (fun h => hne (congrArg Fin.succ h))
    · intro t htA
      by_cases htS : t ∈ S
      · refine ⟨0, htS, fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
        exact ((mem_sdiff.mp (hsub j hj)).2 htS).elim
      · obtain ⟨j, hj, hj_uniq⟩ := huniq t (mem_sdiff.mpr ⟨htA, htS⟩)
        refine ⟨j.succ, hj, fun i hi => ?_⟩
        refine Fin.cases (fun h => (htS h).elim) (fun i' hi' => congrArg Fin.succ (hj_uniq i' hi')) i hi

private lemma applyCoverGroup_of_not_mem [DecidableEq T] :
    ∀ (L : List (Finset T)) (g : CoverGroup κ L) (w : CubicWord κ D T)
      (c : Fin κ.numColors) (x : T) (k : Fin (κ.kappa c)),
      (∀ i : Fin L.length, x ∉ L[i]) →
      applyCoverGroup L g w c (x, k) = w c (x, k)
  | [], _, _, _, _, _, _ => rfl
  | S :: L, g, w, c, x, k, hnot => by
    have hxS : x ∉ S := hnot 0
    have hxL : ∀ i : Fin L.length, x ∉ L[i] := fun i => hnot i.succ
    change moveCubicWord (blockPerm S (g 0)) (applyCoverGroup L (fun i => g i.succ) w) c (x, k) = _
    simp only [moveCubicWord, blockPerm, Equiv.coe_fn_mk]
    rw [dite_eq_right hxS]
    exact applyCoverGroup_of_not_mem L (fun i => g i.succ) w c x k hxL

private lemma applyCoverGroup_at_mem [DecidableEq T] {A : Finset T} {L : List (Finset T)}
    (hL : CubicCover A L) (g : CoverGroup κ L) (w : CubicWord κ D T)
    (i : Fin L.length) (c : Fin κ.numColors) (t : T) (ht : t ∈ L[i]) (j : Fin (κ.kappa c)) :
    applyCoverGroup L g w c (t, j) =
      let q := g i c (⟨t, ht⟩, j)
      w c (q.1.val, q.2) := by
  induction hL generalizing w with
  | nil => exact i.elim0
  | @cons S A L hSA _ hrest ih =>
    obtain ⟨hsub, _, _⟩ := cubicCover_props hrest
    have hdisjS : ∀ k : Fin L.length, Disjoint S L[k] := fun k =>
      Finset.disjoint_left.mpr fun x hxS hxL => (mem_sdiff.mp (hsub k hxL)).2 hxS
    refine Fin.cases ?_ (fun i' => ?_) i ht
    · intro htS
      have htS' : t ∈ S := htS
      change moveCubicWord (blockPerm S (g 0)) (applyCoverGroup L (fun k => g k.succ) w) c (t, j) = _
      simp only [moveCubicWord, blockPerm, Equiv.coe_fn_mk]
      rw [dite_eq_left htS']
      exact applyCoverGroup_of_not_mem L (fun k => g k.succ) w c
        (g 0 c (⟨t, htS'⟩, j)).1.val (g 0 c (⟨t, htS'⟩, j)).2 fun k hk =>
          Finset.disjoint_left.mp (hdisjS k) (g 0 c (⟨t, htS'⟩, j)).1.property hk
    · intro hti'
      have htnotS : t ∉ S := fun htS => Finset.disjoint_left.mp (hdisjS i') htS hti'
      change moveCubicWord (blockPerm S (g 0)) (applyCoverGroup L (fun k => g k.succ) w) c (t, j) = _
      simp only [moveCubicWord, blockPerm, Equiv.coe_fn_mk]
      rw [dite_eq_right htnotS]
      exact ih (fun k => g k.succ) w i' hti'

private lemma applyCoverGroup_one [Fintype T] [DecidableEq T] {L : List (Finset T)}
    (hL : CubicCover univ L) (w : CubicWord κ D T) :
    applyCoverGroup L 1 w = w := by
  funext c ⟨t, j⟩
  obtain ⟨i, hti, _⟩ := (cubicCover_props hL).2.2 t (mem_univ t)
  rw [applyCoverGroup_at_mem hL 1 w i c t hti j]
  simp

private lemma applyCoverGroup_mul [Fintype T] [DecidableEq T] {L : List (Finset T)}
    (hL : CubicCover univ L) (g₁ g₂ : CoverGroup κ L) (w : CubicWord κ D T) :
    applyCoverGroup L (g₁ * g₂) w = applyCoverGroup L g₂ (applyCoverGroup L g₁ w) := by
  funext c ⟨t, j⟩
  obtain ⟨i, hti, _⟩ := (cubicCover_props hL).2.2 t (mem_univ t)
  rw [applyCoverGroup_at_mem hL (g₁ * g₂) w i c t hti j,
    applyCoverGroup_at_mem hL g₂ (applyCoverGroup L g₁ w) i c t hti j]
  dsimp only
  set q₂ := g₂ i c (⟨t, hti⟩, j)
  rw [applyCoverGroup_at_mem hL g₁ w i c q₂.1.val q₂.1.property q₂.2]
  simp [q₂, Equiv.Perm.mul_apply]

private lemma cubicProjections_eq_avg [DecidableEq T] (L : List (Finset T))
    (f : CubicForm κ D T) (w : CubicWord κ D T) :
    cubicProjections L f w =
      ((Fintype.card (CoverGroup κ L) : ℕ) : ℂ)⁻¹ *
        ∑ g : CoverGroup κ L, f (applyCoverGroup L g w) := by
  induction L generalizing f w with
  | nil =>
    have hcard : Fintype.card (CoverGroup κ ([] : List (Finset T))) = 1 := by
      simp [CoverGroup]
    simp [cubicProjections, applyCoverGroup, hcard]
  | cons S L ih =>
    change cubicProjections L (cubicProject S f) w = _
    rw [ih (cubicProject S f) w]
    unfold cubicProject
    let G0 := (c : Fin κ.numColors) → Perm (↥S × Fin (κ.kappa c))
    let eG : CoverGroup κ (S :: L) ≃ G0 × CoverGroup κ L :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p i => Fin.cases p.1 p.2 i
        left_inv := fun g => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨g0, gL⟩ => by ext <;> rfl }
    have hcard : ((Fintype.card (CoverGroup κ (S :: L)) : ℕ) : ℂ) =
        ((Fintype.card G0 : ℕ) : ℂ) * ((Fintype.card (CoverGroup κ L) : ℕ) : ℂ) := by
      have hnat : Fintype.card (CoverGroup κ (S :: L)) =
          Fintype.card G0 * Fintype.card (CoverGroup κ L) := by
        rw [Fintype.card_congr eG, Fintype.card_prod]
      exact_mod_cast hnat
    have hsum : ∑ g : CoverGroup κ (S :: L), f (applyCoverGroup (S :: L) g w) =
        ∑ gL : CoverGroup κ L, ∑ g0 : G0,
          f (moveCubicWord (blockPerm S g0) (applyCoverGroup L gL w)) := by
      rw [← Equiv.sum_comp eG.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun gL _ => sum_congr rfl fun g0 _ => ?_
      rfl
    rw [hcard, mul_inv, hsum, ← Finset.mul_sum, ← mul_assoc, mul_comm (((Fintype.card G0 : ℕ) : ℂ)⁻¹)]

set_option maxHeartbeats 800000 in
/-- A surviving cover of `univ` by at most `r` blocks certifies a witness in `secantSums` where
`cubicDiag f` is nonzero (unconditional across all three cubic formats). -/
theorem cubic_partition_witness [Fintype T] [DecidableEq T] {r : ℕ}
    {f : CubicForm κ D T} {L : List (Finset T)}
    (hL : CubicCover univ L) (hf : CubicInv f) (hne : cubicProjections L f ≠ 0)
    (hlen : L.length ≤ r) :
    ∃ (z : Fin r → ℂ) (v : Fin r → SymFactors κ D), cubicDiag f (secantSum r z v) ≠ 0 := by
  by_contra hvan
  push Not at hvan
  obtain ⟨_, hdisj, huniq⟩ := cubicCover_props hL
  let idxOf (t : T) : Fin L.length := (huniq t (mem_univ t)).choose
  have hmem_idx : ∀ t : T, t ∈ L[idxOf t] := fun t => (huniq t (mem_univ t)).choose_spec.1
  have hidx_eq : ∀ (t : T) (i : Fin L.length), t ∈ L[i] → idxOf t = i := fun t i hi =>
    ((huniq t (mem_univ t)).choose_spec.2 i hi).symm
  let b (t : T) : Fin r := ⟨(idxOf t).val, lt_of_lt_of_le (idxOf t).isLt hlen⟩
  -- Step 1: multilinear vanishing on pure tensors grouped by block index `b`
  have hpure_zero : ∀ v : Fin r → SymFactors κ D,
      cubicEval f (fun t => pureTensor (v (b t))) = 0 := by
    intro v
    have hspan := cubicEval_span hf (fun i => pureTensor (v i)) (fun z => hvan z v) b
    exact hspan
  -- Step 2: form the polynomial Q_L in factor variables and apply MvPolynomial.funext
  let Var := Fin r × Σ c : Fin κ.numColors, Fin (D c)
  let wordMono (w : CubicWord κ D T) : Var →₀ ℕ :=
    ∑ c : Fin κ.numColors, ∑ p : T × Fin (κ.kappa c),
      Finsupp.single (b p.1, ⟨c, w c p⟩) 1
  let Q : MvPolynomial Var ℂ :=
    ∑ w : CubicWord κ D T, C (f w) *
      ∏ c : Fin κ.numColors, ∏ p : T × Fin (κ.kappa c),
        MvPolynomial.X (b p.1, ⟨c, w c p⟩)
  have hQ_eval : ∀ v : Var → ℂ, eval v Q = 0 := by
    intro v
    let fv : Fin r → SymFactors κ D := fun i c a => v (i, ⟨c, a⟩)
    rw [← hpure_zero fv]
    unfold Q cubicEval pureTensor
    rw [map_sum]
    refine Finset.sum_congr (by ext w; simp) fun w _ => ?_
    rw [map_mul, eval_C]
    congr 1
    rw [map_prod]
    have hinner : ∀ c : Fin κ.numColors,
        eval v (∏ p : T × Fin (κ.kappa c), MvPolynomial.X (b p.1, ⟨c, w c p⟩)) =
        ∏ t : T, ∏ j : Fin (κ.kappa c), fv (b t) c (w c (t, j)) := fun c => by
      rw [map_prod, Fintype.prod_prod_type]
      refine prod_congr rfl fun t _ => prod_congr rfl fun j _ => by
        rw [eval_X]
    simp_rw [hinner]
    rw [Finset.prod_comm]
    refine prod_congr rfl fun t _ => prod_congr rfl fun c _ => ?_
    have hsort_prod : (∏ j : Fin (κ.kappa c), fv (b t) c ((slotIdx w t c).val j)) =
        ∏ j : Fin (κ.kappa c), fv (b t) c (w c (t, j)) :=
      Equiv.prod_comp (Tuple.sort (fun j => w c (t, j))) (fun j => fv (b t) c (w c (t, j)))
    exact hsort_prod.symm
  have hQ0 : Q = 0 := MvPolynomial.funext fun v => by rw [hQ_eval v, map_zero]
  have hQ_mon : Q = ∑ w : CubicWord κ D T, monomial (wordMono w) (f w) := by
    dsimp only [Q]
    refine Finset.sum_congr (by ext w; simp) fun w _ => ?_
    dsimp only [wordMono]
    have hprod_c : ∀ c : Fin κ.numColors,
        (∏ p : T × Fin (κ.kappa c), (MvPolynomial.X (b p.1, ⟨c, w c p⟩) : MvPolynomial Var ℂ)) =
          monomial (∑ p : T × Fin (κ.kappa c), Finsupp.single (b p.1, ⟨c, w c p⟩) 1) 1 := by
      intro c
      have hgen : ∀ (s : Finset (T × Fin (κ.kappa c))),
          (∏ p ∈ s, (MvPolynomial.X (b p.1, ⟨c, w c p⟩) : MvPolynomial Var ℂ)) =
            monomial (∑ p ∈ s, Finsupp.single (b p.1, ⟨c, w c p⟩) 1) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      exact hgen univ
    simp_rw [hprod_c]
    have hprod_mon : ∀ (s : Finset (Fin κ.numColors)) (m : Fin κ.numColors → Var →₀ ℕ),
        (∏ c ∈ s, (monomial (m c) (1 : ℂ))) = monomial (∑ c ∈ s, m c) 1 := by
      intro s m
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a s ha ih =>
        rw [prod_insert ha, sum_insert ha, ih, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hprod_mon, MvPolynomial.C_mul_monomial, mul_one]
  -- Step 3: for every w₀, sum of f over words with wordMono w = wordMono w₀ vanishes
  have horbit_sum_zero : ∀ w₀ : CubicWord κ D T,
      ∑ w ∈ univ.filter (fun w => wordMono w = wordMono w₀), f w = 0 := by
    intro w₀
    have hc := congrArg (fun P : MvPolynomial Var ℂ => P.coeff (wordMono w₀)) hQ0
    rw [hQ_mon, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    simp only [MvPolynomial.coeff_monomial, eq_comm (a := wordMono w₀), ← Finset.sum_filter] at hc
    exact hc
  -- Step 4: wordMono w = wordMono w₀ iff w is in the CoverGroup-orbit of w₀
  have horbit_iff : ∀ (w₀ w : CubicWord κ D T),
      wordMono w = wordMono w₀ ↔ ∃ g : CoverGroup κ L, applyCoverGroup L g w₀ = w := by
    intro w₀ w
    constructor
    · intro hmono
      have hfib : ∀ (i : Fin L.length) (c : Fin κ.numColors) (a : Fin (D c)),
          (univ.filter fun q : ↥(L[i]) × Fin (κ.kappa c) => w₀ c (q.1.val, q.2) = a).card =
          (univ.filter fun q : ↥(L[i]) × Fin (κ.kappa c) => w c (q.1.val, q.2) = a).card := by
        intro i c a
        let x : Var := (⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, ⟨c, a⟩)
        have hcount : ∀ u : CubicWord κ D T,
            wordMono u x = (univ.filter fun q : ↥(L[i]) × Fin (κ.kappa c) => u c (q.1.val, q.2) = a).card := by
          intro u
          have hfs : ∀ (s : Finset (Fin κ.numColors)) (m : Fin κ.numColors → Var →₀ ℕ),
              (∑ c' ∈ s, m c') x = ∑ c' ∈ s, m c' x := by
            intro s m
            induction s using Finset.induction_on with
            | empty => simp
            | @insert c' s hc' ih => rw [sum_insert hc', sum_insert hc', add_apply, ih]
          unfold wordMono
          rw [hfs]
          rw [Finset.sum_eq_single c]
          · rw [finsupp_sum_apply_eq_card]
            refine Finset.card_bij (fun p hp => (⟨p.1, by
                have hpeq := (mem_filter.mp hp).2
                have hbi : b p.1 = ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩ := congrArg Prod.fst hpeq
                have hidx : idxOf p.1 = i := Fin.ext (by simpa [b] using congrArg Fin.val hbi)
                exact hidx ▸ hmem_idx p.1⟩, p.2)) ?_ ?_ ?_
            · intro p hp
              have hpeq := (mem_filter.mp hp).2
              have hca : (⟨c, u c p⟩ : Σ c' : Fin κ.numColors, Fin (D c')) = ⟨c, a⟩ :=
                congrArg Prod.snd hpeq
              simp only [mem_filter, mem_univ, true_and]
              exact eq_of_heq (Sigma.mk.inj_iff.mp hca).2
            · intro p₁ _ p₂ _ h
              exact Prod.ext (congrArg (fun q => q.1.val) h) (Prod.mk.inj h).2
            · intro ⟨⟨t, ht⟩, j⟩ hq
              have hua : u c (t, j) = a := (mem_filter.mp hq).2
              refine ⟨(t, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              exact Prod.ext (Fin.ext (by simp [b, x, hidx_eq t i ht]))
                (by simp [x, hua])
          · intro c' _ hc'ne
            rw [finsupp_sum_apply_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ heq
            exact hc'ne (congrArg (fun q : Var => q.2.1) heq)
          · intro hc; exact (hc (mem_univ c)).elim
        rw [← hcount w₀, ← hcount w, hmono]
      have hex_perm : ∀ (i : Fin L.length) (c : Fin κ.numColors),
          ∃ π : Perm (↥(L[i]) × Fin (κ.kappa c)),
            ∀ q : ↥(L[i]) × Fin (κ.kappa c), w₀ c ((π q).1.val, (π q).2) = w c (q.1.val, q.2) :=
        fun i c => exists_perm_of_fiber_card_eq
          (fun q : ↥(L[i]) × Fin (κ.kappa c) => w₀ c (q.1.val, q.2))
          (fun q : ↥(L[i]) × Fin (κ.kappa c) => w c (q.1.val, q.2))
          (hfib i c)
      choose g hg using hex_perm
      refine ⟨g, ?_⟩
      funext c ⟨t, j⟩
      rw [applyCoverGroup_at_mem hL g w₀ (idxOf t) c t (hmem_idx t) j]
      exact hg (idxOf t) c (⟨t, hmem_idx t⟩, j)
    · rintro ⟨g, rfl⟩
      unfold wordMono
      refine sum_congr rfl fun c _ => ?_
      have hcast_inv : ∀ (i j : Fin L.length) (_ : i = j) (x : T) (hx₁ : x ∈ L[i]) (hx₂ : x ∈ L[j])
          (k : Fin (κ.kappa c)),
          (((g j c)⁻¹ (⟨x, hx₂⟩, k)).1.val, ((g j c)⁻¹ (⟨x, hx₂⟩, k)).2) =
          (((g i c)⁻¹ (⟨x, hx₁⟩, k)).1.val, ((g i c)⁻¹ (⟨x, hx₁⟩, k)).2) := by
        rintro i _ rfl x hx₁ hx₂ k; rfl
      have hcast_fwd : ∀ (i j : Fin L.length) (_ : i = j) (x : T) (hx₁ : x ∈ L[i]) (hx₂ : x ∈ L[j])
          (k : Fin (κ.kappa c)),
          ((g j c (⟨x, hx₂⟩, k)).1.val, (g j c (⟨x, hx₂⟩, k)).2) =
          ((g i c (⟨x, hx₁⟩, k)).1.val, (g i c (⟨x, hx₁⟩, k)).2) := by
        rintro i _ rfl x hx₁ hx₂ k; rfl
      let eT : (T × Fin (κ.kappa c)) ≃ (T × Fin (κ.kappa c)) :=
        { toFun := fun p =>
            let q := g (idxOf p.1) c (⟨p.1, hmem_idx p.1⟩, p.2)
            (q.1.val, q.2)
          invFun := fun p =>
            let q := (g (idxOf p.1) c)⁻¹ (⟨p.1, hmem_idx p.1⟩, p.2)
            (q.1.val, q.2)
          left_inv := fun ⟨t, j⟩ => by
            dsimp only
            set q := g (idxOf t) c (⟨t, hmem_idx t⟩, j)
            have hq : idxOf q.1.val = idxOf t := hidx_eq q.1.val (idxOf t) q.1.property
            rw [hcast_inv (idxOf t) (idxOf q.1.val) hq.symm q.1.val q.1.property (hmem_idx q.1.val) q.2]
            simp [q]
          right_inv := fun ⟨t, j⟩ => by
            dsimp only
            set q := (g (idxOf t) c)⁻¹ (⟨t, hmem_idx t⟩, j)
            have hq : idxOf q.1.val = idxOf t := hidx_eq q.1.val (idxOf t) q.1.property
            rw [hcast_fwd (idxOf t) (idxOf q.1.val) hq.symm q.1.val q.1.property (hmem_idx q.1.val) q.2]
            simp [q] }
      refine Fintype.sum_equiv eT _ _ fun ⟨t, j⟩ => ?_
      have hw : applyCoverGroup L g w₀ c (t, j) = w₀ c (eT (t, j)) :=
        applyCoverGroup_at_mem hL g w₀ (idxOf t) c t (hmem_idx t) j
      have hb : b (eT (t, j)).1 = b t := by
        have hq : idxOf (eT (t, j)).1 = idxOf t :=
          hidx_eq _ (idxOf t) (g (idxOf t) c (⟨t, hmem_idx t⟩, j)).1.property
        simp [b, hq]
      rw [hw, hb]
  -- Step 5: orbit-stabilizer identity yields cubicProjections L f = 0, contradicting hne!
  apply hne
  funext w₀
  rw [cubicProjections_eq_avg L f w₀]
  let Orb : Finset (CubicWord κ D T) := univ.filter fun w => wordMono w = wordMono w₀
  let Stab : Finset (CoverGroup κ L) := univ.filter fun g => applyCoverGroup L g w₀ = w₀
  have hfib_card : ∀ w ∈ Orb,
      (univ.filter fun g : CoverGroup κ L => applyCoverGroup L g w₀ = w).card = Stab.card := by
    intro w hw
    obtain ⟨g₀, hg₀⟩ := (horbit_iff w₀ w).mp (mem_filter.mp hw).2
    refine Finset.card_bij (fun g _ => g * g₀⁻¹) ?_ ?_ ?_
    · intro g hg
      have hgw : applyCoverGroup L g w₀ = w := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [applyCoverGroup_mul hL, hgw, ← hg₀, ← applyCoverGroup_mul hL, mul_inv_cancel,
        applyCoverGroup_one hL]
    · intro g₁ _ g₂ _ h
      exact mul_right_cancel h
    · intro h hh
      have hh0 : applyCoverGroup L h w₀ = w₀ := (mem_filter.mp hh).2
      refine ⟨h * g₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [applyCoverGroup_mul hL, hh0, hg₀]
  have hgroup_sum : ∑ g : CoverGroup κ L, f (applyCoverGroup L g w₀) =
      (Stab.card : ℂ) * ∑ w ∈ Orb, f w := by
    have hpart : ∑ g : CoverGroup κ L, f (applyCoverGroup L g w₀) =
        ∑ w ∈ Orb, ∑ g ∈ univ.filter (fun g : CoverGroup κ L => applyCoverGroup L g w₀ = w),
          f (applyCoverGroup L g w₀) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : CoverGroup κ L => applyCoverGroup L g w₀)
        (t := Orb) (fun g _ => mem_filter.mpr ⟨mem_univ _, (horbit_iff w₀ _).mpr ⟨g, rfl⟩⟩)]
    rw [hpart, Finset.mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hconst : ∀ g ∈ univ.filter (fun g : CoverGroup κ L => applyCoverGroup L g w₀ = w),
        f (applyCoverGroup L g w₀) = f w := fun g hg => congrArg f (mem_filter.mp hg).2
    rw [sum_congr rfl hconst, sum_const, hfib_card w hw, nsmul_eq_mul]
  rw [hgroup_sum, horbit_sum_zero w₀, mul_zero, mul_zero]
  rfl

/-- Covering predicate for worst block count `W_cubic kappa p d`. -/
def CubicCovers (κ : CubicFormat) (p d r : ℕ) : Prop :=
  ∀ (D : Fin κ.numColors → ℕ), (∀ c, D c ≤ d) →
    ∀ f : CubicForm κ D (Fin p), CubicInv f → f ≠ 0 → CubicSurvives f r

private theorem cubicCovers_exist (κ : CubicFormat) (p d : ℕ) : ∃ r, CubicCovers κ p d r :=
  ⟨p, fun _ _ _ hf hn => cubicSurvives_self hf hn⟩

/-- Worst least number of blocks `W_kappa(p, d)` over all dimensions `<= d` and nonzero degree-`p`
forms in format `kappa`. -/
def W_cubic (κ : CubicFormat) (p d : ℕ) : ℕ :=
  Nat.find (cubicCovers_exist κ p d)

theorem W_cubic_spec (κ : CubicFormat) (p d : ℕ) : CubicCovers κ p d (W_cubic κ p d) :=
  Nat.find_spec (cubicCovers_exist κ p d)

theorem W_cubic_le {κ : CubicFormat} {p d r : ℕ} (h : CubicCovers κ p d r) :
    W_cubic κ p d ≤ r :=
  Nat.find_min' (cubicCovers_exist κ p d) h

theorem W_cubic_zero (κ : CubicFormat) (d : ℕ) : W_cubic κ 0 d = 0 :=
  Nat.eq_zero_of_le_zero (W_cubic_le fun _ _ _ hf hn => cubicSurvives_self hf hn)

theorem W_cubic_le_p (κ : CubicFormat) (p d : ℕ) : W_cubic κ p d ≤ p :=
  W_cubic_le fun _ _ _ hf hn => cubicSurvives_self hf hn

/-- Unconditional bridge from `W_cubic kappa p d <= r` to nonexistence of degree-`p` equations
on `sigma_r` in all three cubic formats. -/
theorem W_cubic_no_equation {κ : CubicFormat} {D : Fin κ.numColors → ℕ} {d r p : ℕ}
    (hD : ∀ c, D c ≤ d) (hr : W_cubic κ p d ≤ r) :
    CubicNoEquation κ D r p := by
  intro P hP
  obtain ⟨f, hf, he⟩ := cubic_polarization P hP.1
  by_cases hn : f = 0
  · apply MvPolynomial.funext
    intro x
    rw [← he, hn]
    simp [cubicDiag, cubicEval]
  obtain ⟨L, hL, hc, hne⟩ := W_cubic_spec κ p d D hD f hf hn
  obtain ⟨z, v, hv⟩ := cubic_partition_witness hL hf hne (hc.trans hr)
  exact (hv ((he _).trans ((cubicEquation_closure_iff P).mp hP.2 z v))).elim

/-- Singletons bound: `alpha_r >= r + 1` in all three cubic formats (`CubicNoEquation` for `p <= r`). -/
theorem cubic_elementary (κ : CubicFormat) (D : Fin κ.numColors → ℕ) {r p : ℕ} (hp : p ≤ r) :
    CubicNoEquation κ D r p := by
  let d := ∑ c : Fin κ.numColors, D c
  have hD : ∀ c, D c ≤ d := fun c => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  exact W_cubic_no_equation hD ((W_cubic_le_p κ p d).trans hp)

end PolarizedForms

end SecantQuant
