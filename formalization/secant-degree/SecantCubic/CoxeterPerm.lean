import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Symmetric Group Homomorphisms from Adjacent Transpositions

Elementary inductive construction of a group homomorphism `Perm (Fin N) →* G` from a
family `φ : Fin (N - 1) → G` satisfying the Coxeter type-A relations:
1. `φ i * φ i = 1`
2. `φ i * φ j = φ j * φ i` for `i + 2 ≤ j`
3. `φ i * φ (i + 1) * φ i = φ (i + 1) * φ i * φ (i + 1)`

The construction uses the canonical coset factorization `σ = cycle(σ(N)) * ι(τ)` by
induction on `N`, requiring no reduced-word or Matsumoto machinery.
-/

noncomputable section

namespace SecantCubic

open Equiv

namespace CoxeterPerm

/-- Adjacent transposition `(i, i + 1)` on `Fin N`. -/
def adjSwap {N : ℕ} (i : ℕ) (hi : i + 1 < N) : Perm (Fin N) :=
  swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

/-- Suffix product `φ k * φ (k + 1) * ... * φ (N - 1)` in a monoid `G`. -/
def suffixProd {G : Type*} [Monoid G] {N : ℕ} (φ : (i : ℕ) → i < N → G) :
    (k : ℕ) → k ≤ N → G
  | k, hk =>
    if hlt : k < N then
      φ k hlt * suffixProd φ (k + 1) (by omega)
    else
      1
termination_by k _ => N - k

theorem suffixProd_congr {G : Type*} [Monoid G] {N : ℕ} (φ : (i : ℕ) → i < N → G)
    {k₁ k₂ : ℕ} (h1 : k₁ ≤ N) (h2 : k₂ ≤ N) (heq : k₁ = k₂) :
    suffixProd φ k₁ h1 = suffixProd φ k₂ h2 := by subst heq; rfl

theorem suffixProd_eq_one {G : Type*} [Monoid G] {N : ℕ} (φ : (i : ℕ) → i < N → G) :
    suffixProd φ N le_rfl = 1 := by
  rw [suffixProd]
  simp

theorem suffixProd_step {G : Type*} [Monoid G] {N : ℕ} (φ : (i : ℕ) → i < N → G)
    {k : ℕ} (hk : k < N) :
    suffixProd φ k (le_of_lt hk) = φ k hk * suffixProd φ (k + 1) hk := by
  rw [suffixProd, dif_pos hk]

/-- Suffix product of adjacent transpositions on `Fin (N + 1)`:
`adjCycle N k = s_k * s_{k+1} * ... * s_{N-1}` maps `N ↦ k`, fixes `< k`, and shifts `[k, N)` up by 1. -/
def adjCycle (N k : ℕ) (hk : k ≤ N) : Perm (Fin (N + 1)) :=
  suffixProd (fun i (hi : i < N) => adjSwap i (by omega)) k hk

theorem adjCycle_apply_last (N k : ℕ) (hk : k ≤ N) :
    adjCycle N k hk (Fin.last N) = ⟨k, by omega⟩ := by
  unfold adjCycle
  induction hn : N - k generalizing k with
  | zero =>
    have hkn : k = N := by omega
    subst hkn
    rw [suffixProd_eq_one]
    rfl
  | succ m ih =>
    have hlt : k < N := by omega
    rw [suffixProd_step _ hlt, Perm.mul_apply, ih (k + 1) (by omega) (by omega)]
    simp [adjSwap, swap_apply_right]

theorem adjCycle_apply_lt (N k : ℕ) (hk : k ≤ N) (j : Fin (N + 1)) (hj : j.val < k) :
    adjCycle N k hk j = j := by
  unfold adjCycle
  induction hn : N - k generalizing k with
  | zero =>
    have hkn : k = N := by omega
    subst hkn
    rw [suffixProd_eq_one]
    rfl
  | succ m ih =>
    have hlt : k < N := by omega
    rw [suffixProd_step _ hlt, Perm.mul_apply, ih (k + 1) (by omega) (by omega) (by omega)]
    have hne1 : j ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : j ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    exact swap_apply_of_ne_of_ne hne1 hne2

theorem adjCycle_apply_ge (N k : ℕ) (hk : k ≤ N) (j : Fin (N + 1)) (hj1 : k ≤ j.val) (hj2 : j.val < N) :
    adjCycle N k hk j = ⟨j.val + 1, by omega⟩ := by
  unfold adjCycle
  induction hn : N - k generalizing k with
  | zero => omega
  | succ m ih =>
    have hlt : k < N := by omega
    rw [suffixProd_step _ hlt, Perm.mul_apply]
    rcases eq_or_lt_of_le hj1 with hjk | hjk
    · have hfix : suffixProd (fun i (hi : i < N) => adjSwap i (by omega)) (k + 1) hlt j = j :=
        adjCycle_apply_lt N (k + 1) hlt j (by omega)
      rw [hfix]
      have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk.symm
      calc
        adjSwap k (by omega) j = adjSwap k (by omega) ⟨k, by omega⟩ := congrArg _ hj_eq
        _ = ⟨k + 1, by omega⟩ := by simp [adjSwap]
        _ = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [hjk])
    · rw [ih (k + 1) (by omega) (by omega) (by omega)]
      have hne1 : (⟨j.val + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨k, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨j.val + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact swap_apply_of_ne_of_ne hne1 hne2

/-- Embed `Perm (Fin N)` into `Perm (Fin (N + 1))` fixing `Fin.last N`. -/
def embedPerm {N : ℕ} (τ : Perm (Fin N)) : Perm (Fin (N + 1)) where
  toFun j := if h : j.val < N then ⟨(τ ⟨j.val, h⟩).val, by omega⟩ else Fin.last N
  invFun j := if h : j.val < N then ⟨(τ⁻¹ ⟨j.val, h⟩).val, by omega⟩ else Fin.last N
  left_inv j := by
    by_cases h : j.val < N
    · simp [h, (τ ⟨j.val, h⟩).isLt]
    · have hj : j = Fin.last N := Fin.ext (by simp; omega)
      subst hj; simp
  right_inv j := by
    by_cases h : j.val < N
    · simp [h, (τ⁻¹ ⟨j.val, h⟩).isLt]
    · have hj : j = Fin.last N := Fin.ext (by simp; omega)
      subst hj; simp

theorem embedPerm_mul {N : ℕ} (τ₁ τ₂ : Perm (Fin N)) :
    embedPerm (τ₁ * τ₂) = embedPerm τ₁ * embedPerm τ₂ := by
  ext j
  by_cases h : j.val < N
  · simp [embedPerm, h, (τ₂ ⟨j.val, h⟩).isLt]
  · simp [embedPerm, h]

theorem embedPerm_adjSwap {N : ℕ} (i : ℕ) (hi : i + 1 < N) :
    embedPerm (adjSwap i hi) = adjSwap i (by omega) := by
  ext j
  by_cases hj : j.val < N
  · have hcoe : (embedPerm (adjSwap i hi) j).val = (adjSwap i hi ⟨j.val, hj⟩).val := by
      simp [embedPerm, hj]
    rw [hcoe]
    unfold adjSwap
    by_cases h1 : j.val = i
    · have hj1 : (⟨j.val, hj⟩ : Fin N) = ⟨i, by omega⟩ := Fin.ext h1
      have hj2 : j = ⟨i, by omega⟩ := Fin.ext h1
      have hL : (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ ⟨j.val, hj⟩).val = i + 1 := by
        simp [hj1]
      have hR : (swap (⟨i, by omega⟩ : Fin (N + 1)) ⟨i + 1, by omega⟩ j).val = i + 1 := by
        simp [hj2]
      exact hL.trans hR.symm
    · by_cases h2 : j.val = i + 1
      · have hj1 : (⟨j.val, hj⟩ : Fin N) = ⟨i + 1, hi⟩ := Fin.ext h2
        have hj2 : j = ⟨i + 1, by omega⟩ := Fin.ext h2
        have hL : (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ ⟨j.val, hj⟩).val = i := by
          simp [hj1]
        have hR : (swap (⟨i, by omega⟩ : Fin (N + 1)) ⟨i + 1, by omega⟩ j).val = i := by
          simp [hj2]
        exact hL.trans hR.symm
      · have ha1 : (⟨j.val, hj⟩ : Fin N) ≠ ⟨i, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have ha2 : (⟨j.val, hj⟩ : Fin N) ≠ ⟨i + 1, hi⟩ := fun h => h2 (congrArg Fin.val h)
        have hb1 : j ≠ ⟨i, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hb2 : j ≠ ⟨i + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
        rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
  · have hjl : j = Fin.last N := Fin.ext (by have := j.isLt; simp; omega)
    subst hjl
    have hb1 : Fin.last N ≠ (⟨i, by omega⟩ : Fin (N + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hb2 : Fin.last N ≠ (⟨i + 1, by omega⟩ : Fin (N + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [embedPerm, adjSwap, swap_apply_of_ne_of_ne hb1 hb2]

/-- Restrict a permutation on `Fin (N + 1)` that fixes `Fin.last N` to `Perm (Fin N)`. -/
def restrictPerm {N : ℕ} (σ : Perm (Fin (N + 1))) (hfix : σ (Fin.last N) = Fin.last N) :
    Perm (Fin N) where
  toFun j := ⟨(σ ⟨j.val, by omega⟩).val, by
    have hne : σ ⟨j.val, by omega⟩ ≠ Fin.last N := by
      rw [← hfix]
      intro heq
      have := σ.injective heq
      have := congrArg Fin.val this
      simp at this; omega
    have hlt := (σ ⟨j.val, by omega⟩).isLt
    have hval : (σ ⟨j.val, by omega⟩).val ≠ N := fun hv => hne (Fin.ext (by simpa using hv))
    omega⟩
  invFun j := ⟨(σ⁻¹ ⟨j.val, by omega⟩).val, by
    have hinv : σ⁻¹ (Fin.last N) = Fin.last N := by
      apply σ.injective; simp [hfix]
    have hne : σ⁻¹ ⟨j.val, by omega⟩ ≠ Fin.last N := by
      rw [← hinv]
      intro heq
      have := σ⁻¹.injective heq
      have := congrArg Fin.val this
      simp at this; omega
    have hlt := (σ⁻¹ ⟨j.val, by omega⟩).isLt
    have hval : (σ⁻¹ ⟨j.val, by omega⟩).val ≠ N := fun hv => hne (Fin.ext (by simpa using hv))
    omega⟩
  left_inv j := by ext; simp
  right_inv j := by ext; simp

theorem embedPerm_restrictPerm {N : ℕ} (σ : Perm (Fin (N + 1))) (hfix : σ (Fin.last N) = Fin.last N) :
    embedPerm (restrictPerm σ hfix) = σ := by
  ext j
  by_cases h : j.val < N
  · simp [embedPerm, restrictPerm, h]
  · have hj : j = Fin.last N := Fin.ext (by simp; omega)
    subst hj; simp [embedPerm, hfix]

theorem embedPerm_injective {N : ℕ} : Function.Injective (embedPerm (N := N)) := by
  intro τ₁ τ₂ h
  ext j
  have hv := congrArg (fun π : Perm (Fin (N + 1)) => (π ⟨j.val, by omega⟩).val) h
  simpa [embedPerm, j.isLt] using hv

/-- Canonical tail factor `τ ∈ Perm (Fin N)` in `σ = adjCycle N (σ(last)) * embedPerm τ`. -/
def tailFactor {N : ℕ} (σ : Perm (Fin (N + 1))) : Perm (Fin N) :=
  restrictPerm ((adjCycle N (σ (Fin.last N)).val (by omega))⁻¹ * σ) (by
    rw [Perm.mul_apply]
    apply (adjCycle N (σ (Fin.last N)).val (by omega)).injective
    simp [adjCycle_apply_last])

theorem eq_adjCycle_mul_embedPerm {N : ℕ} (σ : Perm (Fin (N + 1))) :
    σ = adjCycle N (σ (Fin.last N)).val (by omega) * embedPerm (tailFactor σ) := by
  unfold tailFactor
  rw [embedPerm_restrictPerm, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Coxeter type-A relations on `φ : (i : ℕ) → i < N → G`. -/
structure CoxeterRel {G : Type*} [Group G] (N : ℕ) (φ : (i : ℕ) → i + 1 < N → G) : Prop where
  sq : ∀ i (hi : i + 1 < N), φ i hi * φ i hi = 1
  comm : ∀ i j (hi : i + 1 < N) (hj : j + 1 < N), i + 2 ≤ j → φ i hi * φ j hj = φ j hj * φ i hi
  braid : ∀ i (hi : i + 2 < N),
    φ i (by omega) * φ (i + 1) hi * φ i (by omega) =
    φ (i + 1) hi * φ i (by omega) * φ (i + 1) hi

private theorem suffixProd_comm_left {G : Type*} [Group G] {N : ℕ}
    {φ : (i : ℕ) → i < N → G}
    (hcomm : ∀ i j (hi : i < N) (hj : j < N), i + 2 ≤ j → φ i hi * φ j hj = φ j hj * φ i hi)
    {i k : ℕ} (hi : i < N) (hk : k ≤ N) (hik : i + 2 ≤ k) :
    φ i hi * suffixProd φ k hk = suffixProd φ k hk * φ i hi := by
  induction hn : N - k generalizing k with
  | zero =>
    have hkn : k = N := by omega
    subst hkn
    rw [suffixProd_eq_one, mul_one, one_mul]
  | succ m ih =>
    have hlt : k < N := by omega
    rw [suffixProd_step φ hlt, ← mul_assoc, hcomm i k hi hlt hik, mul_assoc,
      ih (k := k + 1) (by omega) (by omega) (by omega), ← mul_assoc]

private theorem suffixProd_comm_braid {G : Type*} [Group G] {N : ℕ}
    {φ : (i : ℕ) → i < N → G}
    (hcomm : ∀ i j (hi : i < N) (hj : j < N), i + 2 ≤ j → φ i hi * φ j hj = φ j hj * φ i hi)
    (hbraid : ∀ i (hi : i + 1 < N),
      φ i (by omega) * φ (i + 1) hi * φ i (by omega) =
      φ (i + 1) hi * φ i (by omega) * φ (i + 1) hi)
    {i k : ℕ} (hi : i < N) (hk : k < i) :
    φ i hi * suffixProd φ k (by omega) = suffixProd φ k (by omega) * φ (i - 1) (by omega) := by
  induction hn : i - k generalizing k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · -- `k = i - 1`
      cases i with
      | zero => omega
      | succ j =>
        have hjk : k = j := by omega
        have hkN : j < N := by omega
        have hsp : suffixProd φ k (by omega) = suffixProd φ j (le_of_lt hkN) := by
          cases hjk; rfl
        rw [hsp, suffixProd_step φ hkN, suffixProd_step φ hi, ← mul_assoc, ← mul_assoc,
          (hbraid j hi).symm, mul_assoc, mul_assoc,
          suffixProd_comm_left hcomm hkN hi (by omega)]
        simp only [mul_assoc, Nat.add_sub_cancel]
    · -- `k + 2 <= i`
      have hlt : k < N := by omega
      rw [suffixProd_step φ hlt, ← mul_assoc, ← hcomm k i hlt hi (by omega), mul_assoc,
        ih (k := k + 1) (by omega) (by omega), ← mul_assoc]

private theorem embedPerm_one (N : ℕ) : embedPerm (1 : Perm (Fin N)) = 1 := by
  ext j
  by_cases h : j.val < N
  · simp [embedPerm, h]
  · have := j.isLt; simp [embedPerm, h]; omega

/-- `Perm (Fin N)` is generated by the adjacent transpositions `adjSwap`. -/
theorem perm_induction_adjSwap {N : ℕ} {P : Perm (Fin N) → Prop}
    (hone : P 1)
    (hstep : ∀ i (hi : i + 1 < N) (σ : Perm (Fin N)), P σ → P (adjSwap i hi * σ)) :
    ∀ σ : Perm (Fin N), P σ := by
  induction N with
  | zero =>
    intro σ
    have : σ = 1 := Subsingleton.elim _ _
    rwa [this]
  | succ N ih =>
    intro σ
    rw [eq_adjCycle_mul_embedPerm σ]
    suffices h1 : ∀ (k : ℕ) (hk : k ≤ N) (τ : Perm (Fin N)),
        P (adjCycle N k hk * embedPerm τ) from h1 _ _ _
    intro k hk τ
    have hbase : P (embedPerm τ) := by
      refine ih (P := fun ρ => P (embedPerm ρ)) (by rw [embedPerm_one]; exact hone)
        (fun i hi ρ hρ => ?_) τ
      rw [embedPerm_mul, embedPerm_adjSwap]
      exact hstep i (by omega) (embedPerm ρ) hρ
    induction hn : N - k generalizing k with
    | zero =>
      have hkn : k = N := by omega
      subst hkn
      unfold adjCycle
      rw [suffixProd_eq_one, one_mul]
      exact hbase
    | succ m ihk =>
      have hlt : k < N := by omega
      unfold adjCycle
      rw [suffixProd_step _ hlt, mul_assoc]
      exact hstep k (by omega) _ (ihk (k + 1) (by omega) (by omega))

private theorem adjSwap_coxeterRel (N : ℕ) :
    CoxeterRel N (fun i (hi : i + 1 < N) => adjSwap i hi) where
  sq i hi := swap_mul_self _ _
  comm i j hi hj hij := by
    apply Perm.Disjoint.commute
    intro x
    by_cases h : x = ⟨i, by omega⟩ ∨ x = ⟨i + 1, hi⟩
    · right
      rcases h with rfl | rfl <;>
        exact swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    · left
      push Not at h
      exact swap_apply_of_ne_of_ne h.1 h.2
  braid i hi := by
    ext x
    unfold adjSwap
    simp only [Perm.mul_apply]
    by_cases h0 : x = ⟨i, by omega⟩
    · subst h0
      have hne1 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      have hne2 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      have hne3 : (⟨i + 1, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      simp [swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2,
        swap_apply_of_ne_of_ne hne2.symm hne3.symm]
    · by_cases h1 : x = ⟨i + 1, by omega⟩
      · subst h1
        have hne1 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        have hne2 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        have hne3 : (⟨i + 1, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        simp [swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2,
          swap_apply_of_ne_of_ne hne2.symm hne3.symm]
      · by_cases h2 : x = ⟨i + 2, hi⟩
        · subst h2
          have hne1 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          have hne2 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          have hne3 : (⟨i + 1, by omega⟩ : Fin N) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          simp [swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hne2.symm hne3.symm,
            swap_apply_of_ne_of_ne hne1 hne2]
        · simp [swap_apply_of_ne_of_ne h0 h1, swap_apply_of_ne_of_ne h1 h2]

private theorem tailFactor_adjCycle_mul_embed {N k : ℕ} (hk : k ≤ N) (τ : Perm (Fin N)) :
    tailFactor (adjCycle N k hk * embedPerm τ) = τ := by
  apply embedPerm_injective
  have hlast : (adjCycle N k hk * embedPerm τ) (Fin.last N) = ⟨k, by omega⟩ := by
    rw [Perm.mul_apply]
    have he : embedPerm τ (Fin.last N) = Fin.last N := by simp [embedPerm]
    rw [he, adjCycle_apply_last]
  have h1 := eq_adjCycle_mul_embedPerm (adjCycle N k hk * embedPerm τ)
  have hval : ((adjCycle N k hk * embedPerm τ) (Fin.last N)).val = k := congrArg Fin.val hlast
  have hcyc : adjCycle N ((adjCycle N k hk * embedPerm τ) (Fin.last N)).val (by omega) =
      adjCycle N k hk := by
    congr 1
  rw [hcyc] at h1
  exact mul_left_cancel h1.symm

/-- Canonical extension of adjacent-transposition data satisfying `CoxeterRel` to a
unique group homomorphism `Perm (Fin N) →* G`. -/
def extendSpec {G : Type*} [Group G] : (N : ℕ) → (φ : (i : ℕ) → i + 1 < N → G) →
    CoxeterRel N φ → { Φ : Perm (Fin N) →* G // ∀ i (hi : i + 1 < N), Φ (adjSwap i hi) = φ i hi }
  | 0, _, _ =>
    ⟨{ toFun := fun _ => 1
       map_one' := rfl
       map_mul' := fun _ _ => (mul_one 1).symm }, fun _ hi => by omega⟩
  | N + 1, φ, hrel =>
    let φ' : (i : ℕ) → i + 1 < N → G := fun i hi => φ i (by omega)
    have hrel' : CoxeterRel N φ' :=
      ⟨fun i hi => hrel.sq i (by omega),
       fun i j hi hj hij => hrel.comm i j (by omega) (by omega) hij,
       fun i hi => hrel.braid i (by omega)⟩
    let prev := extendSpec N φ' hrel'
    let Φ_prev : Perm (Fin N) →* G := prev.1
    let ψ : (k : ℕ) → k ≤ N → G := suffixProd (fun i (hi : i < N) => φ i (by omega))
    let f : Perm (Fin (N + 1)) → G :=
      fun σ => ψ (σ (Fin.last N)).val (by omega) * Φ_prev (tailFactor σ)
    have hf_eval : ∀ (k : ℕ) (hk : k ≤ N) (τ : Perm (Fin N)),
        f (adjCycle N k hk * embedPerm τ) = ψ k hk * Φ_prev τ := by
      intro k hk τ
      have hlast : (adjCycle N k hk * embedPerm τ) (Fin.last N) = ⟨k, by omega⟩ := by
        rw [Perm.mul_apply]
        have he : embedPerm τ (Fin.last N) = Fin.last N := by simp [embedPerm]
        rw [he, adjCycle_apply_last]
      dsimp only [f]
      rw [tailFactor_adjCycle_mul_embed hk τ]
      simp only [hlast]
    have hf_one : f 1 = 1 := by
      have h1 : (1 : Perm (Fin (N + 1))) = adjCycle N N le_rfl * embedPerm 1 := by
        unfold adjCycle
        rw [suffixProd_eq_one, one_mul, embedPerm_one]
      rw [h1, hf_eval]
      simp [ψ, suffixProd_eq_one]
    have hf_step : ∀ i (hi : i + 1 < N + 1) (σ : Perm (Fin (N + 1))),
        f (adjSwap i hi * σ) = φ i hi * f σ := by
      intro i hi σ
      have hiN : i < N := by omega
      let k := (σ (Fin.last N)).val
      have hk : k ≤ N := by have := (σ (Fin.last N)).isLt; omega
      let τ := tailFactor σ
      have hσ : σ = adjCycle N k hk * embedPerm τ := eq_adjCycle_mul_embedPerm σ
      have hadj := adjSwap_coxeterRel (N + 1)
      rw [hσ, hf_eval k hk τ, ← mul_assoc]
      by_cases h1 : i + 1 < k
      · -- Case 1: `i + 2 ≤ k`
        have hc1 : adjSwap i hi * adjCycle N k hk = adjCycle N k hk * adjSwap i hi :=
          suffixProd_comm_left (N := N) (φ := fun a (ha : a < N) => adjSwap a (by omega))
            (fun a b ha hb hab => hadj.comm a b (by omega) (by omega) hab)
            hiN hk (by omega)
        have hc2 : φ i hi * ψ k hk = ψ k hk * φ i hi :=
          suffixProd_comm_left (N := N) (φ := fun a (ha : a < N) => φ a (by omega))
            (fun a b ha hb hab => hrel.comm a b (by omega) (by omega) hab)
            hiN hk (by omega)
        rw [hc1, ← embedPerm_adjSwap i (by omega), mul_assoc, ← embedPerm_mul, hf_eval k hk,
          map_mul, prev.2 i (by omega)]
        change ψ k hk * (φ i hi * Φ_prev τ) = φ i hi * (ψ k hk * Φ_prev τ)
        rw [← mul_assoc, ← hc2, mul_assoc]
      · by_cases h2 : i + 1 = k
        · -- Case 2: `i + 1 = k`
          have hc1 : adjSwap i hi * adjCycle N k hk = adjCycle N i (by omega) := by
            unfold adjCycle
            rw [suffixProd_congr _ hk hiN h2.symm]
            exact (suffixProd_step (fun a (ha : a < N) => adjSwap a (by omega)) hiN).symm
          have hc2 : φ i hi * ψ k hk = ψ i (by omega) := by
            dsimp only [ψ]
            rw [suffixProd_congr _ hk hiN h2.symm]
            exact (suffixProd_step (fun a (ha : a < N) => φ a (by omega)) hiN).symm
          rw [hc1, hf_eval i (by omega) τ, ← mul_assoc, hc2]
        · by_cases h3 : i = k
          · -- Case 3: `i = k`
            have hc1 : adjSwap i hi * adjCycle N k hk = adjCycle N (i + 1) (by omega) := by
              unfold adjCycle
              rw [suffixProd_congr _ hk (le_of_lt hiN) h3.symm, suffixProd_step _ hiN,
                ← mul_assoc, hadj.sq i hi, one_mul]
            have hc2 : φ i hi * ψ k hk = ψ (i + 1) (by omega) := by
              dsimp only [ψ]
              rw [suffixProd_congr _ hk (le_of_lt hiN) h3.symm, suffixProd_step _ hiN,
                ← mul_assoc, hrel.sq i hi, one_mul]
            rw [hc1, hf_eval (i + 1) (by omega) τ, ← mul_assoc, hc2]
          · -- Case 4: `k < i`
            have hki : k < i := by omega
            have hc1 : adjSwap i hi * adjCycle N k hk =
                adjCycle N k hk * adjSwap (i - 1) (by omega) :=
              suffixProd_comm_braid (N := N) (φ := fun a (ha : a < N) => adjSwap a (by omega))
                (fun a b ha hb hab => hadj.comm a b (by omega) (by omega) hab)
                (fun a ha => hadj.braid a (by omega))
                hiN hki
            have hc2 : φ i hi * ψ k hk = ψ k hk * φ (i - 1) (by omega) :=
              suffixProd_comm_braid (N := N) (φ := fun a (ha : a < N) => φ a (by omega))
                (fun a b ha hb hab => hrel.comm a b (by omega) (by omega) hab)
                (fun a ha => hrel.braid a (by omega))
                hiN hki
            rw [hc1, ← embedPerm_adjSwap (i - 1) (by omega), mul_assoc, ← embedPerm_mul,
              hf_eval k hk, map_mul, prev.2 (i - 1) (by omega)]
            change ψ k hk * (φ (i - 1) (by omega) * Φ_prev τ) = φ i hi * (ψ k hk * Φ_prev τ)
            rw [← mul_assoc, ← hc2, mul_assoc]
    have hf_mul : ∀ π σ : Perm (Fin (N + 1)), f (π * σ) = f π * f σ := by
      intro π
      refine perm_induction_adjSwap (P := fun π => ∀ σ, f (π * σ) = f π * f σ) ?_ ?_ π
      · intro σ; rw [one_mul, hf_one, one_mul]
      · intro i hi ρ ih σ
        rw [mul_assoc, hf_step i hi (ρ * σ), ih σ, ← mul_assoc, ← hf_step i hi ρ]
    ⟨{ toFun := f
       map_one' := hf_one
       map_mul' := hf_mul },
     fun i hi => by
       have := hf_step i hi 1
       rwa [mul_one, hf_one, mul_one] at this⟩

/-- Group homomorphism `Perm (Fin N) →* G` extending `φ`. -/
def extend {G : Type*} [Group G] (N : ℕ) (φ : (i : ℕ) → i + 1 < N → G) (hrel : CoxeterRel N φ) :
    Perm (Fin N) →* G :=
  (extendSpec N φ hrel).1

theorem extend_adjSwap {G : Type*} [Group G] {N : ℕ} {φ : (i : ℕ) → i + 1 < N → G}
    (hrel : CoxeterRel N φ) (i : ℕ) (hi : i + 1 < N) :
    extend N φ hrel (adjSwap i hi) = φ i hi :=
  (extendSpec N φ hrel).2 i hi

theorem extend_unique {G : Type*} [Group G] {N : ℕ} (Φ₁ Φ₂ : Perm (Fin N) →* G)
    (h : ∀ i (hi : i + 1 < N), Φ₁ (adjSwap i hi) = Φ₂ (adjSwap i hi)) :
    Φ₁ = Φ₂ := by
  ext σ
  refine perm_induction_adjSwap (P := fun σ => Φ₁ σ = Φ₂ σ) (by simp) (fun i hi ρ ih => ?_) σ
  rw [map_mul, map_mul, h i hi, ih]

end CoxeterPerm
end SecantCubic
