import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Pfaffian Congruence, Nonvanishing, and Rank-Bounded Line Degree

Unconditional algebraic properties of the unnormalized Pfaffian sum
`pfaffianSum M = sum_{sigma in S_{2k}} sgn(sigma) * prod_{t < k} M_{sigma(2t), sigma(2t+1)}`
used in Section 9 to turn high-rank skew pencils into directional-budget polynomial forms:
- Ring homomorphism naturality (`pfaffianSum_map`) and degree-`k` homogeneity
  (`pfaffianSum_isHomogeneous`).
- Universal congruence identity `pfaffianSum (P^T * M * P) = det P * pfaffianSum M` over any
  commutative ring (`pfaffianSum_congruence`).
- Complex skew-symmetric normal form under congruence (`skew_congruence_sympMat`) and
  nonvanishing of `pfaffianSum M` for every invertible complex skew matrix
  (`pfaffianSum_ne_zero_of_skew_det_ne_zero`).
- Rank-bounded affine-line degree cap (`pfaffianSum_line_degree_le`): if `M_1` is skew of
  rank at most `2 * a`, then `pfaffianSum (M_0 + X * M_1)` has polynomial degree at most `a`.
-/

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial
open scoped Classical

/-- Unnormalized Pfaffian sum of a `(2*k) x (2*k)` matrix over any commutative ring. -/
def pfaffianSum {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin (2 * k)) (Fin (2 * k)) R) : R :=
  ∑ σ : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign σ : R) *
    ∏ t : Fin k, M (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)

theorem pfaffianSum_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (M : Matrix (Fin (2 * k)) (Fin (2 * k)) R) :
    φ (pfaffianSum M) = pfaffianSum (M.map φ) := by
  unfold pfaffianSum
  rw [map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, map_prod]
  rfl

theorem pfaffianSum_isHomogeneous {σ : Type*} {k : ℕ}
    {M : Matrix (Fin (2 * k)) (Fin (2 * k)) (MvPolynomial σ ℂ)}
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    (pfaffianSum M).IsHomogeneous k := by
  unfold pfaffianSum
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  have hsgn : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℂ).IsHomogeneous 0 := by
    have hC : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℂ) = C ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      simp
    rw [hC]
    exact isHomogeneous_C σ _
  have hprod : (∏ t : Fin k, M (π ⟨2 * t.val, by omega⟩) (π ⟨2 * t.val + 1, by omega⟩)).IsHomogeneous
      (∑ _t : Fin k, 1) :=
    IsHomogeneous.prod univ _ _ fun t _ => hM _ _
  have hsum : (∑ _t : Fin k, (1 : ℕ)) = k := by simp
  rw [hsum] at hprod
  simpa using hsgn.mul hprod

/-- Equivalence identifying `Fin k × Fin 2` with `Fin (2 * k)`. -/
private def pairFinEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv := fun ⟨t, b⟩ => by
    ext
    · change (2 * t.val + b.val) / 2 = t.val; omega
    · change (2 * t.val + b.val) % 2 = b.val; omega
  right_inv i := by
    ext
    change 2 * (i.val / 2) + i.val % 2 = i.val
    omega

/-- Equivalence between functions `Fin (2 * k) -> α` and pair-valued functions `Fin k -> α × α`. -/
private def funPairEquiv {α : Type*} (k : ℕ) :
    (Fin (2 * k) → α) ≃ (Fin k → α × α) where
  toFun f t := (f ⟨2 * t.val, by omega⟩, f ⟨2 * t.val + 1, by omega⟩)
  invFun g i :=
    if i.val % 2 = 0 then (g ⟨i.val / 2, by omega⟩).1 else (g ⟨i.val / 2, by omega⟩).2
  left_inv f := by
    funext i
    dsimp only
    by_cases h : i.val % 2 = 0
    · rw [ite_eq_left h]
      congr 1; ext; dsimp only; omega
    · rw [ite_eq_right h]
      congr 1; ext; dsimp only; omega
  right_inv g := by
    funext t
    ext
    · dsimp only
      simp only [Nat.mul_mod_right, ite_true]
      congr 2; ext; dsimp only; omega
    · dsimp only
      have hne : (2 * t.val + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hne]
      congr 2; ext; dsimp only; omega

/-- Universal congruence identity over any commutative ring:
`pfaffianSum (P^T * M * P) = P.det * pfaffianSum M`. -/
theorem pfaffianSum_congruence {R : Type*} [CommRing R] {k : ℕ}
    (M P : Matrix (Fin (2 * k)) (Fin (2 * k)) R) :
    pfaffianSum (Pᵀ * M * P) = P.det * pfaffianSum M := by
  have hentry : ∀ a b : Fin (2 * k),
      (Pᵀ * M * P) a b = ∑ p : Fin (2 * k) × Fin (2 * k), M p.1 p.2 * (P p.1 a * P p.2 b) := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hprod_split : ∀ (f : Fin (2 * k) → Fin (2 * k)) (σ : Equiv.Perm (Fin (2 * k))),
      (∏ t : Fin k, P (f ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val, by omega⟩) *
        P (f ⟨2 * t.val + 1, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)) =
      ∏ i : Fin (2 * k), P (f i) (σ i) := by
    intro f σ
    rw [← Equiv.prod_comp (pairFinEquiv k) (fun i => P (f i) (σ i)), Fintype.prod_prod_type]
    refine prod_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  unfold pfaffianSum
  simp_rw [hentry, Fintype.prod_sum]
  have hrew : ∀ σ : Equiv.Perm (Fin (2 * k)),
      (∑ g : Fin k → Fin (2 * k) × Fin (2 * k),
        ∏ t : Fin k, M (g t).1 (g t).2 *
          (P (g t).1 (σ ⟨2 * t.val, by omega⟩) * P (g t).2 (σ ⟨2 * t.val + 1, by omega⟩))) =
      ∑ f : Fin (2 * k) → Fin (2 * k),
        (∏ t : Fin k, M (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩)) *
        (∏ i : Fin (2 * k), P (f i) (σ i)) := by
    intro σ
    refine (Fintype.sum_equiv (funPairEquiv k) _ _ fun f => ?_).symm
    dsimp only [funPairEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, hprod_split f σ]
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin (2 * k) → Fin (2 * k),
      (∑ σ : Equiv.Perm (Fin (2 * k)),
        (Equiv.Perm.sign σ : R) *
          ((∏ t : Fin k, M (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩)) *
           (∏ i : Fin (2 * k), P (f i) (σ i)))) =
      (∏ t : Fin k, M (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩)) *
        (P.submatrix f id).det := by
    intro f
    rw [← Matrix.det_transpose (P.submatrix f id), Matrix.det_apply', Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hsub : (∏ i : Fin (2 * k), (P.submatrix f id)ᵀ (σ i) i) =
        ∏ i : Fin (2 * k), P (f i) (σ i) := by
      refine prod_congr rfl fun i _ => rfl
    rw [hsub]
    ring
  simp_rw [hinner]
  have hzero_noninj : ∀ f : Fin (2 * k) → Fin (2 * k),
      ¬ Function.Injective f → (P.submatrix f id).det = 0 := by
    intro f hni
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨i, j, hfeq, hij⟩ := hni
    exact Matrix.det_zero_of_row_eq hij (by ext c; simp [hfeq])
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hne => by
    by_contra hni
    exact hne (by rw [hzero_noninj f hni, mul_zero]))]
  refine Finset.sum_bij (fun f hf =>
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨(mem_filter.mp hf).2, rfl⟩))
    (fun _ _ => mem_univ _)
    (fun f₁ _ f₂ _ heq => funext fun i => DFunLike.congr_fun heq i)
    (fun τ _ => ⟨τ, mem_filter.mpr ⟨mem_univ _, τ.injective⟩, by ext i; rfl⟩)
    (fun f hf => ?_)
  let τ : Equiv.Perm (Fin (2 * k)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨(mem_filter.mp hf).2, rfl⟩)
  have hdet : (P.submatrix f id).det = (Equiv.Perm.sign τ : R) * P.det := by
    change (P.submatrix τ id).det = _
    exact Matrix.det_permute τ P
  change (∏ t : Fin k, M (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩)) *
      (P.submatrix f id).det =
    P.det * ((Equiv.Perm.sign τ : R) *
      ∏ t : Fin k, M (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩))
  rw [hdet]
  have hprod : (∏ t : Fin k, M (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩)) =
      ∏ t : Fin k, M (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩) := rfl
  rw [hprod]
  ring

/-- Standard block-diagonal symplectic matrix `J_{2k}` with `2 x 2` blocks `[[0, 1], [-1, 0]]`. -/
def sympMat (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
      else 0
    else 0

private def pairBlockPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) :=
  (pairFinEquiv k).symm.trans ((Equiv.prodCongr π (Equiv.refl (Fin 2))).trans (pairFinEquiv k))

private theorem pairBlockPerm_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (t : Fin k) (b : Fin 2) :
    pairBlockPerm π (pairFinEquiv k (t, b)) = pairFinEquiv k (π t, b) := by
  simp [pairBlockPerm]

private theorem pairBlockPerm_sign {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (pairBlockPerm π) = 1 := by
  refine Equiv.Perm.swap_induction_on π ?_ ?_
  · have h1 : pairBlockPerm (1 : Equiv.Perm (Fin k)) = 1 := by
      apply Equiv.ext; intro i
      obtain ⟨⟨t, b⟩, rfl⟩ := (pairFinEquiv k).surjective i
      simp [pairBlockPerm_apply]
    rw [h1, map_one]
  · intro f u v huv ih
    have hmul : pairBlockPerm (Equiv.swap u v * f) =
        pairBlockPerm (Equiv.swap u v) * pairBlockPerm f := by
      apply Equiv.ext; intro i
      obtain ⟨⟨t, b⟩, rfl⟩ := (pairFinEquiv k).surjective i
      simp [pairBlockPerm_apply]
    rw [hmul, map_mul, ih, mul_one]
    have hswap : pairBlockPerm (Equiv.swap u v) =
        Equiv.swap (pairFinEquiv k (u, 0)) (pairFinEquiv k (v, 0)) *
        Equiv.swap (pairFinEquiv k (u, 1)) (pairFinEquiv k (v, 1)) := by
      apply Equiv.ext
      intro i
      obtain ⟨⟨t, b⟩, rfl⟩ := (pairFinEquiv k).surjective i
      rw [pairBlockPerm_apply, Equiv.Perm.mul_apply]
      have hne01 : ∀ x y : Fin k, pairFinEquiv k (x, 0) ≠ pairFinEquiv k (y, 1) := by
        intro x y h
        have hv := congrArg Fin.val h
        dsimp [pairFinEquiv] at hv
        omega
      fin_cases b
      · change pairFinEquiv k (Equiv.swap u v t, 0) =
          Equiv.swap (pairFinEquiv k (u, 0)) (pairFinEquiv k (v, 0))
            (Equiv.swap (pairFinEquiv k (u, 1)) (pairFinEquiv k (v, 1)) (pairFinEquiv k (t, 0)))
        rw [Equiv.swap_apply_of_ne_of_ne (hne01 t u) (hne01 t v)]
        by_cases htu : t = u
        · subst htu; simp [Equiv.swap_apply_left]
        · by_cases htv : t = v
          · subst htv; simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne htu htv,
              Equiv.swap_apply_of_ne_of_ne
                (fun h => htu (congrArg Prod.fst ((pairFinEquiv k).injective h)))
                (fun h => htv (congrArg Prod.fst ((pairFinEquiv k).injective h)))]
      · change pairFinEquiv k (Equiv.swap u v t, 1) =
          Equiv.swap (pairFinEquiv k (u, 0)) (pairFinEquiv k (v, 0))
            (Equiv.swap (pairFinEquiv k (u, 1)) (pairFinEquiv k (v, 1)) (pairFinEquiv k (t, 1)))
        by_cases htu : t = u
        · subst htu
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (hne01 t v).symm (hne01 v v).symm]
        · by_cases htv : t = v
          · subst htv
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (hne01 u u).symm (hne01 t u).symm]
          · rw [Equiv.swap_apply_of_ne_of_ne htu htv,
              Equiv.swap_apply_of_ne_of_ne
                (fun h => htu (congrArg Prod.fst ((pairFinEquiv k).injective h)))
                (fun h => htv (congrArg Prod.fst ((pairFinEquiv k).injective h))),
              Equiv.swap_apply_of_ne_of_ne (hne01 u t).symm (hne01 v t).symm]
    have hne0 : pairFinEquiv k (u, 0) ≠ pairFinEquiv k (v, 0) :=
      fun h => huv (congrArg Prod.fst ((pairFinEquiv k).injective h))
    have hne1 : pairFinEquiv k (u, 1) ≠ pairFinEquiv k (v, 1) :=
      fun h => huv (congrArg Prod.fst ((pairFinEquiv k).injective h))
    rw [hswap, map_mul, Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1]
    simp

private def pairFlipPerm {k : ℕ} (S : Finset (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun i :=
    if ⟨i.val / 2, by omega⟩ ∈ S then ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ else i
  invFun i :=
    if ⟨i.val / 2, by omega⟩ ∈ S then ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ else i
  left_inv i := by
    dsimp only
    by_cases h : (⟨i.val / 2, by omega⟩ : Fin k) ∈ S
    · rw [ite_eq_left h]
      have hdiv : (2 * (i.val / 2) + (1 - i.val % 2)) / 2 = i.val / 2 := by omega
      have hmem : (⟨(2 * (i.val / 2) + (1 - i.val % 2)) / 2, by omega⟩ : Fin k) ∈ S := by
        simpa [hdiv] using h
      rw [ite_eq_left hmem]
      ext; dsimp only; omega
    · simp [h]
  right_inv i := by
    dsimp only
    by_cases h : (⟨i.val / 2, by omega⟩ : Fin k) ∈ S
    · rw [ite_eq_left h]
      have hdiv : (2 * (i.val / 2) + (1 - i.val % 2)) / 2 = i.val / 2 := by omega
      have hmem : (⟨(2 * (i.val / 2) + (1 - i.val % 2)) / 2, by omega⟩ : Fin k) ∈ S := by
        simpa [hdiv] using h
      rw [ite_eq_left hmem]
      ext; dsimp only; omega
    · simp [h]

private theorem pairFlipPerm_sign {k : ℕ} (S : Finset (Fin k)) :
    (Equiv.Perm.sign (pairFlipPerm S) : ℤ) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : pairFlipPerm (∅ : Finset (Fin k)) = 1 := by
      ext i; simp [pairFlipPerm]
    rw [h1, map_one]; simp
  | @insert t S ht ih =>
    have hmul : pairFlipPerm (insert t S) =
        Equiv.swap (⟨2 * t.val, by omega⟩ : Fin (2 * k)) ⟨2 * t.val + 1, by omega⟩ *
          pairFlipPerm S := by
      apply Equiv.ext
      intro i
      simp only [Equiv.Perm.mul_apply, pairFlipPerm, Equiv.coe_fn_mk]
      by_cases hi : (⟨i.val / 2, by omega⟩ : Fin k) = t
      · have hnot : (⟨i.val / 2, by omega⟩ : Fin k) ∉ S := hi ▸ ht
        have hmem : (⟨i.val / 2, by omega⟩ : Fin k) ∈ insert t S := hi ▸ mem_insert_self t S
        rw [ite_eq_left hmem, ite_eq_right hnot]
        have htv : t.val = i.val / 2 := (congrArg Fin.val hi).symm
        by_cases hev : i.val % 2 = 0
        · have hi0 : i = ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0, Equiv.swap_apply_left]; ext; dsimp only; omega
        · have hi1 : i = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi1, Equiv.swap_apply_right]; ext; dsimp only; omega
      · have hmem_iff : (⟨i.val / 2, by omega⟩ : Fin k) ∈ insert t S ↔
            (⟨i.val / 2, by omega⟩ : Fin k) ∈ S := by simp [hi]
        have hneq0 : ∀ j : Fin (2 * k), j.val / 2 ≠ t.val →
            j ≠ ⟨2 * t.val, by omega⟩ ∧ j ≠ ⟨2 * t.val + 1, by omega⟩ := fun j hj =>
          ⟨fun h => hj (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
           fun h => hj (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
        have hdv : i.val / 2 ≠ t.val := fun h => hi (Fin.ext h)
        by_cases hS : (⟨i.val / 2, by omega⟩ : Fin k) ∈ S
        · rw [ite_eq_left (hmem_iff.mpr hS), ite_eq_left hS]
          have hne := hneq0 ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ (by dsimp only; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
        · rw [ite_eq_right (fun h => hS (hmem_iff.mp h)), ite_eq_right hS]
          have hne := hneq0 i hdv
          rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    have hne : (⟨2 * t.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * t.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    rw [hmul, map_mul, Equiv.Perm.sign_swap hne, card_insert_of_notMem ht]
    push_cast
    rw [ih, pow_succ']

/-- The standard symplectic matrix `sympMat k` has nonzero Pfaffian sum (every nonzero term is `+1`). -/
theorem pfaffianSum_sympMat_ne_zero (k : ℕ) : pfaffianSum (sympMat k) ≠ 0 := by
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ((Equiv.Perm.sign σ : ℂ) *
        ∏ t : Fin k, sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)) = 0 ∨
      ((Equiv.Perm.sign σ : ℂ) *
        ∏ t : Fin k, sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)) = 1 := by
    intro σ
    by_cases h0 : (∏ t : Fin k, sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)) = 0
    · left; rw [h0, mul_zero]
    · right
      have hfac : ∀ t : Fin k,
          (σ ⟨2 * t.val, by omega⟩).val / 2 = (σ ⟨2 * t.val + 1, by omega⟩).val / 2 ∧
          ((σ ⟨2 * t.val, by omega⟩).val % 2 = 0 ∧ (σ ⟨2 * t.val + 1, by omega⟩).val % 2 = 1 ∨
           (σ ⟨2 * t.val, by omega⟩).val % 2 = 1 ∧ (σ ⟨2 * t.val + 1, by omega⟩).val % 2 = 0) := by
        intro t
        have hne : sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp h0 t (mem_univ t)
        unfold sympMat at hne
        simp only [of_apply] at hne
        split_ifs at hne with h1 h2 h3
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr h3⟩
        · exact (hne rfl).elim
        · exact (hne rfl).elim
      let πfun : Fin k → Fin k := fun t => ⟨(σ ⟨2 * t.val, by omega⟩).val / 2, by omega⟩
      have hπ_inj : Function.Injective πfun := by
        intro t₁ t₂ heq
        have hdiv : (σ ⟨2 * t₁.val, by omega⟩).val / 2 = (σ ⟨2 * t₂.val, by omega⟩).val / 2 :=
          congrArg Fin.val heq
        have h1 := hfac t₁
        have h2 := hfac t₂
        have hcase : σ ⟨2 * t₁.val, by omega⟩ = σ ⟨2 * t₂.val, by omega⟩ ∨
            σ ⟨2 * t₁.val, by omega⟩ = σ ⟨2 * t₂.val + 1, by omega⟩ := by
          rcases h1.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2.2 with ⟨hb, hc⟩ | ⟨hb, hc⟩
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
          · left; exact Fin.ext (by omega)
        rcases hcase with h | h
        · have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; exact Fin.ext (by omega)
        · have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
      let π : Equiv.Perm (Fin k) :=
        Equiv.ofBijective πfun ((Fintype.bijective_iff_injective_and_card πfun).mpr ⟨hπ_inj, rfl⟩)
      let S : Finset (Fin k) := univ.filter fun t => (σ ⟨2 * t.val, by omega⟩).val % 2 = 1
      have hdecomp : σ = pairBlockPerm π * pairFlipPerm S := by
        apply Equiv.ext
        intro i
        obtain ⟨⟨t, b⟩, rfl⟩ := (pairFinEquiv k).surjective i
        have h1 := hfac t
        rw [Equiv.Perm.mul_apply]
        have hflip_eval : pairFlipPerm S (pairFinEquiv k (t, b)) =
            pairFinEquiv k (t, if t ∈ S then ⟨1 - b.val, by omega⟩ else b) := by
          ext
          dsimp only [pairFlipPerm, pairFinEquiv, Equiv.coe_fn_mk]
          have hdiv : (2 * t.val + b.val) / 2 = t.val := by omega
          have hmod : (2 * t.val + b.val) % 2 = b.val := by omega
          have htEq : (⟨(2 * t.val + b.val) / 2, by omega⟩ : Fin k) = t := Fin.ext hdiv
          rw [htEq]
          by_cases hS : t ∈ S
          · simp [hS, hdiv, hmod]
          · simp [hS]
        rw [hflip_eval, pairBlockPerm_apply]
        ext
        dsimp only [pairFinEquiv, Equiv.coe_fn_mk, π, Equiv.ofBijective_apply, πfun]
        fin_cases b
        · change (σ ⟨2 * t.val, by omega⟩).val =
            2 * ((σ ⟨2 * t.val, by omega⟩).val / 2) + (if t ∈ S then (⟨1 - 0, by omega⟩ : Fin 2) else 0).val
          by_cases hS : t ∈ S
          · have hodd : (σ ⟨2 * t.val, by omega⟩).val % 2 = 1 := (mem_filter.mp hS).2
            simp only [hS, ite_true]; omega
          · have hev : (σ ⟨2 * t.val, by omega⟩).val % 2 = 0 := by
              rcases h1.2 with ⟨ha, _⟩ | ⟨ha, _⟩
              · exact ha
              · exact (hS (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
            simp only [hS, ite_false]; omega
        · change (σ ⟨2 * t.val + 1, by omega⟩).val =
            2 * ((σ ⟨2 * t.val, by omega⟩).val / 2) + (if t ∈ S then (⟨1 - 1, by omega⟩ : Fin 2) else 1).val
          have hdv := h1.1
          by_cases hS : t ∈ S
          · have hodd : (σ ⟨2 * t.val, by omega⟩).val % 2 = 1 := (mem_filter.mp hS).2
            have hev2 : (σ ⟨2 * t.val + 1, by omega⟩).val % 2 = 0 := by
              rcases h1.2 with ⟨ha, _⟩ | ⟨_, hb⟩
              · omega
              · exact hb
            simp only [hS, ite_true]; omega
          · have hodd2 : (σ ⟨2 * t.val + 1, by omega⟩).val % 2 = 1 := by
              rcases h1.2 with ⟨_, hb⟩ | ⟨ha, _⟩
              · exact hb
              · exact (hS (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
            simp only [hS, ite_false]; omega
      have hsgn : (Equiv.Perm.sign σ : ℂ) = (-1 : ℂ) ^ S.card := by
        rw [hdecomp, map_mul, pairBlockPerm_sign, one_mul]
        have hZ := pairFlipPerm_sign S
        exact_mod_cast hZ
      have hprod_val : (∏ t : Fin k, sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)) =
          (-1 : ℂ) ^ S.card := by
        have hpt : ∀ t : Fin k,
            sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩) =
            if t ∈ S then (-1 : ℂ) else 1 := by
          intro t
          have h1 := hfac t
          unfold sympMat
          simp only [of_apply, ite_eq_left h1.1]
          by_cases hS : t ∈ S
          · have hodd : (σ ⟨2 * t.val, by omega⟩).val % 2 = 1 := (mem_filter.mp hS).2
            rcases h1.2 with ⟨ha, _⟩ | ⟨ha, hb⟩
            · omega
            · rw [ite_eq_right (by omega), ite_eq_left ⟨ha, hb⟩, ite_eq_left hS]
          · rcases h1.2 with ⟨ha, hb⟩ | ⟨ha, _⟩
            · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_right hS]
            · exact (hS (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
        rw [prod_congr rfl fun t _ => hpt t, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
          mul_one]
        congr 1
        simp
      rw [hsgn, hprod_val, ← mul_pow]
      norm_num
  have h1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * k))) : ℂ) *
      ∏ t : Fin k, sympMat k ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * t.val, by omega⟩)
        ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * t.val + 1, by omega⟩)) = 1 := by
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun t _ => ?_
    unfold sympMat
    simp only [of_apply]
    have hdiv : (2 * t.val) / 2 = (2 * t.val + 1) / 2 := by omega
    have hm0 : (2 * t.val) % 2 = 0 := by omega
    have hm1 : (2 * t.val + 1) % 2 = 1 := by omega
    simp [hdiv, hm0, hm1]
  have hre : 1 ≤ (pfaffianSum (sympMat k)).re := by
    unfold pfaffianSum
    rw [Complex.re_sum]
    let g : Equiv.Perm (Fin (2 * k)) → ℝ := fun σ =>
      ((Equiv.Perm.sign σ : ℂ) *
        ∏ t : Fin k, sympMat k (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)).re
    change (1 : ℝ) ≤ ∑ σ : Equiv.Perm (Fin (2 * k)), g σ
    calc
      (1 : ℝ) = g 1 := by dsimp only [g]; rw [h1]; simp
      _ ≤ ∑ σ : Equiv.Perm (Fin (2 * k)), g σ :=
        Finset.single_le_sum (fun σ _ => by
          dsimp only [g]
          rcases hterm σ with h | h <;> simp [h]) (mem_univ (1 : Equiv.Perm (Fin (2 * k))))
  intro hzero
  rw [hzero, Complex.zero_re] at hre
  linarith

/-- Equivalence splitting `Fin (2 * (k + 1))` into `Fin 2 ⊕ Fin (2 * k)`. -/
private def splitFirstTwo (k : ℕ) : Fin (2 * (k + 1)) ≃ Fin 2 ⊕ Fin (2 * k) where
  toFun i := if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  invFun x := Sum.elim (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val + 2, by omega⟩) x
  left_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · simp [h]; ext; dsimp only; omega
  right_inv x := by
    rcases x with ⟨a, ha⟩ | ⟨b, hb⟩
    · simp [ha]
    · simp [show ¬ (b + 2 < 2) by omega]

/-- Complex skew-symmetric normal form under congruence: every invertible `(2*k) x (2*k)`
skew-symmetric complex matrix is congruent to `sympMat k`. -/
theorem skew_congruence_sympMat :
    ∀ {k : ℕ} (M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ),
      Mᵀ = -M → M.det ≠ 0 →
      ∃ P : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ, P.det ≠ 0 ∧ Pᵀ * M * P = sympMat k := by
  intro k
  induction k with
  | zero =>
    intro M _ _
    refine ⟨1, by simp, ?_⟩
    ext i j; exact Fin.elim0 i
  | succ k ih =>
    intro M hskew hdet
    let n := 2 * (k + 1)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hdiag : ∀ i : Fin n, M i i = 0 := fun i => by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hskew
      simp only [transpose_apply, Matrix.neg_apply] at h
      linear_combination h / 2
    have hex : ∃ j₀ : Fin n, M i0 j₀ ≠ 0 := by
      by_contra! hall
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero i0 fun j => hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_ne0 : j₀ ≠ i0 := fun h => hj₀ (by rw [h]; exact hdiag i0)
    -- Step 1: swap column `1` with `j₀` and scale column `1` by `(M 0 j₀)⁻¹`.
    let Pswap : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => if i = Equiv.swap i1 j₀ j then 1 else 0
    have hPswap_mul : Pswap * Pswap = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap i1 j₀ i)]
      · simp [Pswap]
      · intro r _ hr
        have hne : i ≠ Equiv.swap i1 j₀ r := fun h => hr (by rw [h, Equiv.swap_apply_self])
        simp [Pswap, hne]
      · intro hm; exact (hm (mem_univ _)).elim
    have hPswap_det : Pswap.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hPswap_mul
      rw [det_mul, det_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    let Dscale : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => if j = i1 then (M i0 j₀)⁻¹ else 1
    have hDscale_det : Dscale.det ≠ 0 := by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by
        by_cases hj : j = i1
        · simp [hj, hj₀]
        · simp [hj]
    let Q₁ := Pswap * Dscale
    have hQ₁_det : Q₁.det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hPswap_det hDscale_det
    let M₁ := Q₁ᵀ * M * Q₁
    have hM₁_skew : M₁ᵀ = -M₁ := by
      simp [M₁, Matrix.transpose_mul, hskew, Matrix.mul_assoc]
    have hM₁_det : M₁.det ≠ 0 := by
      simp only [M₁, det_mul, det_transpose]
      exact mul_ne_zero (mul_ne_zero hQ₁_det hdet) hQ₁_det
    have hM₁_entry : ∀ a b : Fin n,
        M₁ a b = (if a = i1 then (M i0 j₀)⁻¹ else 1) *
          (if b = i1 then (M i0 j₀)⁻¹ else 1) *
          M (Equiv.swap i1 j₀ a) (Equiv.swap i1 j₀ b) := by
      intro a b
      have hPswap_left : ∀ (A : Matrix (Fin n) (Fin n) ℂ) r c,
          (Pswapᵀ * A) r c = A (Equiv.swap i1 j₀ r) c := by
        intro A r c
        rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i1 j₀ r)]
        · simp [Pswap]
        · intro s _ hs; simp [Pswap, hs]
        · intro hm; exact (hm (mem_univ _)).elim
      have hPswap_right : ∀ (A : Matrix (Fin n) (Fin n) ℂ) r c,
          (A * Pswap) r c = A r (Equiv.swap i1 j₀ c) := by
        intro A r c
        rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i1 j₀ c)]
        · simp [Pswap]
        · intro s _ hs; simp [Pswap, hs]
        · intro hm; exact (hm (mem_univ _)).elim
      have hM₁_rew : M₁ = Dscale * ((Pswapᵀ * M) * Pswap) * Dscale := by
        simp only [M₁, Q₁, Matrix.transpose_mul, Dscale, diagonal_transpose, Matrix.mul_assoc]
      rw [hM₁_rew, Matrix.mul_assoc]
      simp only [Dscale, diagonal_mul, mul_diagonal, hPswap_right, hPswap_left]
      ring
    have hM₁_01 : M₁ i0 i1 = 1 := by
      rw [hM₁_entry]
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      rw [ite_eq_right hne01, ite_eq_left rfl,
        Equiv.swap_apply_of_ne_of_ne hne01 hj₀_ne0.symm, Equiv.swap_apply_left]
      simp [inv_mul_cancel₀ hj₀]
    have hM₁_10 : M₁ i1 i0 = -1 := by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i0 i1) hM₁_skew
      simp only [transpose_apply, Matrix.neg_apply, hM₁_01] at h
      exact h
    have hM₁_diag : ∀ i : Fin n, M₁ i i = 0 := fun i => by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hM₁_skew
      simp only [transpose_apply, Matrix.neg_apply] at h
      linear_combination h / 2
    -- Step 2: eliminate entries `(0, j)` and `(1, j)` for `j >= 2` using `Q₂ = 1 + N` (`N^2 = 0`).
    let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if 2 ≤ j.val then
        if i = i0 then M₁ i1 j else if i = i1 then -M₁ i0 j else 0
      else 0
    let Q₂ : Matrix (Fin n) (Fin n) ℂ := 1 + N
    have hN2 : N * N = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine sum_eq_zero fun r _ => ?_
      by_cases hr : 2 ≤ r.val
      · have hr0 : r ≠ i0 := by intro h; have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega
        have hr1 : r ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega
        simp [N, hr0, hr1]
      · simp [N, hr]
    have hQ₂_inv : Q₂ * (1 - N) = 1 := by
      dsimp only [Q₂]
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hN2]
      abel
    have hQ₂_det : Q₂.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hQ₂_inv
      rw [det_mul, det_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    let M₂ := Q₂ᵀ * M₁ * Q₂
    have hM₂_skew : M₂ᵀ = -M₂ := by
      simp [M₂, Matrix.transpose_mul, hM₁_skew, Matrix.mul_assoc]
    have hM₂_det : M₂.det ≠ 0 := by
      simp only [M₂, det_mul, det_transpose]
      exact mul_ne_zero (mul_ne_zero hQ₂_det hM₁_det) hQ₂_det
    have hM₁Q₂_row01 : ∀ (a j : Fin n), a.val < 2 →
        (M₁ * Q₂) a j = if j.val < 2 then M₁ a j else 0 := by
      intro a j ha
      have hM₁Q₂ : (M₁ * Q₂) a j = M₁ a j + (M₁ * N) a j := by
        simp [Q₂, Matrix.mul_add]
      rw [hM₁Q₂]
      by_cases hj : j.val < 2
      · rw [ite_eq_left hj]
        have hMN0 : (M₁ * N) a j = 0 := by
          rw [Matrix.mul_apply]
          refine sum_eq_zero fun r _ => ?_
          simp [N, show ¬ (2 ≤ j.val) by omega]
        rw [hMN0, add_zero]
      · rw [ite_eq_right hj]
        have hj2 : 2 ≤ j.val := by omega
        have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have hMN : (M₁ * N) a j = M₁ a i0 * M₁ i1 j + M₁ a i1 * (-M₁ i0 j) := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ i0),
            ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne01.symm, mem_univ i1⟩)]
          have hrest : (∑ r ∈ (univ.erase i0).erase i1, M₁ a r * N r j) = 0 := by
            refine sum_eq_zero fun r hr => ?_
            have hr1 : r ≠ i1 := (mem_erase.mp hr).1
            have hr0 : r ≠ i0 := (mem_erase.mp (mem_erase.mp hr).2).1
            simp [N, hj2, hr0, hr1]
          rw [hrest, add_zero]
          simp [N, hj2, hne01.symm]
        rw [hMN]
        have ha_cases : a = i0 ∨ a = i1 := by
          rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases ha_cases with rfl | rfl
        · rw [hM₁_diag i0, hM₁_01]; ring
        · rw [hM₁_10, hM₁_diag i1]; ring
    have hM₂_top : ∀ (a j : Fin n), a.val < 2 → M₂ a j = (M₁ * Q₂) a j := by
      intro a j ha
      have ha2 : ¬ (2 ≤ a.val) := by omega
      have hQ₂_col : ∀ r : Fin n, Q₂ᵀ a r = if r = a then 1 else 0 := fun r => by
        simp [Q₂, N, ha2, Matrix.one_apply, eq_comm]
      dsimp only [M₂]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hQ₂_col, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
    have hM₂_01 : M₂ i0 i1 = 1 := by
      rw [hM₂_top i0 i1 (by simp [i0]), hM₁Q₂_row01 i0 i1 (by simp [i0]), ite_eq_left (by simp [i1]), hM₁_01]
    have hM₂_10 : M₂ i1 i0 = -1 := by
      rw [hM₂_top i1 i0 (by simp [i1]), hM₁Q₂_row01 i1 i0 (by simp [i1]), ite_eq_left (by simp [i0]), hM₁_10]
    have hM₂_00 : M₂ i0 i0 = 0 := by
      rw [hM₂_top i0 i0 (by simp [i0]), hM₁Q₂_row01 i0 i0 (by simp [i0]), ite_eq_left (by simp [i0]), hM₁_diag]
    have hM₂_11 : M₂ i1 i1 = 0 := by
      rw [hM₂_top i1 i1 (by simp [i1]), hM₁Q₂_row01 i1 i1 (by simp [i1]), ite_eq_left (by simp [i1]), hM₁_diag]
    have hM₂_tr : ∀ a j : Fin n, a.val < 2 → 2 ≤ j.val → M₂ a j = 0 := fun a j ha hj => by
      rw [hM₂_top a j ha, hM₁Q₂_row01 a j ha, ite_eq_right (by omega)]
    have hM₂_bl : ∀ i b : Fin n, 2 ≤ i.val → b.val < 2 → M₂ i b = 0 := fun i b hi hb => by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A b i) hM₂_skew
      simp only [transpose_apply, Matrix.neg_apply, hM₂_tr b i hb hi, neg_zero] at h
      exact h
    -- Step 3: decompose `M₂` as block diagonal `diag(J_2, M')` and apply induction hypothesis to `M'`.
    have hstep3 : ∀ (B : Matrix (Fin n) (Fin n) ℂ),
        Bᵀ = -B → B.det ≠ 0 →
        B i0 i0 = 0 → B i0 i1 = 1 → B i1 i0 = -1 → B i1 i1 = 0 →
        (∀ a j : Fin n, a.val < 2 → 2 ≤ j.val → B a j = 0) →
        (∀ i b : Fin n, 2 ≤ i.val → b.val < 2 → B i b = 0) →
        ∃ Q₃ : Matrix (Fin n) (Fin n) ℂ, Q₃.det ≠ 0 ∧ Q₃ᵀ * B * Q₃ = sympMat (k + 1) := by
      intro B hB_skew hB_det hB_00 hB_01 hB_10 hB_11 hB_tr hB_bl
      let J₂ : Matrix (Fin 2) (Fin 2) ℂ := sympMat 1
      let M' : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
        Matrix.of fun a b => B ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩
      have hM'_skew : M'ᵀ = -M' := by
        ext a b
        have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ =>
          A ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩) hB_skew
        simpa [M'] using h
      have hB_blk : B.submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
          fromBlocks J₂ 0 0 M' := by
        ext x y
        rcases x with a | a <;> rcases y with b | b
        · fin_cases a <;> fin_cases b
          · simpa [splitFirstTwo, J₂, sympMat, i0] using hB_00
          · simpa [splitFirstTwo, J₂, sympMat, i0, i1] using hB_01
          · simpa [splitFirstTwo, J₂, sympMat, i0, i1] using hB_10
          · simpa [splitFirstTwo, J₂, sympMat, i1] using hB_11
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inl,
            Sum.elim_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
          exact hB_tr ⟨a.val, by omega⟩ ⟨b.val + 2, by omega⟩ a.isLt (by dsimp only; omega)
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inr,
            Sum.elim_inl, fromBlocks_apply₂₁, Matrix.zero_apply]
          exact hB_bl ⟨a.val + 2, by omega⟩ ⟨b.val, by omega⟩ (by dsimp only; omega) b.isLt
        · simp [submatrix_apply, splitFirstTwo, M']
      have hJ₂_det : J₂.det = 1 := by
        rw [Matrix.det_fin_two]
        simp [J₂, sympMat]
      have hM'_det : M'.det ≠ 0 := by
        have hd := congrArg Matrix.det hB_blk
        rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, hJ₂_det, one_mul] at hd
        rwa [← hd]
      obtain ⟨P', hP'_det, hP'_eq⟩ := ih M' hM'_skew hM'_det
      let Q₃ : Matrix (Fin n) (Fin n) ℂ :=
        (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 P').submatrix
          (splitFirstTwo k) (splitFirstTwo k)
      have hQ₃_det : Q₃.det ≠ 0 := by
        dsimp only [Q₃]
        rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul]
        exact hP'_det
      have hsymp_blk : (sympMat (k + 1)).submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
          fromBlocks J₂ 0 0 (sympMat k) := by
        ext x y
        rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inl,
            fromBlocks_apply₁₁, J₂, sympMat, of_apply]
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inl,
            Sum.elim_inr, fromBlocks_apply₁₂, Matrix.zero_apply, sympMat, of_apply]
          have hne : a / 2 ≠ (b + 2) / 2 := by omega
          exact ite_eq_right hne
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inr,
            Sum.elim_inl, fromBlocks_apply₂₁, Matrix.zero_apply, sympMat, of_apply]
          have hne : (a + 2) / 2 ≠ b / 2 := by omega
          exact ite_eq_right hne
        · simp only [submatrix_apply, splitFirstTwo, Equiv.coe_fn_symm_mk, Sum.elim_inr,
            fromBlocks_apply₂₂, sympMat, of_apply]
          have hdiv : ((a + 2) / 2 = (b + 2) / 2) ↔ (a / 2 = b / 2) := by omega
          have hmod1 : (a + 2) % 2 = a % 2 := by omega
          have hmod2 : (b + 2) % 2 = b % 2 := by omega
          simp only [hdiv, hmod1, hmod2]
      have hQ₃_mul : Q₃ᵀ * B * Q₃ = sympMat (k + 1) := by
        have hsub : (Q₃ᵀ * B * Q₃).submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
            (sympMat (k + 1)).submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm := by
          rw [hsymp_blk]
          have hmul_sub : ∀ (A C : Matrix (Fin n) (Fin n) ℂ),
              (A * C).submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
              A.submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm *
              C.submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm := fun A C => by
            ext x y
            simp only [submatrix_apply, Matrix.mul_apply]
            exact (Equiv.sum_comp (splitFirstTwo k).symm _).symm
          rw [hmul_sub, hmul_sub, hB_blk]
          have hQ₃_sub : Q₃.submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
              fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 P' := by
            ext x y; simp [Q₃]
          have hQ₃t_sub : Q₃ᵀ.submatrix (splitFirstTwo k).symm (splitFirstTwo k).symm =
              fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 P'ᵀ := by
            have ht : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 P')ᵀ =
                fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 P'ᵀ := by
              rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero]
            rw [← ht]
            ext x y
            exact congrArg (fun A : Matrix (Fin 2 ⊕ Fin (2 * k)) (Fin 2 ⊕ Fin (2 * k)) ℂ => A y x) hQ₃_sub
          rw [hQ₃_sub, hQ₃t_sub, fromBlocks_multiply, fromBlocks_multiply]
          simp [hP'_eq]
        ext r c
        have h := congrArg (fun A => A (splitFirstTwo k r) (splitFirstTwo k c)) hsub
        simpa using h
      exact ⟨Q₃, hQ₃_det, hQ₃_mul⟩
    obtain ⟨Q₃, hQ₃_det, hQ₃_mul⟩ :=
      hstep3 M₂ hM₂_skew hM₂_det hM₂_00 hM₂_01 hM₂_10 hM₂_11 hM₂_tr hM₂_bl
    refine ⟨Q₁ * Q₂ * Q₃, ?_, ?_⟩
    · rw [det_mul, det_mul]
      exact mul_ne_zero (mul_ne_zero hQ₁_det hQ₂_det) hQ₃_det
    · calc
        (Q₁ * Q₂ * Q₃)ᵀ * M * (Q₁ * Q₂ * Q₃)
          = Q₃ᵀ * (Q₂ᵀ * (Q₁ᵀ * M * Q₁) * Q₂) * Q₃ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Q₃ᵀ * M₂ * Q₃ := rfl
        _ = sympMat (k + 1) := hQ₃_mul

/-- Nonvanishing of `pfaffianSum M` for every invertible complex skew-symmetric matrix `M`. -/
theorem pfaffianSum_ne_zero_of_skew_det_ne_zero {k : ℕ}
    (M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) (hskew : Mᵀ = -M) (hdet : M.det ≠ 0) :
    pfaffianSum M ≠ 0 := by
  obtain ⟨P, hPdet, hPeq⟩ := skew_congruence_sympMat M hskew hdet
  have hc := pfaffianSum_congruence M P
  rw [hPeq] at hc
  intro h0
  rw [h0, mul_zero] at hc
  exact pfaffianSum_sympMat_ne_zero k hc

/-- Rank-bounded affine-line degree cap (Section 9):
if `M₁` is skew-symmetric of rank at most `2 * a`, then for any `M₀`, the polynomial
`pfaffianSum (M₀ + X * M₁)` in `Polynomial ℂ` has degree at most `a`. -/
theorem pfaffianSum_line_degree_le {k a : ℕ}
    (M₀ M₁ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)
    (hskew₁ : M₁ᵀ = -M₁) (hrk : M₁.rank ≤ 2 * a) :
    (pfaffianSum (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C)).natDegree ≤ a := by
  let r := M₁.rank
  let K := LinearMap.ker M₁.mulVecLin
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  have hnull : r + finrank ℂ K = 2 * k := by
    have h := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
    rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at h
    exact h
  have hr_le : r ≤ 2 * k := by omega
  have hdimW : finrank ℂ W = r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hKW
    rw [Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  have hdimK : finrank ℂ K = 2 * k - r := by omega
  let bW := Module.finBasis ℂ W
  let bK := Module.finBasis ℂ K
  let eW : Fin r ≃ Fin (finrank ℂ W) := Fintype.equivOfCardEq (by simp [hdimW])
  let eK : Fin (2 * k - r) ≃ Fin (finrank ℂ K) := Fintype.equivOfCardEq (by simp [hdimK])
  let v : Fin (2 * k) → (Fin (2 * k) → ℂ) := fun j =>
    if h : j.val < r then (bW (eW ⟨j.val, h⟩)).1 else (bK (eK ⟨j.val - r, by omega⟩)).1
  -- The vectors `v` are linearly independent, hence the matrix `P` with columns `v` is invertible.
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let wSum : Fin (2 * k) → ℂ := ∑ j ∈ univ.filter (fun j : Fin (2 * k) => j.val < r), c j • v j
    let kSum : Fin (2 * k) → ℂ := ∑ j ∈ univ.filter (fun j : Fin (2 * k) => ¬ j.val < r), c j • v j
    have hw_mem : wSum ∈ W := Submodule.sum_mem W fun j hj =>
      Submodule.smul_mem W _ (by
        have hlt : j.val < r := (mem_filter.mp hj).2
        simp only [v, dite_eq_left hlt]
        exact (bW (eW ⟨j.val, hlt⟩)).2)
    have hk_mem : kSum ∈ K := Submodule.sum_mem K fun j hj =>
      Submodule.smul_mem K _ (by
        have hge : ¬ j.val < r := (mem_filter.mp hj).2
        simp only [v, dite_eq_right hge]
        exact (bK (eK ⟨j.val - r, by omega⟩)).2)
    have hsplit : wSum + kSum = 0 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (2 * k))))
        (p := fun j : Fin (2 * k) => j.val < r) (f := fun j => c j • v j)
      exact h.trans hc
    have hw0 : wSum = 0 := by
      have hneg : wSum = -kSum := eq_neg_of_add_eq_zero_left hsplit
      have hmem : wSum ∈ K ⊓ W := ⟨hneg ▸ K.neg_mem hk_mem, hw_mem⟩
      rwa [hKW.inf_eq_bot, Submodule.mem_bot] at hmem
    have hk0 : kSum = 0 := by
      rw [hw0, zero_add] at hsplit; exact hsplit
    intro j
    by_cases hj : j.val < r
    · have hw_eq : (∑ u : Fin (finrank ℂ W),
          c ⟨(eW.symm u).val, lt_of_lt_of_le (eW.symm u).isLt hr_le⟩ • bW u) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
        rw [← hw0]
        unfold wSum
        refine (Finset.sum_bij (fun (x : Fin (2 * k)) hx => eW ⟨x.val, (mem_filter.mp hx).2⟩)
          (fun _ _ => mem_univ _)
          (fun x₁ _ x₂ _ heq => Fin.ext (congrArg (fun u : Fin r => u.val) (eW.injective heq)))
          (fun u _ => ⟨⟨(eW.symm u).val, lt_of_lt_of_le (eW.symm u).isLt hr_le⟩,
            mem_filter.mpr ⟨mem_univ _, (eW.symm u).isLt⟩, by simp⟩)
          (fun x hx => ?_)).symm
        have hlt : x.val < r := (mem_filter.mp hx).2
        simp [v, hlt]
      have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hw_eq (eW ⟨j.val, hj⟩)
      simpa using h0
    · have hk_eq : (∑ u : Fin (finrank ℂ K),
          c ⟨(eK.symm u).val + r, by have := (eK.symm u).isLt; omega⟩ • bK u) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
        rw [← hk0]
        unfold kSum
        refine (Finset.sum_bij (fun (x : Fin (2 * k)) hx => eK ⟨x.val - r, by
              have := (mem_filter.mp hx).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq => by
            have h1 := (mem_filter.mp hx₁).2
            have h2 := (mem_filter.mp hx₂).2
            have hv := congrArg Fin.val (eK.injective heq)
            dsimp only at hv
            exact Fin.ext (by omega))
          (fun u _ => ⟨⟨(eK.symm u).val + r, by have := (eK.symm u).isLt; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by
              have hsub : (eK.symm u).val + r - r = (eK.symm u).val := by omega
              simp [hsub]⟩)
          (fun x hx => ?_)).symm
        have hge : ¬ x.val < r := (mem_filter.mp hx).2
        have hadd : x.val - r + r = x.val := by omega
        simp [v, hge, hadd]
      have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hk_eq (eK ⟨j.val - r, by omega⟩)
      have hadd : j.val - r + r = j.val := by omega
      simpa [hadd] using h0
  let P : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := Matrix.of fun i j => v j i
  have hP_det : P.det ≠ 0 := by
    have hli_col : LinearIndependent ℂ P.col := hv_li
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp
      (mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr hli_col)))
  -- For `j >= r`, column `j` of `P` lies in `ker M₁`, so `(Pᵀ * M₁ * P) i j = 0`.
  have hM₁P_col : ∀ i j : Fin (2 * k), ¬ j.val < r → (M₁ * P) i j = 0 := by
    intro i j hj
    have hvj : v j ∈ K := by
      simp only [v, dite_eq_right hj]
      exact (bK (eK ⟨j.val - r, by omega⟩)).2
    have hmul := congrFun (LinearMap.mem_ker.mp hvj) i
    simpa [mulVecLin_apply, mulVec, dotProduct, Matrix.mul_apply, P] using hmul
  let M₀' := Pᵀ * M₀ * P
  let M₁' := Pᵀ * M₁ * P
  have hM₁'_skew : M₁'ᵀ = -M₁' := by
    simp [M₁', Matrix.transpose_mul, hskew₁, Matrix.mul_assoc]
  have hM₁'_zero : ∀ i j : Fin (2 * k), ¬ (i.val < r ∧ j.val < r) → M₁' i j = 0 := by
    intro i j hnot
    by_cases hj : j.val < r
    · have hi : ¬ i.val < r := fun h => hnot ⟨h, hj⟩
      have hskew_ij := congrArg (fun A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ => A j i) hM₁'_skew
      simp only [transpose_apply, Matrix.neg_apply] at hskew_ij
      have hji : M₁' j i = 0 := by
        dsimp only [M₁']
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact sum_eq_zero fun t _ => by rw [hM₁P_col t i hi, mul_zero]
      rw [hji, neg_zero] at hskew_ij
      exact hskew_ij
    · dsimp only [M₁']
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact sum_eq_zero fun t _ => by rw [hM₁P_col t j hj, mul_zero]
  let N : Matrix (Fin (2 * k)) (Fin (2 * k)) (Polynomial ℂ) :=
    M₀'.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁'.map Polynomial.C
  have hN_cong : N = (P.map Polynomial.C)ᵀ *
      (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C) * (P.map Polynomial.C) := by
    have hC_mul : ∀ A B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ,
        (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := fun A B => by
      ext i j; simp [Matrix.mul_apply]
    have hC_t : (P.map Polynomial.C)ᵀ = Pᵀ.map Polynomial.C := by ext i j; rfl
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hC_t,
      ← hC_mul, ← hC_mul, ← hC_mul, ← hC_mul]
  have hpf_cong : pfaffianSum N =
      Polynomial.C P.det *
        pfaffianSum (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M₁.map Polynomial.C) := by
    rw [hN_cong, pfaffianSum_congruence]
    congr 1
    exact (RingHom.map_det Polynomial.C P).symm
  have hN_deg_le : ∀ i j : Fin (2 * k),
      (N i j).natDegree ≤ if i.val < r ∧ j.val < r then 1 else 0 := by
    intro i j
    by_cases h : i.val < r ∧ j.val < r
    · rw [ite_eq_left h]
      simp only [N, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    · rw [ite_eq_right h]
      simp only [N, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        hM₁'_zero i j h, map_zero, mul_zero, add_zero, Polynomial.natDegree_C, le_refl]
  have hpfN_deg : (pfaffianSum N).natDegree ≤ a := by
    unfold pfaffianSum
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro σ _
    have hsgn_deg : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ).natDegree = 0 := by
      have : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
        simp
      rw [this, Polynomial.natDegree_C]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [hsgn_deg, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum_le : (∑ t : Fin k, (N (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩)).natDegree) ≤
        (univ.filter fun t : Fin k =>
          (σ ⟨2 * t.val, by omega⟩).val < r ∧ (σ ⟨2 * t.val + 1, by omega⟩).val < r).card := by
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun t _ => hN_deg_le _ _
    refine hsum_le.trans ?_
    let B : Finset (Fin k) := univ.filter fun t : Fin k =>
      (σ ⟨2 * t.val, by omega⟩).val < r ∧ (σ ⟨2 * t.val + 1, by omega⟩).val < r
    let Rset : Finset (Fin (2 * k)) := univ.filter fun x : Fin (2 * k) => x.val < r
    let f0 : Fin k → Fin (2 * k) := fun t => σ ⟨2 * t.val, by omega⟩
    let f1 : Fin k → Fin (2 * k) := fun t => σ ⟨2 * t.val + 1, by omega⟩
    have hf0_inj : Function.Injective f0 := fun t₁ t₂ h => by
      have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; exact Fin.ext (by omega)
    have hf1_inj : Function.Injective f1 := fun t₁ t₂ h => by
      have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; exact Fin.ext (by omega)
    have hdisj : Disjoint (B.image f0) (B.image f1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨t₀, _, rfl⟩ := mem_image.mp hx0
      obtain ⟨t₁, _, heq⟩ := mem_image.mp hx1
      have hv := congrArg Fin.val (σ.injective heq)
      dsimp only at hv
      omega
    have hsub : B.image f0 ∪ B.image f1 ⊆ Rset := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.1⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2⟩
    have hRcard : Rset.card ≤ r := by
      have hcard_range : Rset.card ≤ (Finset.range r).card := by
        refine Finset.card_le_card_of_injOn (fun x : Fin (2 * k) => x.val)
          (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
          (fun x₁ _ x₂ _ h => Fin.ext h)
      simpa using hcard_range
    have h2B : 2 * B.card ≤ r := by
      have h1 : (B.image f0 ∪ B.image f1).card ≤ Rset.card := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hf0_inj,
        Finset.card_image_of_injective _ hf1_inj] at h1
      omega
    change B.card ≤ a
    omega
  rw [← Polynomial.natDegree_C_mul hP_det, ← hpf_cong]
  exact hpfN_deg

end SecantCubic
