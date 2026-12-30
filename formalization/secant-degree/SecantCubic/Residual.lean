import SecantCubic.Format
import SecantThreshold.Residual
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Matrix.Basic

/-!
# Multi-Color Sector Uniqueness, Split-Pair Counting, and Signed Reordering

Unconditional algebraic and combinatorial results for all three cubic formats
`kappa in {(3), (2,1), (1,1,1)}` from Sections 4, 5, and 6:
- Multi-color sector uniqueness (`sector_unique_cubic`)
- Exact split-pair limiting factor `(prod_c l_c! * t_c^{l_c}) / (prod_c d_c!)` (Eq. 13),
  including the Waring formula `2^l * l! / (2l)!`, mixed `(2,1)`, and ordinary `(1,1,1)`
- Adjacent slot reordering sign `(-1)^(u * v)` between color-first and slot-first orders
- Odd one-body marginal contraction identity for skew matrices (Eq. 11)
- Same-color split-pair conjugation identity showing the two 3-cycles are disjoint even
  within a single color (Section 6)
- Outgoing-swap variance identity (Section 4, Eq. 8).
-/

noncomputable section

namespace SecantCubic

open Finset Equiv

section SectorUniqueness

/-- Residual count in color `c` from `Y_e` slots of multiplicities `l e` (Section 6):
`d_c = kappa_c * (sum_e l_e) - l_c`. -/
def residualCount (κ : CubicFormat) (l : κ.Color → ℕ) (c : κ.Color) : ℕ :=
  κ.mult c * (∑ e : κ.Color, l e) - l c

theorem residualCount_eq_sum_remMult (κ : CubicFormat) (l : κ.Color → ℕ) (c : κ.Color) :
    residualCount κ l c = ∑ e : κ.Color, κ.remMult e c * l e := by
  have h : κ.mult c * (∑ e : κ.Color, l e) =
      (∑ e : κ.Color, κ.remMult e c * l e) + l c := by
    calc
      _ = ∑ e : κ.Color, (κ.remMult e c * l e + if c = e then l e else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : c = e
        · subst e
          simp only [CubicFormat.remMult, ite_true]
          conv_lhs => rw [← Nat.sub_add_cancel (κ.mult_pos c), Nat.add_mul, one_mul]
        · simp [CubicFormat.remMult, he]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  unfold residualCount
  rw [h, Nat.add_sub_cancel]

/-- Multi-color sector uniqueness for all three cubic formats (Section 6):
total odd count, bounded even count, total slot count, and residual counts per color
uniquely determine `k`, zero erasures, and every `l_c`. -/
theorem sector_unique_cubic (κ : CubicFormat) {l l' : κ.Color → ℕ} {k k' e : ℕ}
    (ho : 2 * k' + ∑ c, l' c = 2 * k + ∑ c, l c)
    (he : k' ≤ k)
    (hs : k' + (∑ c, l' c) + e = k + ∑ c, l c)
    (hD : ∀ c, residualCount κ l' c = residualCount κ l c) :
    k' = k ∧ e = 0 ∧ l' = l := by
  have hk : k' = k := by omega
  have he0 : e = 0 := by omega
  have hsum : ∑ c, l' c = ∑ c, l c := by omega
  refine ⟨hk, he0, funext fun c => ?_⟩
  have hle : l c ≤ ∑ a, l a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  have hle' : l' c ≤ ∑ a, l' a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  have hm : 1 ≤ κ.mult c := κ.mult_pos c
  have hmul : ∑ a, l a ≤ κ.mult c * ∑ a, l a := Nat.le_mul_of_pos_left _ hm
  have hmul' : ∑ a, l' a ≤ κ.mult c * ∑ a, l' a := Nat.le_mul_of_pos_left _ hm
  have hDc := hD c
  unfold residualCount at hDc
  rw [hsum] at hDc hle' hmul'
  omega

end SectorUniqueness

section SplitPairFactor

/-- Pair-preserving permutations: for each species `e`, permute the `l e` slots of type `Y_e`
and independently permute internal same-color residual positions within each slot. -/
abbrev CubicPairPerm (κ : CubicFormat) (l : κ.Color → ℕ) :=
  (e : κ.Color) → Perm (Fin (l e)) × (Fin (l e) → (c : κ.Color) → Perm (Fin (κ.remMult e c)))

/-- All residual permutations acting independently on the `d_c` residual positions of each color `c`. -/
abbrev CubicMarkPerm (κ : CubicFormat) (l : κ.Color → ℕ) :=
  (c : κ.Color) → Perm (Σ e : κ.Color, Fin (l e) × Fin (κ.remMult e c))

/-- Embedding of pair-preserving permutations into the full residual permutation group. -/
def moveCubicPairs {κ : CubicFormat} {l : κ.Color → ℕ}
    (p : CubicPairPerm κ l) : CubicMarkPerm κ l :=
  fun c =>
    Equiv.sigmaCongrRight fun e =>
      { toFun := fun ⟨i, j⟩ => ⟨(p e).1 i, (p e).2 i c j⟩
        invFun := fun ⟨i, j⟩ => ⟨(p e).1.symm i, ((p e).2 ((p e).1.symm i) c).symm j⟩
        left_inv := fun ⟨i, j⟩ => by simp
        right_inv := fun ⟨i, j⟩ => by simp }

private theorem exists_remMult_pos (κ : CubicFormat) (e : κ.Color) :
    ∃ c : κ.Color, 0 < κ.remMult e c := by
  by_contra h
  push Not at h
  have h0 : ∑ c : κ.Color, κ.remMult e c = 0 :=
    Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_le_zero (h c)
  have h2 := κ.sum_remMult e
  omega

theorem moveCubicPairs_injective (κ : CubicFormat) (l : κ.Color → ℕ) :
    Function.Injective (moveCubicPairs (κ := κ) (l := l)) := by
  intro p q h
  funext e
  have houter : (p e).1 = (q e).1 := by
    obtain ⟨c, hc⟩ := exists_remMult_pos κ e
    ext i
    have hval := DFunLike.congr_fun (congrFun h c) ⟨e, i, ⟨0, hc⟩⟩
    change (⟨e, ((p e).1 i, (p e).2 i c ⟨0, hc⟩)⟩ :
      Σ e' : κ.Color, Fin (l e') × Fin (κ.remMult e' c)) =
      ⟨e, ((q e).1 i, (q e).2 i c ⟨0, hc⟩)⟩ at hval
    have hpair := eq_of_heq (Sigma.mk.inj hval).2
    exact congrArg Fin.val (congrArg Prod.fst hpair)
  refine Prod.ext houter ?_
  funext i c
  ext j
  have hval := DFunLike.congr_fun (congrFun h c) ⟨e, i, j⟩
  change (⟨e, ((p e).1 i, (p e).2 i c j)⟩ :
    Σ e' : κ.Color, Fin (l e') × Fin (κ.remMult e' c)) =
    ⟨e, ((q e).1 i, (q e).2 i c j)⟩ at hval
  have hpair := eq_of_heq (Sigma.mk.inj hval).2
  exact congrArg Fin.val (congrArg Prod.snd hpair)

/-- Exact Eq. (13) pair-preserving count and total residual permutation count
for all three cubic formats `kappa in {(3), (2,1), (1,1,1)}`. -/
theorem cubic_whole_pair_count (κ : CubicFormat) (l : κ.Color → ℕ) :
    Nat.card (Set.range (moveCubicPairs (κ := κ) (l := l))) =
      ∏ c : κ.Color, (l c).factorial * (κ.tColor c) ^ (l c) ∧
    Nat.card (CubicMarkPerm κ l) =
      ∏ c : κ.Color, (residualCount κ l c).factorial := by
  constructor
  · rw [Nat.card_congr (Equiv.ofInjective _ (moveCubicPairs_injective κ l)).symm]
    simp only [CubicPairPerm, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin, prod_const, card_univ, CubicFormat.tColor]
  · simp only [CubicMarkPerm, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    refine prod_congr rfl fun c _ => ?_
    rw [residualCount_eq_sum_remMult]
    congr 1
    exact sum_congr rfl fun e _ => Nat.mul_comm _ _

/-- Exact rational limiting factor in Eq. (13). -/
def splitPairFactor (κ : CubicFormat) (l : κ.Color → ℕ) : ℚ :=
  ((Nat.card (Set.range (moveCubicPairs (κ := κ) (l := l))) : ℚ) /
   (Nat.card (CubicMarkPerm κ l) : ℚ))

theorem splitPairFactor_eq (κ : CubicFormat) (l : κ.Color → ℕ) :
    splitPairFactor κ l =
      (∏ c : κ.Color, ((l c).factorial * (κ.tColor c) ^ (l c) : ℚ)) /
      (∏ c : κ.Color, ((residualCount κ l c).factorial : ℚ)) := by
  unfold splitPairFactor
  obtain ⟨h1, h2⟩ := cubic_whole_pair_count κ l
  rw [h1, h2]
  push_cast
  rfl

/-- Waring specialization of Eq. (13): `2^l * l! / (2l)!`. -/
theorem splitPairFactor_waring (n : ℕ) :
    splitPairFactor .waring (fun _ => n) =
      ((2 ^ n * n.factorial : ℕ) : ℚ) / ((2 * n).factorial : ℚ) := by
  rw [splitPairFactor_eq]
  have hr : residualCount .waring (fun _ => n) ⟨0, by decide⟩ = 2 * n := by
    unfold residualCount
    change 3 * (∑ _ : Fin 1, n) - n = 2 * n
    simp [Fin.sum_univ_one]
    omega
  change (∏ c : Fin 1, ((n.factorial : ℚ) * ((CubicFormat.waring.tColor c : ℚ) ^ n))) /
      (∏ c : Fin 1, ((residualCount .waring (fun _ => n) c).factorial : ℚ)) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  change ((n.factorial : ℚ) * ((CubicFormat.waring.tColor ⟨0, by decide⟩ : ℚ) ^ n)) /
      ((residualCount .waring (fun _ => n) ⟨0, by decide⟩).factorial : ℚ) = _
  rw [CubicFormat.tColor_waring, hr]
  push_cast
  ring

/-- Mixed `(2,1)` specialization of Eq. (13): `(l0! * l1! * 2^{l1}) / ((l0 + 2*l1)! * l0!)`. -/
theorem splitPairFactor_mixed (l₀ l₁ : ℕ) :
    splitPairFactor .mixed (fun c : CubicFormat.mixed.Color => if c.val = 0 then l₀ else l₁) =
      ((l₀.factorial * (l₁.factorial * 2 ^ l₁) : ℕ) : ℚ) /
      (((l₀ + 2 * l₁).factorial * l₀.factorial : ℕ) : ℚ) := by
  let l : CubicFormat.mixed.Color → ℕ := fun c => if c.val = 0 then l₀ else l₁
  rw [splitPairFactor_eq]
  have hr0 : residualCount .mixed l ⟨0, by decide⟩ = l₀ + 2 * l₁ := by
    unfold residualCount
    change 2 * (∑ e : Fin 2, l e) - l (0 : Fin 2) = l₀ + 2 * l₁
    rw [Fin.sum_univ_two]; simp [l]; omega
  have hr1 : residualCount .mixed l ⟨1, by decide⟩ = l₀ := by
    unfold residualCount
    change 1 * (∑ e : Fin 2, l e) - l (1 : Fin 2) = l₀
    rw [Fin.sum_univ_two]; simp [l]
  obtain ⟨ht0, ht1⟩ := CubicFormat.tColor_mixed
  change (∏ c : Fin 2, ((l c).factorial * (CubicFormat.mixed.tColor c) ^ (l c) : ℚ)) /
      (∏ c : Fin 2, ((residualCount .mixed l c).factorial : ℚ)) = _
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  change ((l ⟨0, by decide⟩).factorial * (CubicFormat.mixed.tColor ⟨0, by decide⟩) ^ (l ⟨0, by decide⟩) : ℚ) *
      ((l ⟨1, by decide⟩).factorial * (CubicFormat.mixed.tColor ⟨1, by decide⟩) ^ (l ⟨1, by decide⟩) : ℚ) /
      (((residualCount .mixed l ⟨0, by decide⟩).factorial : ℚ) *
       ((residualCount .mixed l ⟨1, by decide⟩).factorial : ℚ)) = _
  rw [ht0, ht1, hr0, hr1]
  simp only [l, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ite_true, show (1 : ℕ) ≠ 0 by omega,
    ite_false, Nat.cast_one, one_pow, mul_one]

/-- Ordinary `(1,1,1)` specialization of Eq. (13): `(prod_c l_c!) / (prod_c (sum_{e != c} l_e)!)`. -/
theorem splitPairFactor_ordinary (l : CubicFormat.ordinary.Color → ℕ) :
    splitPairFactor .ordinary l =
      (∏ c : CubicFormat.ordinary.Color, (l c).factorial : ℚ) /
      (∏ c : CubicFormat.ordinary.Color, (∑ e ∈ univ.erase c, l e).factorial : ℚ) := by
  rw [splitPairFactor_eq]
  congr 1
  · refine prod_congr rfl fun c _ => ?_
    simp [CubicFormat.tColor_ordinary]
  · refine prod_congr rfl fun c _ => ?_
    have hr : residualCount .ordinary l c = ∑ e ∈ univ.erase c, l e := by
      unfold residualCount
      have hsum := sum_erase_add univ l (mem_univ c)
      simp [CubicFormat.mult]
      omega
    rw [hr]

end SplitPairFactor

section SignedReordering

/-- Sign of moving a contiguous block of `u` odd factors past a contiguous block of `v` odd
factors is `(-1)^(u * v)` (Section 4: adjacent slot swap in slot-first order).
Realized explicitly as `(finRotate (u + v)) ^ v`, which shifts indices `< u` by `+v` and wraps
indices `>= u` down by `-u`. -/
def blockSwapPerm (u v : ℕ) : Perm (Fin (u + v)) :=
  (finRotate (u + v)) ^ v

theorem blockSwapPerm_apply (u v : ℕ) (i : Fin (u + v)) :
    (blockSwapPerm u v i).val = if i.val < u then i.val + v else i.val - u := by
  have hrot : ∀ (n k : ℕ) (x : Fin n), (((finRotate n) ^ k) x).val = (x.val + k) % n := by
    intro n k
    induction k with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ihk =>
      intro x
      cases n with
      | zero => exact Fin.elim0 x
      | succ n =>
        rw [pow_succ', Perm.mul_apply]
        have hstep : ∀ y : Fin (n + 1), (finRotate (n + 1) y).val = (y.val + 1) % (n + 1) := by
          intro y
          rw [finRotate_apply]
          simp [Fin.val_add]
        rw [hstep, ihk]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
  rw [blockSwapPerm, hrot]
  by_cases hlt : i.val < u
  · rw [ite_eq_left hlt, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hlt]
    have hsub : i.val + v = (i.val - u) + (u + v) := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Adjacent block swap parity: swapping a block of `u` odd factors with a block of `v`
odd factors has sign `(-1)^(u * v)`. -/
theorem blockSwapPerm_sign (u v : ℕ) :
    (Perm.sign (blockSwapPerm u v) : ℤ) = (-1 : ℤ) ^ (u * v) := by
  unfold blockSwapPerm
  cases u with
  | zero =>
    have h1 : (finRotate (0 + v)) ^ v = 1 := by
      ext i
      have h := blockSwapPerm_apply 0 v i
      simp [blockSwapPerm] at h
      exact h
    rw [h1, map_one]; simp
  | succ u =>
    cases v with
    | zero => simp
    | succ v =>
      rw [map_pow]
      have hn : u + 1 + (v + 1) = (u + 1 + v) + 1 := by omega
      have hsign_rot : (Perm.sign (finRotate (u + 1 + (v + 1))) : ℤ) = (-1 : ℤ) ^ (u + 1 + v) := by
        rw [hn, sign_finRotate]; simp
      push_cast
      rw [hsign_rot, ← pow_mul]
      have hpar : (u + 1 + v) * (v + 1) % 2 = ((u + 1) * (v + 1)) % 2 := by
        have : (u + 1 + v) * (v + 1) = (u + 1) * (v + 1) + v * (v + 1) := by ring
        rw [this]
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self v
        omega
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two ((u + 1) * (v + 1)), hpar]

open Matrix in
/-- Odd one-body marginal contraction identity (Section 5, Eq. 11):
for a skew matrix `X` (`X^T = -X`), replacing odd index `j` by `i` in oriented pairs `{u < v}`
with the reordering sign yields `sum_l X_{i, l} * star(X_{j, l})`. -/
theorem skew_odd_marginal {I : Type*} [Fintype I] [LinearOrder I]
    (X : Matrix I I ℂ) (hskew : Xᵀ = -X) (i j : I) :
    ∑ l : I,
      (if i < l then X i l else if l < i then -X l i else 0) *
      star (if j < l then X j l else if l < j then -X l j else 0) =
    ∑ l : I, X i l * star (X j l) := by
  refine sum_congr rfl fun l _ => ?_
  have hdiag : ∀ a : I, X a a = 0 := fun a => by
    have h := congrArg (fun M : Matrix I I ℂ => M a a) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linear_combination h / 2
  have hanti : ∀ a b : I, -X b a = X a b := fun a b => by
    have h := congrArg (fun M : Matrix I I ℂ => M b a) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linear_combination -h
  have hterm : ∀ a : I, (if a < l then X a l else if l < a then -X l a else 0) = X a l := fun a => by
    rcases lt_trichotomy a l with hal | rfl | hla
    · simp [hal]
    · simp [hdiag]
    · simp [hla.not_gt, hla, hanti]
  rw [hterm i, hterm j]

end SignedReordering

section SameColorSplitConjugation

variable {T : Type} [DecidableEq T]

/-- Two-coordinate simultaneous swap `(a1, r1) * (a2, r2)` used in Section 6 for swapping
a `Y_c` slot with an outside copy, even when both residual coordinates lie in the same color. -/
def pairSwap (a₁ a₂ r₁ r₂ : T) : Perm T :=
  swap a₁ r₁ * swap a₂ r₂

/-- Same-color split-pair conjugation identity (Section 6):
When two residual coordinates of a `Y` slot at `(t1, t2)` are fed from distinct input pairs
(coordinate 1 from `a1` of pair `(a1, a2)` and coordinate 2 from `b2` of another pair) and
all outside copies `(j1, j2)`, `(k1, k2)`, `(r1, r2)` are disjoint pairs in the SAME color:
1. The two induced 3-cycles `cycle3 a1 k1 j1` and `cycle3 b2 k2 j2` are disjoint (commute).
2. Conjugating by the two-coordinate swap `pairSwap a1 a2 r1 r2` moves `a1` to `r1` in the
   first 3-cycle and leaves the second 3-cycle completely untouched! -/
theorem split_conjugation_same_color (u : Perm T)
    (t₁ t₂ a₁ a₂ b₂ j₁ j₂ k₁ k₂ r₁ r₂ : T)
    (ht₁ : u t₁ = a₁) (ht₂ : u t₂ = b₂)
    (uj₁ : u j₁ = j₁) (uj₂ : u j₂ = j₂) (uk₁ : u k₁ = k₁) (uk₂ : u k₂ = k₂)
    (ha₁₂ : a₁ ≠ a₂) (ha₁r₂ : a₁ ≠ r₂) (_ha₂r₁ : a₂ ≠ r₁)
    (hb₂a₁ : b₂ ≠ a₁) (hb₂a₂ : b₂ ≠ a₂) (hb₂r₁ : b₂ ≠ r₁) (hb₂r₂ : b₂ ≠ r₂)
    (hj₁a₁ : j₁ ≠ a₁) (hj₁a₂ : j₁ ≠ a₂) (hj₁r₁ : j₁ ≠ r₁) (hj₁r₂ : j₁ ≠ r₂)
    (hk₁a₁ : k₁ ≠ a₁) (hk₁a₂ : k₁ ≠ a₂) (hk₁r₁ : k₁ ≠ r₁) (hk₁r₂ : k₁ ≠ r₂)
    (hj₂a₁ : j₂ ≠ a₁) (hj₂a₂ : j₂ ≠ a₂) (hj₂r₁ : j₂ ≠ r₁) (hj₂r₂ : j₂ ≠ r₂)
    (hk₂a₁ : k₂ ≠ a₁) (hk₂a₂ : k₂ ≠ a₂) (hk₂r₁ : k₂ ≠ r₁) (hk₂r₂ : k₂ ≠ r₂)
    (hdisj : ({a₁, k₁, j₁} : Finset T) ∩ {b₂, k₂, j₂} = ∅) :
    let s := pairSwap a₁ a₂ r₁ r₂
    let c₁ := u * SecantThreshold.cycle3 t₁ k₁ j₁ * u⁻¹
    let c₂ := u * SecantThreshold.cycle3 t₂ k₂ j₂ * u⁻¹
    Commute c₁ c₂ ∧
    s * c₁ * s⁻¹ = swap k₁ j₁ * swap r₁ j₁ ∧
    s * c₂ * s⁻¹ = SecantThreshold.cycle3 b₂ k₂ j₂ := by
  dsimp only
  have hc₁ : u * SecantThreshold.cycle3 t₁ k₁ j₁ * u⁻¹ = SecantThreshold.cycle3 a₁ k₁ j₁ := by
    rw [SecantThreshold.cycle_conjugate, ht₁, uk₁, uj₁]
  have hc₂ : u * SecantThreshold.cycle3 t₂ k₂ j₂ * u⁻¹ = SecantThreshold.cycle3 b₂ k₂ j₂ := by
    rw [SecantThreshold.cycle_conjugate, ht₂, uk₂, uj₂]
  rw [hc₁, hc₂]
  refine ⟨?_, ?_, ?_⟩
  · -- Disjoint supports imply commutation
    apply Perm.Disjoint.commute
    intro x
    by_contra h
    push Not at h
    have hmem1 : x ∈ ({a₁, k₁, j₁} : Finset T) := by
      by_contra hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      apply h.1
      simp [SecantThreshold.cycle3, swap_apply_of_ne_of_ne, hx.1, hx.2.1, hx.2.2]
    have hmem2 : x ∈ ({b₂, k₂, j₂} : Finset T) := by
      by_contra hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      apply h.2
      simp [SecantThreshold.cycle3, swap_apply_of_ne_of_ne, hx.1, hx.2.1, hx.2.2]
    have := mem_inter.mpr ⟨hmem1, hmem2⟩
    rw [hdisj] at this
    exact notMem_empty x this
  · rw [SecantThreshold.cycle_conjugate]
    have hs_a₁ : pairSwap a₁ a₂ r₁ r₂ a₁ = r₁ := by
      simp [pairSwap, swap_apply_of_ne_of_ne ha₁₂ ha₁r₂]
    have hs_k₁ : pairSwap a₁ a₂ r₁ r₂ k₁ = k₁ := by
      simp [pairSwap, swap_apply_of_ne_of_ne hk₁a₂ hk₁r₂, swap_apply_of_ne_of_ne hk₁a₁ hk₁r₁]
    have hs_j₁ : pairSwap a₁ a₂ r₁ r₂ j₁ = j₁ := by
      simp [pairSwap, swap_apply_of_ne_of_ne hj₁a₂ hj₁r₂, swap_apply_of_ne_of_ne hj₁a₁ hj₁r₁]
    rw [hs_a₁, hs_k₁, hs_j₁]
    rfl
  · rw [SecantThreshold.cycle_conjugate]
    have hs_b₂ : pairSwap a₁ a₂ r₁ r₂ b₂ = b₂ := by
      simp [pairSwap, swap_apply_of_ne_of_ne hb₂a₂ hb₂r₂, swap_apply_of_ne_of_ne hb₂a₁ hb₂r₁]
    have hs_k₂ : pairSwap a₁ a₂ r₁ r₂ k₂ = k₂ := by
      simp [pairSwap, swap_apply_of_ne_of_ne hk₂a₂ hk₂r₂, swap_apply_of_ne_of_ne hk₂a₁ hk₂r₁]
    have hs_j₂ : pairSwap a₁ a₂ r₁ r₂ j₂ = j₂ := by
      simp [pairSwap, swap_apply_of_ne_of_ne hj₂a₂ hj₂r₂, swap_apply_of_ne_of_ne hj₂a₁ hj₂r₁]
    rw [hs_b₂, hs_k₂, hs_j₂]

/-- Outgoing-swap group-ring identity (Section 4, Eq. 8):
For any two distinct swap partners `j != k` from `t`, `(t j) * (t k) = (j k) * (t j)`. -/
theorem outgoing_swap_braid {R : Type*} [Ring R] (π : Perm T →* R)
    {t j k : T} (hjk : j ≠ k) (htj : t ≠ j) (htk : t ≠ k) :
    π (swap t j) * π (swap t k) = π (swap j k) * π (swap t j) := by
  rw [← map_mul, ← map_mul]
  congr 1
  ext x
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

end SameColorSplitConjugation

end SecantCubic
