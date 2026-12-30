import SecantAboveThree.Pfaffian
import SecantAboveThree.OneOddGrowth
import SecantAboveThree.OneOddCharging
import SecantAboveThree.Regions
import SecantAboveThree.Parameters
import SecantThreshold.Bounds

/-!
# End-to-End Assembly of Eq. (1), Eq. (2), Eq. (3), and `alpha_{floor(c*d)} = Omega_c(d^(10/9))`

Wires together all unconditional algebraic, combinatorial, Hilbert-space, charging, and
parameter-arithmetic engines into the full proof of Theorem 1 (Eq. 1):
  `W(p, d) <= 3 * d + 6000 * p^(9/10)` for all `p, d >= 1`,
and its consequence `alpha_{floor(c*d)} = Omega_c(d^(10/9))` for every fixed `c > 3`.

All external representation-theoretic / prior-manuscript inputs are isolated in the explicit,
narrow structure `AboveThreeInterface`:
1. `strictFixedRatio`: strict fixed-ratio bound below 2 (Theorem A of the cubic manuscript).
2. `oneOddPieri`: Pieri/branching decomposition of a maximal surviving block in the concrete
   signed one-odd model (the omitted-bank bound, content subtraction, pigeonhole, low-height
   tail finish, and charging induction proving Eq. (3) are executed unconditionally in Lean).
3. `oneOddLowHeightSpecies`: S (7) applied to one species on a low-height tail (`M + 3 * p_a^(2/3) * H^(1/3)`).
4. `regionSplit`: Schur-Weyl / Littlewood-Richardson column-cut embedding into the three-kind
   signed model, maximal entirely-odd singleton removal (bounded unconditionally by `(Q + U)^3`),
   count-based region splitting into X, Y, Z (whose exact slot supports are proved unconditionally
   in `Regions.lean` and commutation in `SignedModel.lean`), Section 1 Pfaffian realization on X
   (whose degree-cost reduction Eq. (2) is proved unconditionally in `Homogenize.lean` / `Pfaffian.lean`),
   one-odd realization on Y (solved unconditionally by `one_odd_cost_bound`), and S (11) on Z.
-/

noncomputable section
namespace SecantAboveThree
open Finset SecantDegree SecantThreshold
open scoped Classical

/-- State of the Section 2 signed one-odd reduction at `s` active slots with even height bound `H`. -/
structure OneOddState (H : ℕ) where
  s : ℕ
  D_odd : Fin 3 → ℕ
  H_ev : Fin 3 → ℕ
  hH : ∀ a : Fin 3, H_ev a ≤ H
  F : SForm (OneOddAlpha D_odd H_ev) (Fin s)
  diag : sDiag (oneOddIsOdd D_odd H_ev) univ F
  supp : OneOddSupport univ F
  ne : F ≠ 0
  /-- Column-length partitions (0-indexed, supported in `range K`) for the three odd bank types. -/
  K : ℕ
  cols : Fin 3 → ℕ → ℕ
  hcols_sum : ∀ a : Fin 3, ∑ i ∈ range K, cols a i ≤ s
  maxOdd : ℕ
  hmax_le : ∀ a : Fin 3, ∀ i ∈ range K, cols a i ≤ maxOdd
  hmax_attained : maxOdd = 0 ∨ ∃ a : Fin 3, ∃ i ∈ range K, cols a i = maxOdd

/-- One-odd Pieri branching interface: given a maximal surviving block `S` on `x : OneOddState H`,
the projected vector `ψ = sProject S x.F` decomposes into finitely many orthogonal tail-type
components `ν`, each removing horizontal strips `I ν a` from `x.cols a` with `L_a + J_a` acting
by at least `tailBoxes + headTailJM`, and each nonzero component yielding a child `OneOddState H`
of size `x.s - S.card` whose witnesses lift through `S`. -/
structure OneOddBranching (H : ℕ) (witness : OneOddState H → ℕ → Prop) where
  /-- Only states with the specified type decomposition may enter the recursion. -/
  valid : OneOddState H → Prop
  lowHeightTail : ∀ x : OneOddState H, valid x →
    (x.maxOdd : ℝ) ≤ (x.s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) →
    ∃ (p : Fin 3 → ℕ) (r : Fin 3 → ℕ),
      ∑ a : Fin 3, p a = x.s ∧
      (∀ a : Fin 3, (r a : ℝ) ≤ (x.maxOdd : ℝ) + 3 * (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) ∧
      witness x (∑ a : Fin 3, r a)
  pieriDecomp : ∀ (x : OneOddState H) (S : Finset (Fin x.s)),
    valid x → 1 ≤ S.card →
    sProject (oneOddIsOdd x.D_odd x.H_ev) S x.F ≠ 0 →
    (∀ j ∈ univ \ S, sProject (oneOddIsOdd x.D_odd x.H_ev) (insert j S) x.F = 0) →
    let R := univ \ S
    let ψ := sProject (oneOddIsOdd x.D_odd x.H_ev) S x.F
    ∃ (Ω : Finset ℕ) (e : ℕ → ℝ) (I : ℕ → Fin 3 → Finset ℕ) (child : ℕ → OneOddState H),
      (∀ ν ∈ Ω, 0 ≤ e ν) ∧
      (∑ ν ∈ Ω, e ν = energy ψ) ∧
      (∀ ν ∈ Ω, ∀ a : Fin 3, I ν a ⊆ range x.K) ∧
      (∀ ν ∈ Ω, ∀ a : Fin 3, ∀ i ∈ I ν a, 1 ≤ x.cols a i) ∧
      (∑ ν ∈ Ω, (∑ a : Fin 3, ((tailBoxes (range x.K) (I ν a) (x.cols a) : ℤ) +
          headTailJM (I ν a) (x.cols a) : ℝ)) * e ν ≤
        ∑ a : Fin 3, (pair ψ (L_op R a ψ) + pair ψ (J_op S R a ψ))) ∧
      (∀ ν ∈ Ω, 0 < e ν →
        valid (child ν) ∧ (child ν).s = x.s - S.card ∧
        (child ν).maxOdd ≤ x.maxOdd ∧
        ((child ν).maxOdd = x.maxOdd →
          ∃ a : Fin 3, ∃ j ∈ range x.K, x.cols a j - (if j ∈ I ν a then 1 else 0) = x.maxOdd) ∧
        (∀ r, witness (child ν) r → witness x (r + 1)))

/-- Section 2 Eq. (3) theorem: derived from `OneOddBranching` by combining our unconditional
`one_odd_three_bank_average`, `content_subtraction`, `exists_supported_tail_bound`,
`missed_tallest_column`, `low_height_tail_cost`, and `one_odd_charging_telescope`. -/
theorem one_odd_cost_bound {H : ℕ} (hH : 0 < H)
    {witness : OneOddState H → ℕ → Prop} (B : OneOddBranching H witness)
    (x : OneOddState H) (hx : B.valid x) {D : ℕ} (hD : x.maxOdd ≤ D) :
    ∃ r, witness x r ∧ (r : ℝ) ≤ (D : ℝ) + 16 * (x.s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  refine one_odd_charging_telescope H hH OneOddState.s OneOddState.maxOdd
    B.valid witness ?_ ?_ hx hD
  · -- Low-height tail finish via S (7) on each species + unconditional `low_height_tail_cost`.
    intro z hz hlow
    obtain ⟨p, r, hsum, hr, hwit⟩ := B.lowHeightTail z hz hlow
    refine ⟨∑ a : Fin 3, r a, hwit, ?_⟩
    have hsumR : ((∑ a : Fin 3, r a : ℕ) : ℝ) ≤
        3 * (z.maxOdd : ℝ) + 3 * ∑ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ a : Fin 3, (r a : ℝ)
          ≤ ∑ a : Fin 3, ((z.maxOdd : ℝ) + 3 * (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) :=
            sum_le_sum fun a _ => hr a
        _ = (∑ _a : Fin 3, (z.maxOdd : ℝ)) +
            ∑ a : Fin 3, 3 * ((p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [sum_add_distrib]
            congr 1; refine sum_congr rfl fun a _ => by ring
        _ = 3 * (z.maxOdd : ℝ) + 3 * ∑ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
            norm_num
    exact hsumR.trans (low_height_tail_cost hsum hlow)
  · -- Active step: select a largest surviving block `S`, apply unconditional omitted-bank average
    -- + content subtraction + pigeonhole + missed-tallest-column bound!
    intro z hz hgt
    have hz_pos : 0 < z.s := by
      by_contra h0
      have hs0 : z.s = 0 := by omega
      have hM0 : z.maxOdd = 0 := by
        rcases z.hmax_attained with h | ⟨a, i, hiK, heq⟩
        · exact h
        · have hle : z.cols a i ≤ ∑ j ∈ range z.K, z.cols a j :=
            single_le_sum (fun _ _ => Nat.zero_le _) hiK
          have hsum := z.hcols_sum a
          omega
      rw [hs0, hM0] at hgt
      simp at hgt
    -- Pick a largest surviving block S of z.F (100% unconditional finitary max!).
    let blocks := (univ : Finset (Fin z.s)).powerset.filter fun S =>
      sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F ≠ 0
    have h1block : ∃ j : Fin z.s, sProject (oneOddIsOdd z.D_odd z.H_ev) {j} z.F ≠ 0 := by
      refine ⟨⟨0, hz_pos⟩, ?_⟩
      -- A singleton projection on {j} is the identity since rows (Fin 3) {j} has only 1!
      have heq : sProject (oneOddIsOdd z.D_odd z.H_ev) ({⟨0, hz_pos⟩} : Finset (Fin z.s)) z.F = z.F := by
        apply sSym.sProject_eq
        intro p hp
        have hp1 : p = 1 := by
          funext a
          apply Equiv.ext
          intro t
          by_cases ht : t = ⟨0, hz_pos⟩
          · subst ht
            have hmem := (hp a).mem (mem_singleton_self _)
            exact mem_singleton.mp hmem
          · exact hp a t (by simp [ht])
        rw [hp1, sAct_one]
      rw [heq]
      exact z.ne
    obtain ⟨j₀, hj₀⟩ := h1block
    have hnon : blocks.Nonempty :=
      ⟨{j₀}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hj₀⟩⟩
    obtain ⟨S, hSmem, hSmax⟩ := exists_max_image blocks Finset.card hnon
    have hSne : sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F ≠ 0 := (mem_filter.mp hSmem).2
    have hScard1 : 1 ≤ S.card := by
      have hle := hSmax {j₀} (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hj₀⟩)
      simpa using hle
    have hSmaximal : ∀ j ∈ univ \ S, sProject (oneOddIsOdd z.D_odd z.H_ev) (insert j S) z.F = 0 := by
      intro j hj
      have hjnotS := (mem_sdiff.mp hj).2
      by_contra hne
      have hle := hSmax (insert j S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hne⟩)
      rw [card_insert_of_notMem hjnotS] at hle
      omega
    -- Apply our unconditional Section 2 omitted-bank average theorem!
    have havg3 := one_odd_three_bank_average z.hH hScard1 z.diag (subset_univ S) z.supp hSmaximal
    obtain ⟨Ω, e, I, child, he_nn, he_sum, hIsub, hIpos, hLJ_bd, hchild⟩ :=
      B.pieriDecomp z S hz hScard1 hSne hSmaximal
    -- Combine with our unconditional horizontal-strip content subtraction inequality!
    have hU_avg : ∑ ν ∈ Ω, (∑ a : Fin 3, (missedCols (range z.K) (I ν a) (z.cols a) : ℝ)) * e ν ≤
        ((9 / 2 : ℝ) * (S.card : ℝ) ^ 2 * (H : ℝ)) * ∑ ν ∈ Ω, e ν := by
      rw [he_sum]
      calc
        ∑ ν ∈ Ω, (∑ a : Fin 3, (missedCols (range z.K) (I ν a) (z.cols a) : ℝ)) * e ν
          ≤ ∑ ν ∈ Ω, (∑ a : Fin 3, ((tailBoxes (range z.K) (I ν a) (z.cols a) : ℤ) +
              headTailJM (I ν a) (z.cols a) : ℝ)) * e ν := by
            refine sum_le_sum fun ν hν => mul_le_mul_of_nonneg_right ?_ (he_nn ν hν)
            refine sum_le_sum fun a _ => ?_
            have hcs := content_subtraction (hIsub ν hν a) (z.cols a) (hIpos ν hν a)
            exact_mod_cast hcs
        _ ≤ ∑ a : Fin 3, (pair (sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F)
              (L_op (univ \ S) a (sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F)) +
            pair (sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F)
              (J_op S (univ \ S) a (sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F))) := hLJ_bd
        _ ≤ (9 / 2 : ℝ) * (S.card : ℝ) ^ 2 * (H : ℝ) * energy (sProject (oneOddIsOdd z.D_odd z.H_ev) S z.F) :=
            havg3
    -- Pigeonhole over orthogonal tail-type components!
    have he_pos : 0 < ∑ ν ∈ Ω, e ν := by rw [he_sum]; exact energy_pos hSne
    obtain ⟨ν, hνΩ, heν_pos, hU_bd⟩ := exists_supported_tail_bound Ω e
      (fun ν a => missedCols (range z.K) (I ν a) (z.cols a))
      ((9 / 2 : ℝ) * (S.card : ℝ) ^ 2 * (H : ℝ)) he_nn he_pos hU_avg
    obtain ⟨hcv, hcs, hcM, hstay, hlift⟩ := hchild ν hνΩ heν_pos
    refine ⟨S.card, child ν, by omega, by simpa using card_le_univ S, hcs, hcM, hcv, ?_, hlift⟩
    by_cases hdrop : (child ν).maxOdd < z.maxOdd
    · exact Or.inl hdrop
    · right
      have heqM : (child ν).maxOdd = z.maxOdd := by omega
      have hMpos : 0 < z.maxOdd := by
        by_contra h0
        have hm0 : z.maxOdd = 0 := by omega
        rw [hm0, Nat.cast_zero] at hgt
        exact hgt.not_ge (by positivity)
      obtain ⟨a, j, hjK, hjeq⟩ := hstay heqM
      have hmiss : z.maxOdd ≤ missedCols (range z.K) (I ν a) (z.cols a) :=
        missed_tallest_column (hIsub ν hνΩ a) (z.cols a) hMpos (z.hmax_le a) ⟨j, hjK, hjeq⟩
      have hmiss_sum : (z.maxOdd : ℝ) ≤ ∑ b : Fin 3, (missedCols (range z.K) (I ν b) (z.cols b) : ℝ) := by
        have h1 : (z.maxOdd : ℝ) ≤ (missedCols (range z.K) (I ν a) (z.cols a) : ℝ) := by
          exact_mod_cast hmiss
        have h2 : (missedCols (range z.K) (I ν a) (z.cols a) : ℝ) ≤
            ∑ b : Fin 3, (missedCols (range z.K) (I ν b) (z.cols b) : ℝ) :=
          single_le_sum (f := fun b => (missedCols (range z.K) (I ν b) (z.cols b) : ℝ))
            (fun b _ => Nat.cast_nonneg _) (mem_univ a)
        linarith
      exact hmiss_sum.trans hU_bd

/-- Complete narrow representation-theoretic interface for Section 3 (Main Theorem Eq. 1).
Every algebraic, combinatorial, Hilbert-space, charging, and parameter step is proved
unconditionally in `SecantAboveThree`; this structure isolates ONLY:
- `strictFixedRatio`: Theorem A of the cubic manuscript (`L < 2`),
- `regionDecomp`: Schur-Weyl / Littlewood-Richardson column-cut embedding at `(Q, U, H1, H2)`
  splitting a nonzero polarized form into entirely-odd singletons `E` (bounded unconditionally
  by `(Q + U)^3` via `entirely_odd_singleton_bound`) and Regions X, Y, Z (whose exact slot
  supports and projection commutation are proved unconditionally in `Regions.lean` and
  `SignedModel.lean`), together with:
  - on X: the compressed two-odd polynomial `g_X` and `TwoOddSpectralBridge` (Eq. (2) is
    then proved by `two_odd_pfaffian_cost_bound`),
  - on Y: a `OneOddState H2` with `OneOddBranching` (Eq. (3) is then proved by `one_odd_cost_bound`),
  - on Z: S (11) at height bound `H1 + H2` and degree `<= p`. -/
structure AboveThreeInterface where
  strictFixedRatio : StrictFixedRatioBound
  regionDecomp : ∀ {p d : ℕ}, 1 ≤ p → 1 ≤ d →
    ∀ D : Fin 3 → ℕ, (∀ a, D a ≤ d) → ∀ f : Form D (Fin p),
    Diag univ f → f ≠ 0 →
    let Q := Q_param p
    let U := U_param p
    let H1 := H1_param p
    let H2 := H2_param p
    -- 1. Entirely-odd singletons E witnessed via concrete signed model (gives |E| <= (Q + U)^3).
    ∃ (E : Finset (Fin p))
      (f_odd : SForm (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) (Fin p)),
      sDiag (fun _ => Sum.elim (fun _ => true) (fun _ => false)) E f_odd ∧
      (∀ x, f_odd x ≠ 0 → ∀ j ∈ E, ∀ a : Fin 3, (x a j).isLeft) ∧
      f_odd ≠ 0 ∧
    -- 2. Region X: two-odd polynomial of degree sX <= p with restricted Pfaffian generators <= 3Q
    --    and TwoOddSpectralBridge at height D_X = d + H1, plus span->witness lifting.
    ∃ (sX M_gen : ℕ) (G : Fin M_gen → MvPolynomial (TwoOddVar Q U) ℂ) (degG : Fin M_gen → ℕ)
      (gX : MvPolynomial (TwoOddVar Q U) ℂ) (witnessX : ℕ → Prop),
      (∀ i, (G i).IsHomogeneous (degG i)) ∧
      (∀ i, degG i ≤ 3 * Q) ∧
      gX.IsHomogeneous sX ∧
      (0 < sX → TwoOddSpectralBridge Q U (d + H1) sX (Set.range G) gX) ∧
      (sX = 0 → witnessX 0) ∧
      (∀ rX, gX ∈ ProdSpan (Set.range G ∪ Set.range (MvPolynomial.X : TwoOddVar Q U → MvPolynomial (TwoOddVar Q U) ℂ)) rX →
        witnessX rX) ∧
    -- 3. Region Y: concrete OneOddState H2 with sY <= p, maxOdd <= d, and OneOddBranching.
    ∃ (witnessY : OneOddState H2 → ℕ → Prop) (branchY : OneOddBranching H2 witnessY)
      (stY : OneOddState H2),
      branchY.valid stY ∧ stY.s ≤ p ∧ stY.maxOdd ≤ d ∧
    -- 4. Region Z: witness of size rZ <= 12 * (H1 + H2) + 3000 * p^(9/10) (S (11)).
    ∃ (rZ : ℕ),
      (rZ : ℝ) ≤ 12 * ((H1 : ℝ) + (H2 : ℝ)) + 3000 * (p : ℝ) ^ (9 / 10 : ℝ) ∧
    -- 5. Successive spectators combination: witnesses on E, X, Y, Z certify Survives f.
    (∀ rX rY, witnessX rX → witnessY stY rY → Survives f (E.card + rX + rY + rZ))

/-- Main Theorem (Equation 1): for all integers `p, d >= 1`,
`W(p, d) <= 3 * d + 6000 * p^(9/10)`. -/
theorem above_three_W_bound (I : AboveThreeInterface) {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    (SecantThreshold.W p d : ℝ) ≤ 3 * (d : ℝ) + 6000 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  let B : ℝ := 3 * (d : ℝ) + 6000 * (p : ℝ) ^ (9 / 10 : ℝ)
  have hBnn : 0 ≤ B := by unfold B; positivity
  refine le_trans ?_ (Nat.floor_le hBnn)
  apply Nat.cast_le.mpr
  apply SecantThreshold.W_le
  intro D hD f hf hne
  let Q := Q_param p
  let U := U_param p
  let H1 := H1_param p
  let H2 := H2_param p
  obtain ⟨E, f_odd, hE_diag, hE_supp, hE_ne,
    sX, M_gen, G, degG, gX, witnessX, hGhom, hGdeg, hgXhom, hBridge, hX0, hXspan,
    witnessY, B_Y, stY, hvY, hsY_le, hmaxY_le,
    rZ, hrZ_le, hcomb⟩ := I.regionDecomp hp hd D hD f hf hne
  -- Step 1: Unconditional entirely-odd singleton bound E.card <= (Q + U)^3!
  have hE_card : E.card ≤ (Q + U) ^ 3 :=
    entirely_odd_singleton_bound hE_diag hE_supp hE_ne
  -- Step 2: Unconditional Section 1 Eq. (2) cost bound on Region X!
  have hX_wit : ∃ rX, witnessX rX ∧
      rX ≤ 2 * (d + H1) + (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1) := by
    rcases Nat.eq_zero_or_pos sX with rfl | hsXpos
    · exact ⟨0, hX0 rfl, Nat.zero_le _⟩
    · have hQ1 : 1 ≤ Q := Q_pos hp
      have hDXpos : 0 < d + H1 := by omega
      have hmem := two_odd_pfaffian_cost_bound hQ1 hDXpos hsXpos hGhom hGdeg hgXhom
        I.strictFixedRatio (hBridge hsXpos)
      exact ⟨_, hXspan _ hmem, le_rfl⟩
  obtain ⟨rX, hwitX, hrX_le⟩ := hX_wit
  -- Step 3: Unconditional Section 2 Eq. (3) cost bound on Region Y!
  have hH2pos : 0 < H2 := H2_pos hp
  obtain ⟨rY, hwitY, hrY_le⟩ := one_odd_cost_bound hH2pos B_Y stY hvY hmaxY_le
  have hrY_p : (rY : ℝ) ≤ (d : ℝ) + 16 * (p : ℝ) ^ (2 / 3 : ℝ) * (H2 : ℝ) ^ (1 / 3 : ℝ) := by
    refine hrY_le.trans ?_
    have hsle : (stY.s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsY_le
    gcongr
  -- Step 4: Combine witnesses and bound total by `total_above_three_budget`!
  have hsurv := hcomb rX rY hwitX hwitY
  have htot_real : ((E.card + rX + rY + rZ : ℕ) : ℝ) ≤ B := by
    push_cast
    have hE_R : (E.card : ℝ) ≤ (((Q + U) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hE_card
    have hX_R : (rX : ℝ) ≤
        2 * ((d : ℝ) + (H1 : ℝ)) + (((3 * Q - 1) * (3 * w_param p ^ 2 + 1) : ℕ) : ℝ) := by
      have hcast : (rX : ℝ) ≤
          ((2 * (d + H1) + (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hrX_le
      simpa [w_param, Q, U, H1] using hcast
    have hbud := total_above_three_budget hp d
    change (((Q + U) ^ 3 : ℕ) : ℝ) +
      (2 * ((d : ℝ) + (H1 : ℝ)) + (((3 * Q - 1) * (3 * w_param p ^ 2 + 1) : ℕ) : ℝ)) +
      ((d : ℝ) + 16 * (p : ℝ) ^ (2 / 3 : ℝ) * (H2 : ℝ) ^ (1 / 3 : ℝ)) +
      (12 * ((H1 : ℝ) + (H2 : ℝ)) + 3000 * (p : ℝ) ^ (9 / 10 : ℝ)) ≤ B at hbud
    linarith
  have htot_nat : E.card + rX + rY + rZ ≤ ⌊B⌋₊ := Nat.le_floor htot_real
  obtain ⟨L, hL, hlen, hLne⟩ := hsurv
  exact ⟨L, hL, hlen.trans htot_nat, hLne⟩

/-- Explicit excluded degrees whenever `r > 3 * d`: all degrees `p` with
`1 <= p` and `p <= ((r - 3 * d) / 6000)^(10/9)` have no nonzero equation on `sigma_r`. -/
theorem above_three_no_equation (I : AboveThreeInterface)
    {d r p : ℕ} (hd : 1 ≤ d) (hr : 3 * d < r)
    (hp : (p : ℝ) ≤ (((r : ℝ) - 3 * (d : ℝ)) / 6000) ^ (10 / 9 : ℝ))
    (D : Fin 3 → ℕ) (hD : ∀ a, D a ≤ d) :
    SecantDegree.NoEquation D r p := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · exact SecantDegree.elementary D (Nat.zero_le r)
  · apply SecantThreshold.W_no_equation hD
    have hW := above_three_W_bound I hppos hd
    have hEx := excluded_degree_bound hr hp
    have hleR : (SecantThreshold.W p d : ℝ) ≤ (r : ℝ) := hW.trans hEx
    exact_mod_cast hleR

/-- Main Corollary: `alpha_{floor(c*d)} = Omega_c(d^(10/9))` for every fixed `c > 3`. -/
theorem above_three_omega_ten_ninths (I : AboveThreeInterface) {c : ℝ} (hc : 3 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ p : ℕ,
      (p : ℝ) ≤ δ * (d : ℝ) ^ (10 / 9 : ℝ) →
      ∀ D : Fin 3 → ℕ, (∀ a, D a ≤ d) →
      SecantDegree.NoEquation D ⌊c * (d : ℝ)⌋₊ p := by
  obtain ⟨δ, hδ, d₀, hbud⟩ := omega_ten_ninths_budget hc
  refine ⟨δ, hδ, max 1 d₀, fun d hd p hp D hD => ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · exact SecantDegree.elementary D (Nat.zero_le _)
  · apply SecantThreshold.W_no_equation hD
    have hW := above_three_W_bound I hppos (le_trans (le_max_left 1 d₀) hd)
    have hle := hbud d (le_trans (le_max_right 1 d₀) hd) p hp
    have hleR : (SecantThreshold.W p d : ℝ) ≤ (⌊c * (d : ℝ)⌋₊ : ℝ) := hW.trans hle
    exact_mod_cast hleR

end SecantAboveThree
