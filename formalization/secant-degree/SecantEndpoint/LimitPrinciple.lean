import SecantEndpoint.SmoothedPotential
import SecantEndpoint.Envelopes
import SecantThreshold.Residual
import SecantThreshold.Limit
import SecantDegree.TwoBank

/-!
# Section 5 growth bound, split-pair identity, bounded-block principle, and Theorem 1

Formalization of Sections 3, 4, and 5 of
`three-factor-secant-endpoint-and-compression-rank`:
- Unconditional Section 5.1 growth bound (Eq. 10: `s > a (1 + 2 H) + a^2 H`),
  bridging directly to `SecantDegree.two_bank_bounded`, and the no-odd-letter slot cap.
- Unconditional Section 5.4 exact split-pair combinatorial factor (Eq. 14) and
  operator-norm averaging inequality.
- Explicit, narrow, non-vacuous `BoundedBlockPrinciple` interface matching
  `SecantThreshold.SpectralDeFinettiLimit` discipline (Section 3, Eqs. 6 and 7).
- Unconditional deductions from `BoundedBlockPrinciple`:
  * Mass lower bound `2 <= m * N_a(B - 1)` and `m > 1 / (2 B)`.
  * Upper half of Theorem 2 (`limsup P_a(d) / d <= N_a / 2`).
  * Local assertion (Eq. 8) for both `C_lam` and `C'_lam`.
  * Telescoping via `Phi(n, p, sigma)` to `PriceEnvelope cLam` and
    `PriceEnvelope cPrimeLam`.
  * Full Theorem 1 (`EndpointEnvelope`, `StrongerEndpointEnvelope`, endpoint
    divergence, Eq. 2 linear lower bounds, and `Theta_c(d)` scaling).
-/

noncomputable section
namespace SecantEndpoint
open SecantDegree SecantThreshold Matrix Finset Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section GrowthBoundAndSplitPair

/-- Equation (10) (Section 5.1): if a nonzero diagonal invariant on `s` slots has all
three bank heights bounded by `H`, then a block of size `a + 1` survives whenever
`s > a (1 + 2 H) + a^2 H`. -/
theorem growth_bound_eq10 {d : Fin 3 → ℕ} {H a s : ℕ} (hd : ∀ i, d i ≤ H)
    {f : Form d (Fin s)} (hf : Diag Finset.univ f) (hne : f ≠ 0)
    (hs : a * (1 + 2 * H) + a ^ 2 * H < s) :
    ∃ S : Finset (Fin s), S.card = a + 1 ∧ project S f ≠ 0 := by
  obtain ⟨S, _, hcard, hproj⟩ :=
    two_bank_bounded (A := Finset.univ) 0 (fun i _ => hd i) (hd 0) hf hne a (by simpa using hs)
  exact ⟨S, hcard, hproj⟩

/-- Contrapositive of Eq. (10): absence of any surviving block of size `a + 1`
caps the number of slots at `a (1 + 2 H) + a^2 H`. -/
theorem no_block_slot_cap {d : Fin 3 → ℕ} {H a s : ℕ} (hd : ∀ i, d i ≤ H)
    {f : Form d (Fin s)} (hf : Diag Finset.univ f) (hne : f ≠ 0)
    (hkill : ∀ S : Finset (Fin s), S.card = a + 1 → project S f = 0) :
    s ≤ a * (1 + 2 * H) + a ^ 2 * H := by
  by_contra! hgt
  obtain ⟨S, hcard, hproj⟩ := growth_bound_eq10 hd hf hne hgt
  exact hproj (hkill S hcard)

/-- Section 5.1 consequence for slots carrying no odd letters: any active subset `A`
on which the restricted types have height at most `s + h` and no `B`-block survives
has size at most `(B - 1) (1 + 2 (s + h)) + (B - 1)^2 (s + h)`. -/
theorem no_odd_slot_bound {d : Fin 3 → ℕ} {s h B p : ℕ} (hB : 2 ≤ B)
    {A : Finset (Fin p)} (hd : ∀ i, d i ≤ s + h)
    {f : Form d (Fin p)} (hf : Diag A f) (hne : f ≠ 0)
    (hkill : ∀ S ⊆ A, S.card = B → project S f = 0) :
    A.card ≤ (B - 1) * (1 + 2 * (s + h)) + (B - 1) ^ 2 * (s + h) := by
  by_contra! hgt
  obtain ⟨S, hSA, hcard, hproj⟩ :=
    two_bank_bounded (A := A) 0 (fun i _ => hd i) (hd 0) hf hne (B - 1) hgt
  exact hproj (hkill S hSA (by omega))

/-- Exact combinatorial factor in the split-pair identity (Eq. 14). -/
def splitPairFactor (l : Fin 3 → ℕ) : ℝ :=
  (∏ a : Fin 3, ((l a).factorial : ℝ)) /
    (∏ a : Fin 3, ((∑ c ∈ Finset.univ.erase a, l c).factorial : ℝ))

/-- Exact identity relating `splitPairFactor` to the whole-pair permutation count
inside the residual mark permutation group (Section 5.4, Eq. 14). -/
theorem splitPairFactor_eq_card_ratio (l : Fin 3 → ℕ) :
    splitPairFactor l =
      (Nat.card (Set.range (movePairs (l := l))) : ℝ) / (Nat.card (MarkPerm l) : ℝ) := by
  obtain ⟨h1, h2⟩ := whole_pair_count l
  rw [h1, h2]
  unfold splitPairFactor
  push_cast
  rfl

/-- Finite-dimensional Hermitian inner product `dotVec v w = sum conj(v_i) * w_i`. -/
def dotVec {n : ℕ} (v w : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (v i) * w i

theorem dotVec_self_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ (dotVec v v).re := by
  unfold dotVec
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [h, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem dotVec_cauchy_schwarz {n : ℕ} (v w : Fin n → ℂ) :
    Complex.normSq (dotVec v w) ≤ (dotVec v v).re * (dotVec w w).re := by
  -- Lagrange identity: (sum |v_i|^2)(sum |w_i|^2) - |sum conj(v_i) w_i|^2 =
  -- (1/2) sum_{i,j} |v_i w_j - v_j w_i|^2 >= 0!
  have hreal : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hlag : (dotVec v v).re * (dotVec w w).re - Complex.normSq (dotVec v w) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (v i * w j - v j * w i) := by
    have hv : (dotVec v v).re = ∑ i : Fin n, Complex.normSq (v i) := by
      unfold dotVec; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => hreal (v i)
    have hw : (dotVec w w).re = ∑ i : Fin n, Complex.normSq (w i) := by
      unfold dotVec; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => hreal (w i)
    have hns : Complex.normSq (dotVec v w) =
        ∑ i : Fin n, ∑ j : Fin n, ((star (v i) * w i) * (v j * star (w j))).re := by
      have h1 : ((Complex.normSq (dotVec v w) : ℝ) : ℂ) = dotVec v w * star (dotVec v w) :=
        (Complex.mul_conj _).symm
      have h2 : dotVec v w * star (dotVec v w) =
          ∑ i : Fin n, ∑ j : Fin n, (star (v i) * w i) * (v j * star (w j)) := by
        unfold dotVec
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm, mul_assoc]
      have hre := congrArg Complex.re (h1.trans h2)
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
    have hexp : ∀ i j : Fin n, Complex.normSq (v i * w j - v j * w i) =
        Complex.normSq (v i) * Complex.normSq (w j) + Complex.normSq (v j) * Complex.normSq (w i) -
        ((star (v i) * w i) * (v j * star (w j))).re -
        ((star (v j) * w j) * (v i * star (w i))).re := by
      intro i j
      have hsub : ((Complex.normSq (v i * w j - v j * w i) : ℝ) : ℂ) =
          (v i * w j - v j * w i) * star (v i * w j - v j * w i) := (Complex.mul_conj _).symm
      have hre := congrArg Complex.re hsub
      rw [Complex.ofReal_re] at hre
      rw [hre]
      simp only [star_sub, star_mul, mul_sub, sub_mul, Complex.sub_re]
      have h1 : (v i * w j * (star (w j) * star (v i))).re =
          Complex.normSq (v i) * Complex.normSq (w j) := by
        have : v i * w j * (star (w j) * star (v i)) =
            ((Complex.normSq (v i) : ℝ) : ℂ) * ((Complex.normSq (w j) : ℝ) : ℂ) := by
          rw [← Complex.mul_conj, ← Complex.mul_conj]
          simp only [Complex.star_def]
          ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 : (v j * w i * (star (w i) * star (v j))).re =
          Complex.normSq (v j) * Complex.normSq (w i) := by
        have : v j * w i * (star (w i) * star (v j)) =
            ((Complex.normSq (v j) : ℝ) : ℂ) * ((Complex.normSq (w i) : ℝ) : ℂ) := by
          rw [← Complex.mul_conj, ← Complex.mul_conj]
          simp only [Complex.star_def]
          ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h3 : (v i * w j * (star (w i) * star (v j))).re =
          ((star (v j) * w j) * (v i * star (w i))).re := by congr 1; ring
      have h4 : (v j * w i * (star (w j) * star (v i))).re =
          ((star (v i) * w i) * (v j * star (w j))).re := by congr 1; ring
      linarith
    rw [hv, hw, hns]
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap1 : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (v i) * Complex.normSq (w j) =
        (∑ i : Fin n, Complex.normSq (v i)) * (∑ j : Fin n, Complex.normSq (w j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hswap2 : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (v j) * Complex.normSq (w i) =
        (∑ i : Fin n, Complex.normSq (v i)) * (∑ j : Fin n, Complex.normSq (w j)) := by
      rw [Finset.sum_comm]; exact hswap1
    have hswap3 : ∑ i : Fin n, ∑ j : Fin n, ((star (v j) * w j) * (v i * star (w i))).re =
        ∑ i : Fin n, ∑ j : Fin n, ((star (v i) * w i) * (v j * star (w j))).re :=
      Finset.sum_comm
    linarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (v i * w j - v j * w i) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _)
  linarith

theorem dotVec_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    dotVec (M *ᵥ v) w = dotVec v (Mᴴ *ᵥ w) := by
  unfold dotVec
  simp only [mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum,
    conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Section 5.4 split-pair operator inequality: if `A` is Hermitian with `A v = -v`,
then `|<v, U u>|^2 <= ||v||^2 <u, U^* A^2 U u>`. -/
theorem split_pair_operator_bound {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᴴ = A) (v u : Fin n → ℂ) (hv : A *ᵥ v = -v) :
    Complex.normSq (dotVec v (U *ᵥ u)) ≤
      (dotVec v v).re * (dotVec u ((Uᴴ * (A * A) * U) *ᵥ u)).re := by
  have heq1 : dotVec v (U *ᵥ u) = -dotVec (A *ᵥ v) (U *ᵥ u) := by
    rw [hv]
    unfold dotVec
    simp [Finset.sum_neg_distrib]
  have heq2 : dotVec (A *ᵥ v) (U *ᵥ u) = dotVec v ((A * U) *ᵥ u) := by
    rw [dotVec_conjTranspose, hA, mulVec_mulVec]
  have hns : Complex.normSq (dotVec v (U *ᵥ u)) = Complex.normSq (dotVec v ((A * U) *ᵥ u)) := by
    rw [heq1, heq2, Complex.normSq_neg]
  rw [hns]
  have hcs := dotVec_cauchy_schwarz v ((A * U) *ᵥ u)
  have hquad : dotVec ((A * U) *ᵥ u) ((A * U) *ᵥ u) = dotVec u ((Uᴴ * (A * A) * U) *ᵥ u) := by
    rw [dotVec_conjTranspose, conjTranspose_mul, hA, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rwa [hquad] at hcs

/-- Section 5.4 quantitative averaging step: for an average `A = (1/L) sum S_j` of `L`
unitary involutions (`S_jᴴ = S_j`, `S_j^2 = 1`) with `A v = -v` and uniform off-diagonal
bound `|Re <u, U^* S_j S_k U u>| <= B * ||u||^2`, we get
`|<v, U u>|^2 <= ||v||^2 ||u||^2 (1/L + B)`. -/
theorem split_pair_averaging_bound {n L : ℕ} (hL : 0 < L)
    (S : Fin L → Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hSh : ∀ j, (S j)ᴴ = S j) (hS2 : ∀ j, S j * S j = 1)
    (hU : Uᴴ * U = 1) (v u : Fin n → ℂ)
    (hv : ((L : ℂ)⁻¹ • ∑ j : Fin L, S j) *ᵥ v = -v)
    {B : ℝ} (hB : 0 ≤ B)
    (hoff : ∀ j k : Fin L, j ≠ k →
      (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re ≤ B * (dotVec u u).re) :
    Complex.normSq (dotVec v (U *ᵥ u)) ≤
      (dotVec v v).re * (dotVec u u).re * ((L : ℝ)⁻¹ + B) := by
  let A : Matrix (Fin n) (Fin n) ℂ := (L : ℂ)⁻¹ • ∑ j : Fin L, S j
  have hAh : Aᴴ = A := by
    unfold A
    rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hSh j
  have hbase := split_pair_operator_bound A U hAh v u hv
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hAA : A * A = ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) • ∑ j : Fin L, ∑ k : Fin L, S j * S k := by
    unfold A
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Matrix.mul_sum _ _ _
  have hquad_re : (dotVec u ((Uᴴ * (A * A) * U) *ᵥ u)).re =
      ((L : ℝ)⁻¹ * (L : ℝ)⁻¹) * ∑ j : Fin L, ∑ k : Fin L,
        (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re := by
    rw [hAA, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec]
    have hsm : dotVec u (((L : ℂ)⁻¹ * (L : ℂ)⁻¹) • ((Uᴴ * (∑ j : Fin L, ∑ k : Fin L, S j * S k) * U) *ᵥ u)) =
        ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) * dotVec u ((Uᴴ * (∑ j : Fin L, ∑ k : Fin L, S j * S k) * U) *ᵥ u) := by
      unfold dotVec
      rw [Finset.mul_sum (s := Finset.univ) (f := fun i => star (u i) *
        ((Uᴴ * (∑ j : Fin L, ∑ k : Fin L, S j * S k) * U) *ᵥ u) i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsm]
    have hcast : ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) = (((L : ℝ)⁻¹ * (L : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    have hdot_sum : ∀ {α : Type} (s : Finset α) (f : α → Fin n → ℂ),
        dotVec u (∑ a ∈ s, f a) = ∑ a ∈ s, dotVec u (f a) := by
      intro α s f
      unfold dotVec
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdot_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, sum_mulVec, hdot_sum, Complex.re_sum]
  have hsum_bound : ∑ j : Fin L, ∑ k : Fin L, (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re ≤
      ((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B) * (dotVec u u).re := by
    have hinner : ∀ j : Fin L, ∑ k : Fin L, (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re ≤
        (1 + ((L : ℝ) - 1) * B) * (dotVec u u).re := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hdiag : (dotVec u ((Uᴴ * (S j * S j) * U) *ᵥ u)).re = (dotVec u u).re := by
        rw [hS2 j, Matrix.mul_one, hU, one_mulVec]
      rw [hdiag]
      have hoff_sum : ∑ k ∈ Finset.univ.erase j, (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re ≤
          ∑ _k ∈ Finset.univ.erase j, B * (dotVec u u).re :=
        Finset.sum_le_sum fun k hk => hoff j k (Finset.mem_erase.mp hk).1.symm
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hL, Nat.cast_one] at hoff_sum
      linarith
    calc ∑ j : Fin L, ∑ k : Fin L, (dotVec u ((Uᴴ * (S j * S k) * U) *ᵥ u)).re
        ≤ ∑ _j : Fin L, (1 + ((L : ℝ) - 1) * B) * (dotVec u u).re :=
          Finset.sum_le_sum fun j _ => hinner j
      _ = ((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B) * (dotVec u u).re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hquad_le : (dotVec u ((Uᴴ * (A * A) * U) *ᵥ u)).re ≤
      (dotVec u u).re * ((L : ℝ)⁻¹ + B) := by
    rw [hquad_re]
    have h1 := mul_le_mul_of_nonneg_left hsum_bound (by positivity : (0 : ℝ) ≤ (L : ℝ)⁻¹ * (L : ℝ)⁻¹)
    have h2 : (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B) * (dotVec u u).re) ≤
        (dotVec u u).re * ((L : ℝ)⁻¹ + B) := by
      have hu0 := dotVec_self_nonneg u
      have hid : (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * ((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B) =
          (L : ℝ)⁻¹ + B - (L : ℝ)⁻¹ * B := by
        field_simp [hLpos.ne']; ring
      have hsub : (L : ℝ)⁻¹ + B - (L : ℝ)⁻¹ * B ≤ (L : ℝ)⁻¹ + B := by
        have : 0 ≤ (L : ℝ)⁻¹ * B := mul_nonneg (by positivity) hB
        linarith
      calc (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B) * (dotVec u u).re)
          = ((L : ℝ)⁻¹ * (L : ℝ)⁻¹ * ((L : ℝ) + (L : ℝ) * ((L : ℝ) - 1) * B)) * (dotVec u u).re := by ring
        _ ≤ ((L : ℝ)⁻¹ + B) * (dotVec u u).re := by rw [hid]; exact mul_le_mul_of_nonneg_right hsub hu0
        _ = (dotVec u u).re * ((L : ℝ)⁻¹ + B) := by ring
    exact h1.trans h2
  have hv0 := dotVec_self_nonneg v
  calc Complex.normSq (dotVec v (U *ᵥ u))
      ≤ (dotVec v v).re * (dotVec u ((Uᴴ * (A * A) * U) *ᵥ u)).re := hbase
    _ ≤ (dotVec v v).re * ((dotVec u u).re * ((L : ℝ)⁻¹ + B)) :=
        mul_le_mul_of_nonneg_left hquad_le hv0
    _ = (dotVec v v).re * (dotVec u u).re * ((L : ℝ)⁻¹ + B) := by ring

end GrowthBoundAndSplitPair

section BoundedBlockInterface

/-- Finite three-set skew matrix tuple at cutoff `L`, carrying ordinary coordinates `Head L`
and optional auxiliary coordinates `Aux`. -/
structure CutoffTuple (B L : ℕ) where
  Aux : Type
  [finAux : Fintype Aux]
  [decAux : DecidableEq Aux]
  E : Type
  [finE : Fintype E]
  auxBank : Aux → Fin 3
  S : E → Matrix (Head L ⊕ Aux) (Head L ⊕ Aux) ℂ
  threeSet : ThreeSetSkew (B - 1)
    (Sum.elim (fun i : Head L => i.val.1) auxBank) (spanSpace S)

attribute [instance] CutoffTuple.finAux CutoffTuple.decAux CutoffTuple.finE

/-- Representation-theoretic and quantum de Finetti limiting interface from Section 3
(Eqs. 6 and 7). Matches the discipline of `SecantThreshold.SpectralDeFinettiLimit`:
no premise here assumes any bound on `W`, `C_lam`, `C'_lam`, `Phi`, or secant degrees. -/
structure BoundedBlockPrinciple where
  valid : State → Prop
  select : ∀ {p : ℕ} (D : Fin 3 → ℕ) (f : Form D (Fin p)), Diag Finset.univ f → f ≠ 0 →
    ∃ u : State, valid u ∧ u.p = p ∧ (∀ a, u.n (a, 0) ≤ D a) ∧
      (∀ r, Survives u.f r → Survives f r) ∧
      (∀ B : ℕ, (∀ S : Finset (Fin p), S.card = B → project S f = 0) →
        ∀ S : Finset (Fin u.p), S.card = B → project S u.f = 0)
  branch : ∀ u : State, valid u → ∀ S : Finset (Fin u.p), S.Nonempty → project S u.f ≠ 0 →
    ∃ v : State, u.Tail S v ∧ valid v
  boundedBlock : ∀ (u : ℕ → State), (∀ j, valid (u j)) →
    Tendsto (fun j => (u j).p) atTop atTop →
    ∀ (B : ℕ), 2 ≤ B →
    (∀ j (S : Finset (Fin (u j).p)), S.card = B → project S (u j).f = 0) →
    ∀ α : Letter → ℝ, (∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) →
    ∃ (φ : ℕ → ℕ) (T : ∀ L : ℕ, CutoffTuple B L),
      StrictMono φ ∧
      let m : ℝ := max (α (0, 0)) (max (α (1, 0)) (α (2, 0)))
      -- Eq. (6): uniform density cap m*I, diagonal convergence to alpha_i, trace -> 2.
      (∀ L, density (T L).S ≤ (m : ℂ) • (1 : Matrix (Head L ⊕ (T L).Aux) (Head L ⊕ (T L).Aux) ℂ)) ∧
      (∀ i : Letter, Tendsto (fun L => if h : i ∈ headSet L then
        ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0) atTop (𝓝 (α i))) ∧
      Tendsto (fun L => ((density (T L).S).trace).re) atTop (𝓝 2) ∧
      -- Eq. (7): every nonzero principal Pfaffian of size 2b yields surviving b-blocks
      -- with horizontal strip weight tending to the Pfaffian coordinate weight.
      (∀ (g : ℝ → ℝ), Continuous g → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ x → g x = 0) →
        let wOrd : Letter → ℝ := fun i => g (-α i)
        ∀ (L b : ℕ) (z : (T L).E → ℂ) (J : Finset (Head L ⊕ (T L).Aux)),
          (principal (pencil (T L).S z) J).det ≠ 0 → J.card = 2 * b → 1 ≤ b →
          ∀ δ : ℝ, 0 < δ →
            ∀ᶠ j in atTop, ∃ (S : Finset (Fin (u (φ j)).p)) (v : State),
              (u (φ j)).Tail S v ∧ valid v ∧ S.card = b ∧
              |(∑ i ∈ headSet L, wOrd i * (((u (φ j)).n i : ℝ) - (v.n i : ℝ))) -
                ∑ x ∈ J, Sum.elim (fun i : Head L => wOrd i.val) (fun _ => (0 : ℝ)) x| < δ)

end BoundedBlockInterface

section DeductionsFromBoundedBlock

variable (H : BoundedBlockPrinciple)

/-- Helper: limit profiles inherit nonnegativity, bankwise antitonicity, and mass `<= 1` per bank. -/
private theorem limit_profile_props {u : ℕ → State}
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : Letter → ℝ} (hlim : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) :
    (∀ i, 0 ≤ α i) ∧
    (∀ a : Fin 3, Antitone (fun k => α (a, k))) ∧
    (∀ a : Fin 3, ∀ L : ℕ, ∑ k ∈ Finset.range L, α (a, k) ≤ 1) ∧
    (∀ i, α i ≤ max (α (0, 0)) (max (α (1, 0)) (α (2, 0)))) := by
  have hnn : ∀ i, 0 ≤ α i := fun i =>
    ge_of_tendsto (hlim i) (Eventually.of_forall fun j => ((u j).profile_mem i).1)
  have hanti : ∀ a : Fin 3, Antitone (fun k => α (a, k)) := by
    intro a k₁ k₂ hk
    refine le_of_tendsto_of_tendsto (hlim (a, k₂)) (hlim (a, k₁)) ?_
    filter_upwards with j
    unfold State.profile
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((u j).sorted a hk)) (Nat.cast_nonneg _)
  have hmass : ∀ a : Fin 3, ∀ L : ℕ, ∑ k ∈ Finset.range L, α (a, k) ≤ 1 := by
    intro a L
    apply le_of_tendsto (tendsto_finsetSum (Finset.range L) fun k _ => hlim (a, k))
    filter_upwards [hp.eventually (eventually_ge_atTop L),
      hp.eventually (eventually_gt_atTop 0)] with j hjL hj0
    simp only [State.profile, ← Finset.sum_div]
    rw [div_le_one (by exact_mod_cast hj0)]
    have hsub : ∑ k ∈ Finset.range L, ((u j).n (a, k) : ℝ) ≤
        ∑ k ∈ Finset.range (u j).p, ((u j).n (a, k) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjL) fun _ _ _ => Nat.cast_nonneg _
    have heq : ∑ k ∈ Finset.range (u j).p, ((u j).n (a, k) : ℝ) = (u j).p := by
      exact_mod_cast (u j).total a
    exact hsub.trans_eq heq
  have hmax : ∀ i : Letter, α i ≤ max (α (0, 0)) (max (α (1, 0)) (α (2, 0))) := by
    rintro ⟨a, k⟩
    have h1 : α (a, k) ≤ α (a, 0) := hanti a (Nat.zero_le k)
    fin_cases a
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨hnn, hanti, hmass, hmax⟩

/-- From Eq. (6) and the Gram-trace compression-rank bound (Eq. 4a):
`2 <= m * N_a(B - 1)` and hence `1 / (2 B) < m`. -/
theorem boundedBlock_mass_lower {B : ℕ} (hB : 2 ≤ B) {α : Letter → ℝ}
    (T : ∀ L : ℕ, CutoffTuple B L)
    (hcap : ∀ L, density (T L).S ≤
      ((max (α (0, 0)) (max (α (1, 0)) (α (2, 0))) : ℝ) : ℂ) •
        (1 : Matrix (Head L ⊕ (T L).Aux) (Head L ⊕ (T L).Aux) ℂ))
    (htr : Tendsto (fun L => ((density (T L).S).trace).re) atTop (𝓝 2)) :
    let m := max (α (0, 0)) (max (α (1, 0)) (α (2, 0)))
    (2 : ℝ) ≤ m * (Na (B - 1) : ℝ) ∧ 1 / (2 * (B : ℝ)) < m := by
  intro m
  have hL_le : ∀ L : ℕ, ((density (T L).S).trace).re ≤ m * (Na (B - 1) : ℝ) := by
    intro L
    have hskew : ∀ e : (T L).E, ((T L).S e)ᵀ = -(T L).S e := fun e =>
      (T L).threeSet.1 ((T L).S e) (Submodule.subset_span ⟨e, rfl⟩)
    have hr := skew_dual_cap (T L).S m hskew (hcap L)
    have hgt := gram_trace_le_compressionRank (T L).S m (hcap L) hr
    have hNa : compressionRank (spanSpace (T L).S) ≤ Na (B - 1) :=
      compressionRank_le_Na (T L).threeSet
    have hm_nn : 0 ≤ m := by
      have h0 : 0 ≤ ((density (T L).S).trace).re := by
        unfold density
        rw [trace_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun e _ => ?_
        have hpsd := (posSemidef_self_mul_conjTranspose ((T L).S e)).trace_nonneg
        exact (Complex.nonneg_iff.mp hpsd).1
      by_contra! hneg
      have hcr_nn : (0 : ℝ) ≤ compressionRank (spanSpace (T L).S) := Nat.cast_nonneg _
      have : ((density (T L).S).trace).re ≤ 0 := hgt.trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hcr_nn)
      -- Wait: if m < 0 then trace <= 0 for ALL L, contradicting trace -> 2!
      -- Prove m >= 0 directly from htr instead!
      have hev : ∃ L₀, (1 : ℝ) < ((density (T L₀).S).trace).re :=
        (htr.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))).exists
      obtain ⟨L₀, hL₀⟩ := hev
      have hskew₀ : ∀ e : (T L₀).E, ((T L₀).S e)ᵀ = -(T L₀).S e := fun e =>
        (T L₀).threeSet.1 ((T L₀).S e) (Submodule.subset_span ⟨e, rfl⟩)
      have hgt₀ := gram_trace_le_compressionRank (T L₀).S m (hcap L₀)
        (skew_dual_cap (T L₀).S m hskew₀ (hcap L₀))
      have : ((density (T L₀).S).trace).re ≤ 0 :=
        hgt₀.trans (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _))
      linarith
    exact hgt.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNa) hm_nn)
  have h2le : (2 : ℝ) ≤ m * (Na (B - 1) : ℝ) :=
    le_of_tendsto htr (Eventually.of_forall hL_le)
  have hNa_ub : Na (B - 1) ≤ 4 * (B - 1) - 1 := Na_le_four_mul_sub_one (by omega)
  have hNa_lt : (Na (B - 1) : ℝ) < 4 * (B : ℝ) := by
    have : Na (B - 1) < 4 * B := by omega
    exact_mod_cast this
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hm_pos : 0 < m := by
    by_contra! hm0
    have : m * (Na (B - 1) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (Nat.cast_nonneg _)
    linarith
  have hm_gt : 1 / (2 * (B : ℝ)) < m := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : m * (Na (B - 1) : ℝ) < m * (4 * (B : ℝ)) :=
      mul_lt_mul_of_pos_left hNa_lt hm_pos
    linarith
  exact ⟨h2le, hm_gt⟩

/-- Maximum degree `P_a(d)` of a nonzero polarized form in balanced dimension `d`
killed by every pure block of size `a + 1` (directional budget `a`). -/
def Pa (a d : ℕ) : ℕ :=
  Nat.findGreatest (fun p => ∃ f : Form (cube d) (Fin p),
    Diag Finset.univ f ∧ f ≠ 0 ∧ Killed (a + 1) f) (a * (1 + 2 * d) + a ^ 2 * d)

theorem Pa_le_of_killed {a d p : ℕ} {f : Form (cube d) (Fin p)}
    (hf : Diag Finset.univ f) (hne : f ≠ 0) (hk : Killed (a + 1) f) :
    p ≤ Pa a d :=
  Nat.le_findGreatest (pure_budget (fun _ => le_rfl) hf hne hk).2 ⟨f, hf, hne, hk⟩

theorem Pa_spec (a d : ℕ) :
    ∃ f : Form (cube d) (Fin (Pa a d)), Diag Finset.univ f ∧ f ≠ 0 ∧ Killed (a + 1) f := by
  apply Nat.findGreatest_spec (P := fun p => ∃ f : Form (cube d) (Fin p),
    Diag Finset.univ f ∧ f ≠ 0 ∧ Killed (a + 1) f) (Nat.zero_le _)
  refine ⟨fun _ => 1, fun _ _ _ => rfl, ?_, fun S hS _ _ => ?_⟩
  · intro h
    have h0 := congrFun h (fun _ j => Fin.elim0 j)
    simp at h0
  · exfalso
    have hle := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    omega

include H in
/-- Upper half of Theorem 2 (Eq. 3): `limsup_{d -> infty} P_a(d) / d <= N_a / 2`. -/
theorem Pa_limsup_le (a : ℕ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (Pa a d : ℝ) ≤ ((Na a : ℝ) / 2 + ε) * d := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  choose d hd_ge hd_bad using frequently_atTop.mp hnot
  have hd_gt (k : ℕ) := not_le.mp (hd_bad k)
  have select_state (k : ℕ) : ∃ u : State, H.valid u ∧ u.p = Pa a (d k) ∧
      (∀ c, u.n (c, 0) ≤ d k) ∧
      (∀ S : Finset (Fin u.p), S.card = a + 1 → project S u.f = 0) := by
    obtain ⟨f, hf, hne, hkill⟩ := Pa_spec a (d k)
    obtain ⟨u, hvu, hup, hun, _, hukill⟩ := H.select (cube (d k)) f hf hne
    exact ⟨u, hvu, hup, hun, hukill (a + 1) (fun S hS => killed_project hkill S hS)⟩
  choose u hv_u hp_u hn_u hkill_u using select_state
  have hcomp := isCompact_univ_pi (fun _ : Letter => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨α, _, ψ, hψ, hlim_pi⟩ := hcomp.tendsto_subseq
    (x := fun k => (u k).profile) (fun k i _ => (u k).profile_mem i)
  let u' := u ∘ ψ
  have hlim : ∀ i, Tendsto (fun k => (u' k).profile i) atTop (𝓝 (α i)) :=
    tendsto_pi_nhds.mp hlim_pi
  have hptop : Tendsto (fun k => (u' k).p) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hcoeff_pos : (0 : ℝ) < (Na a : ℝ) / 2 + ε := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / ((Na a : ℝ) / 2 + ε))
    refine ⟨K, fun k hk => ?_⟩
    have hdk : K ≤ d (ψ k) := hk.trans ((hψ.id_le k).trans (hd_ge (ψ k)))
    have hgt := hd_gt (ψ k)
    have h1 : (M : ℝ) < ((Na a : ℝ) / 2 + ε) * d (ψ k) := by
      have h2 : (M : ℝ) / ((Na a : ℝ) / 2 + ε) < (d (ψ k) : ℝ) :=
        hK.trans_le (by exact_mod_cast hdk)
      rwa [div_lt_iff₀ hcoeff_pos, mul_comm] at h2
    have h3 : (M : ℝ) < ((u' k).p : ℝ) := by
      change (M : ℝ) < ((u (ψ k)).p : ℝ)
      rw [hp_u (ψ k)]
      linarith
    exact_mod_cast h3.le
  obtain ⟨φ, T, _, hcap, _, htr, _⟩ := H.boundedBlock u' (fun k => hv_u (ψ k)) hptop
    (a + 1) (by omega) (fun k => hkill_u (ψ k)) α hlim
  have hmass := (boundedBlock_mass_lower (by omega : 2 ≤ a + 1) T hcap htr).1
  rw [Nat.add_sub_cancel] at hmass
  -- Meanwhile m = max_c α(c, 0) <= 1 / (Na a / 2 + ε), contradiction!
  have hm_ub : max (α (0, 0)) (max (α (1, 0)) (α (2, 0))) ≤ 1 / ((Na a : ℝ) / 2 + ε) := by
    have hbank (c : Fin 3) : α (c, 0) ≤ 1 / ((Na a : ℝ) / 2 + ε) := by
      apply le_of_tendsto (hlim (c, 0))
      filter_upwards [hptop.eventually (eventually_gt_atTop 0)] with k hk0
      unfold State.profile
      have h1 : ((u' k).n (c, 0) : ℝ) ≤ (d (ψ k) : ℝ) := by exact_mod_cast hn_u (ψ k) c
      have h2 := hd_gt (ψ k)
      have h3 : ((Na a : ℝ) / 2 + ε) * d (ψ k) < ((u' k).p : ℝ) := by
        change _ < ((u (ψ k)).p : ℝ); rw [hp_u]; exact h2
      have hpos : (0 : ℝ) < (u' k).p := by exact_mod_cast hk0
      have hcoeff : (0 : ℝ) < (Na a : ℝ) / 2 + ε := by positivity
      rw [div_le_div_iff₀ hpos hcoeff]
      nlinarith
    exact max_le (hbank 0) (max_le (hbank 1) (hbank 2))
  have hcoeff : (0 : ℝ) < (Na a : ℝ) / 2 + ε := by positivity
  have hprod : max (α (0, 0)) (max (α (1, 0)) (α (2, 0))) * (Na a : ℝ) ≤
      (Na a : ℝ) / ((Na a : ℝ) / 2 + ε) := by
    calc _ ≤ (1 / ((Na a : ℝ) / 2 + ε)) * (Na a : ℝ) :=
          mul_le_mul_of_nonneg_right hm_ub (Nat.cast_nonneg _)
      _ = (Na a : ℝ) / ((Na a : ℝ) / 2 + ε) := by ring
  have hlt2 : (Na a : ℝ) / ((Na a : ℝ) / 2 + ε) < 2 := by
    rw [div_lt_iff₀ hcoeff]
    linarith
  linarith

/-- Retained-coordinate smoothed potential `Phi_N(u, sigma)` on the first `N` columns per bank. -/
def statePhi (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (u : State) : ℝ :=
  haveI : Nonempty (Head N) := ⟨⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩⟩⟩
  Phi (fun i : Head N => (u.n i.val : ℝ)) (u.p : ℝ) σ

set_option maxHeartbeats 800000 in
/-- Local assertion (Eq. 8, Section 4) for both `C_lam` (when `useStrong = false`)
and `C'_lam` (when `useStrong = true`). -/
theorem local_assertion {lam σ ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (useStrong : Bool)
    (B : ℕ) (hB : 2 ≤ B)
    (hB_price : (if useStrong then cPrimeLam lam else cLam lam) < lam * (B : ℝ))
    (hσ_pos : 0 < σ) (hσ_small : σ < 1 / (100 * (B : ℝ) ^ 2)) :
    let N := 8 * B
    have hN : 1 ≤ N := by omega
    let C := if useStrong then cPrimeLam lam else cLam lam
    ∃ p₀ : ℕ, ∀ u : State, H.valid u → p₀ ≤ u.p →
      ∃ (S : Finset (Fin u.p)) (v : State), u.Tail S v ∧ H.valid v ∧
        C - ε ≤ statePhi N hN σ u - statePhi N hN σ v + lam * (S.card : ℝ) := by
  intro N hN C
  have : Nonempty (Head N) := ⟨⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩⟩⟩
  by_contra! hbad
  choose u hv hp hno using hbad
  have hcomp := isCompact_univ_pi (fun _ : Letter => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨α, _, ψ, hψ, hlim_pi⟩ := hcomp.tendsto_subseq
    (x := fun j => (u j).profile) (fun j i _ => (u j).profile_mem i)
  let u' := u ∘ ψ
  have hvalid : ∀ j, H.valid (u' j) := fun j => hv (ψ j)
  have hptop : Tendsto (fun j => (u' j).p) atTop atTop :=
    tendsto_atTop_mono (fun j => hp (ψ j)) hψ.tendsto_atTop
  have hlim : ∀ i, Tendsto (fun j => (u' j).profile i) atTop (𝓝 (α i)) :=
    tendsto_pi_nhds.mp hlim_pi
  -- No block of size B survives along u', by monotonicity of Phi and lam * B > C!
  have hnoB : ∀ j (S : Finset (Fin (u' j).p)), S.card = B → project S (u' j).f = 0 := by
    intro j S hScard
    by_contra hne
    obtain ⟨v, hv_tail, hv_val⟩ := H.branch (u' j) (hvalid j) S
      (Finset.card_pos.mp (by omega)) hne
    have hmono : statePhi N hN σ v ≤ statePhi N hN σ (u' j) := by
      unfold statePhi
      exact Phi_mono (fun i => Nat.cast_le.mpr (hv_tail.2.2.2.1 i.val).1)
        (Nat.cast_nonneg _) (by exact_mod_cast (show v.p ≤ (u' j).p by have := hv_tail.2.2.1; omega)) hσ_pos
    have hlt := hno (ψ j) S v hv_tail hv_val
    rw [hScard] at hlt
    change C < _ at hB_price
    change statePhi N hN σ (u' j) - _ + _ < _ at hlt
    linarith only [hlt, hmono, hB_price, hε]
  obtain ⟨φ, T, hφ_mono, hcap, hdiag, htr, htrans⟩ :=
    H.boundedBlock u' hvalid hptop B hB hnoB α hlim
  obtain ⟨hα_nn, hα_anti, hα_mass, hα_max⟩ := limit_profile_props hptop hlim
  set m := max (α (0, 0)) (max (α (1, 0)) (α (2, 0)))
  have hm_gt : 1 / (2 * (B : ℝ)) < m :=
    (boundedBlock_mass_lower hB T hcap htr).2
  -- Restrict α to Head N; its max equals m.
  let xN : Head N → ℝ := fun i => α i.val
  have hxN_max : Finset.univ.sup' Finset.univ_nonempty xN = m := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => hα_max i.val
    · have hmem (a : Fin 3) : (a, 0) ∈ headSet N :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩
      have ha (a : Fin 3) : α (a, 0) ≤ Finset.univ.sup' Finset.univ_nonempty xN :=
        Finset.le_sup' xN (Finset.mem_univ ⟨(a, 0), hmem a⟩)
      exact max_le (ha 0) (max_le (ha 1) (ha 2))
  set t := threshold xN σ
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have ht_ge : m - σ ≤ t := by
    have := (threshold_bounds xN hσ_pos).1
    rwa [hxN_max] at this
  have ht_gt : 1 / (4 * (B : ℝ)) < t := by
    have h1 : σ < 1 / (4 * (B : ℝ)) := by
      refine hσ_small.trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 / (2 * (B : ℝ)) - 1 / (4 * (B : ℝ)) = 1 / (4 * (B : ℝ)) := by
      field_simp [hBpos.ne']; ring
    linarith
  have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
  -- Outside headSet N, every α i <= 1 / (N + 1) < t!
  have hout : ∀ i : Letter, i ∉ headSet N → α i < t := by
    intro ⟨a, k⟩ hnot
    have hkN : N ≤ k := by
      simp only [headSet, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
        not_lt] at hnot
      exact hnot
    have hsum := hα_mass a (N + 1)
    have hlow : ((N + 1 : ℕ) : ℝ) * α (a, k) ≤ ∑ j ∈ Finset.range (N + 1), α (a, j) := by
      calc ((N + 1 : ℕ) : ℝ) * α (a, k)
          = ∑ _j ∈ Finset.range (N + 1), α (a, k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (N + 1), α (a, j) :=
            Finset.sum_le_sum fun j hj => hα_anti a (by have := Finset.mem_range.mp hj; omega)
    have hle : α (a, k) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlt : 1 / ((N + 1 : ℕ) : ℝ) < 1 / (4 * (B : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : ((N + 1 : ℕ) : ℝ) = 8 * (B : ℝ) + 1 := by unfold N; push_cast; ring
      linarith
    linarith
  -- Define continuous cutoff g(y) = max(-y - t, 0) / σ.
  let g : ℝ → ℝ := fun y => max (-y - t) 0 / σ
  have hg_cont : Continuous g :=
    ((continuous_neg.sub continuous_const).max continuous_const).div_const σ
  have hg_nn : ∀ y, 0 ≤ g y := fun y => div_nonneg (le_max_right _ _) hσ_pos.le
  have hg_zero : ∀ y, 0 ≤ y → g y = 0 := fun y hy => by
    unfold g; rw [max_eq_right (by linarith), zero_div]
  let wOrd : Letter → ℝ := fun i => g (-α i)
  have hwOrd_eq : ∀ i : Head N, wOrd i.val = optWeight xN σ i := fun i => by
    simp [wOrd, g, optWeight, xN, t]
  have hwOrd_out : ∀ i : Letter, i ∉ headSet N → wOrd i = 0 := fun i hi => by
    have hlt := hout i hi
    simp [wOrd, g, max_eq_right (by linarith : α i - t ≤ 0)]
  -- Count positive weights K₀ <= 12 * B, hence K₀.card * σ < m!
  let K₀ : Finset Letter := (headSet N).filter fun i => 0 < wOrd i
  have hK₀_sum : ∑ i ∈ headSet N, wOrd i = 1 := by
    rw [← Finset.sum_attach (headSet N)]
    simpa [hwOrd_eq] using optWeight_sum xN hσ_pos
  have hK₀_ne : K₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∑ i ∈ headSet N, wOrd i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hne
      have hpos : 0 < wOrd i := lt_of_le_of_ne (hg_nn _) (Ne.symm hne)
      have hmem : i ∈ K₀ := Finset.mem_filter.mpr ⟨hi, hpos⟩
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
    linarith
  have hK₀_gt_t : ∀ i ∈ K₀, t < α i := by
    intro i hi
    have hpos : 0 < wOrd i := (Finset.mem_filter.mp hi).2
    by_contra! hle
    have : wOrd i = 0 := by simp [wOrd, g, max_eq_right (by linarith : α i - t ≤ 0)]
    linarith
  have hK₀_card : (K₀.card : ℝ) < 12 * (B : ℝ) := by
    have hmass3 : ∑ i ∈ headSet N, α i ≤ 3 := by
      rw [headSet, Finset.sum_product]
      calc ∑ a : Fin 3, ∑ k ∈ Finset.range N, α (a, k)
          ≤ ∑ _a : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun a _ => hα_mass a N
        _ = 3 := by simp
    have hsum_K₀ : (K₀.card : ℝ) * t ≤ ∑ i ∈ headSet N, α i := by
      calc (K₀.card : ℝ) * t
          = ∑ _i ∈ K₀, t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ K₀, α i := Finset.sum_le_sum fun i hi => (hK₀_gt_t i hi).le
        _ ≤ ∑ i ∈ headSet N, α i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hα_nn i
    have hlt3 : (K₀.card : ℝ) * (1 / (4 * (B : ℝ))) < 3 := by
      have hposK : (0 : ℝ) < K₀.card := by exact_mod_cast Finset.card_pos.mpr hK₀_ne
      nlinarith
    have hmul := mul_lt_mul_of_pos_right hlt3 (show (0 : ℝ) < 4 * B by positivity)
    have hL : (K₀.card : ℝ) * (1 / (4 * (B : ℝ))) * (4 * (B : ℝ)) = (K₀.card : ℝ) := by
      field_simp [hBpos.ne']
    linarith
  have hK₀_sigma : (K₀.card : ℝ) * σ < m := by
    have h1 : (K₀.card : ℝ) * σ < (12 * (B : ℝ)) * (1 / (100 * (B : ℝ) ^ 2)) :=
      mul_lt_mul'' hK₀_card hσ_small (Nat.cast_nonneg _) hσ_pos.le
    have h2 : (12 * (B : ℝ)) * (1 / (100 * (B : ℝ) ^ 2)) < 1 / (2 * (B : ℝ)) := by
      have hsimp : (12 * (B : ℝ)) * (1 / (100 * (B : ℝ) ^ 2)) = 12 / (100 * (B : ℝ)) := by
        field_simp [hBpos.ne']
      rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- Choose a single finite L >= N where EVERY nonempty subset P ⊆ K₀ satisfies the strict mass bound!
  have hstrict_lim : ∀ P : Finset Letter, P ⊆ K₀ → P.Nonempty →
      ((P.card : ℝ) - 1) * m < ∑ i ∈ P, α i := by
    intro P hPK hPne
    have hPle : (P.card : ℝ) ≤ K₀.card := by exact_mod_cast Finset.card_le_card hPK
    have hPsum : (P.card : ℝ) * (m - σ) ≤ ∑ i ∈ P, α i := by
      calc (P.card : ℝ) * (m - σ)
          = ∑ _i ∈ P, (m - σ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ P, α i := Finset.sum_le_sum fun i hi => ht_ge.trans (hK₀_gt_t i (hPK hi)).le
    have hPσ : (P.card : ℝ) * σ < m :=
      (mul_le_mul_of_nonneg_right hPle hσ_pos.le).trans_lt hK₀_sigma
    nlinarith
  have hev_L : ∀ᶠ L : ℕ in atTop, N ≤ L ∧
      ∀ P ∈ K₀.powerset, P.Nonempty →
        ((P.card : ℝ) - 1) * m < ∑ i ∈ P, if h : i ∈ headSet L then
          ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0 := by
    refine (eventually_ge_atTop N).and ?_
    rw [Filter.eventually_all_finset]
    intro P hP
    by_cases hPne : P.Nonempty
    · have hPK : P ⊆ K₀ := Finset.mem_powerset.mp hP
      have hconv : Tendsto (fun L => ∑ i ∈ P, if h : i ∈ headSet L then
          ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0)
          atTop (𝓝 (∑ i ∈ P, α i)) :=
        tendsto_finsetSum P fun i _ => hdiag i
      exact (hconv.eventually (lt_mem_nhds (hstrict_lim P hPK hPne))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hPne h).elim
  obtain ⟨L, hNL, hL_strict⟩ := hev_L.exists
  -- Apply skew_prefix_rank_ratio on CutoffTuple B L!
  let wExt : Head L ⊕ (T L).Aux → ℝ :=
    Sum.elim (fun i : Head L => wOrd i.val) (fun _ => (0 : ℝ))
  have hwExt_nn : ∀ x, 0 ≤ wExt x := by
    rintro (i | a); exact hg_nn _; exact le_rfl
  have hwExt_sum : ∑ x : Head L ⊕ (T L).Aux, wExt x = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [wExt, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    change ∑ i ∈ (headSet L).attach, wOrd i.val = 1
    rw [Finset.sum_attach (headSet L) wOrd]
    have hsub : headSet N ⊆ headSet L := head_mono hNL
    rw [← Finset.sum_subset hsub (fun i _ hi => hwOrd_out i hi)]
    exact hK₀_sum
  have hwExt_pos : ∃ x, 0 < wExt x := by
    obtain ⟨i₀, hi₀⟩ := hK₀_ne
    have hi₀L : i₀ ∈ headSet L := head_mono hNL (Finset.mem_filter.mp hi₀).1
    exact ⟨Sum.inl ⟨i₀, hi₀L⟩, (Finset.mem_filter.mp hi₀).2⟩
  have hskewL : ∀ e : (T L).E, ((T L).S e)ᵀ = -(T L).S e := fun e =>
    (T L).threeSet.1 ((T L).S e) (Submodule.subset_span ⟨e, rfl⟩)
  have hm_pos : 0 < m := lt_trans (by positivity) hm_gt
  have hprefixL : ∀ s : ℝ, 0 < s →
      let P := Finset.univ.filter (fun x : Head L ⊕ (T L).Aux => s ≤ wExt x)
      P.Nonempty → ((P.card : ℝ) - 1) * m < ∑ x ∈ P, ((density (T L).S) x x).re := by
    intro s hs P hPne
    -- Every x ∈ P is Sum.inl ⟨i, _⟩ with i ∈ K₀!
    let P_let : Finset Letter := K₀.filter fun i => s ≤ wOrd i
    have hbij : P.card = P_let.card ∧
        ∑ x ∈ P, ((density (T L).S) x x).re =
        ∑ i ∈ P_let, if h : i ∈ headSet L then
          ((density (T L).S) (Sum.inl ⟨i, h⟩) (Sum.inl ⟨i, h⟩)).re else 0 := by
      let f : ∀ i ∈ P_let, Head L ⊕ (T L).Aux := fun i hi =>
        Sum.inl ⟨i, head_mono hNL (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1⟩
      have hf_mem : ∀ i (hi : i ∈ P_let), f i hi ∈ P := fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hi).2
      have hf_inj : ∀ i₁ (hi₁ : i₁ ∈ P_let) i₂ (hi₂ : i₂ ∈ P_let),
          f i₁ hi₁ = f i₂ hi₂ → i₁ = i₂ := fun i₁ _ i₂ _ h =>
        congrArg Subtype.val (Sum.inl.inj h)
      have hf_surj : ∀ x ∈ P, ∃ i, ∃ hi : i ∈ P_let, f i hi = x := by
        rintro (⟨i, hiL⟩ | a) hx
        · have hs_le : s ≤ wOrd i := (Finset.mem_filter.mp hx).2
          have hiN : i ∈ headSet N := by
            by_contra hnot
            have hz := hwOrd_out i hnot
            linarith
          have hiK : i ∈ K₀ := Finset.mem_filter.mpr ⟨hiN, hs.trans_le hs_le⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hiK, hs_le⟩, rfl⟩
        · exfalso
          have hs_le : s ≤ 0 := (Finset.mem_filter.mp hx).2
          linarith
      constructor
      · exact (Finset.card_bij f hf_mem hf_inj hf_surj).symm
      · symm
        refine Finset.sum_bij f hf_mem hf_inj hf_surj fun i hi => ?_
        have hiL : i ∈ headSet L :=
          head_mono hNL (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        simp [f, hiL]
    rw [hbij.1, hbij.2]
    have hPlet_ne : P_let.Nonempty := by
      rw [← Finset.card_pos, ← hbij.1]; exact Finset.card_pos.mpr hPne
    exact hL_strict P_let (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hPlet_ne
  obtain ⟨z, J, b, hdetJ, hJcard, hb1, _, hbase, hstrong⟩ :=
    skew_prefix_rank_ratio (T L).S m hm_pos hskewL (hcap L) wExt hwExt_nn hwExt_pos hprefixL
  rw [hwExt_sum, mul_one] at hbase hstrong
  have hC_le_J : C ≤ (∑ x ∈ J, wExt x) + lam * (b : ℝ) := by
    unfold C
    cases useStrong with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (cLam_le hlam hb1).trans (by unfold cTerm; linarith)
    | true =>
      simp only [↓reduceIte]
      exact (cPrimeLam_le hlam hb1).trans (by
        unfold cPrimeTerm
        by_cases hb : b = 1
        · subst b
          simpa using add_le_add_left hstrong lam
        · simpa only [ite_eq_right hb] using add_le_add_left hstrong (lam * (b : ℝ)))
  -- Transport J via Eq. (7) with tolerance ε / 3!
  have htransJ := htrans g hg_cont hg_nn hg_zero L b z J hdetJ hJcard hb1 (ε / 3) (by positivity)
  -- Also along φ, the tail optimizer w' converges to w = optWeight xN σ!
  have htail_conv : ∀ᶠ j : ℕ in atTop,
      (b : ℕ) < (u' (φ j)).p ∧
      (∀ i : Head N, |(u' (φ j)).profile i.val - xN i| <
        σ * (ε / (3 * ((headSet N).card : ℝ) + 1)) / (2 * ((headSet N).card : ℝ) + 1)) ∧
      (b : ℝ) / ((u' (φ j)).p - b : ℝ) <
        σ * (ε / (3 * ((headSet N).card : ℝ) + 1)) / (2 * ((headSet N).card : ℝ) + 1) ∧
      (1 : ℝ) / ((u' (φ j)).p - b : ℝ) <
        σ * (ε / (3 * ((headSet N).card : ℝ) + 1)) / (2 * ((headSet N).card : ℝ) + 1) := by
    set η : ℝ := σ * (ε / (3 * ((headSet N).card : ℝ) + 1)) / (2 * ((headSet N).card : ℝ) + 1)
    have hη : 0 < η := by unfold η; positivity
    have hptop_φ : Tendsto (fun j => (u' (φ j)).p) atTop atTop := hptop.comp hφ_mono.tendsto_atTop
    have h1 := hptop_φ.eventually (eventually_gt_atTop b)
    have h2 : ∀ᶠ j in atTop, ∀ i : Head N, |(u' (φ j)).profile i.val - xN i| < η := by
      rw [Filter.eventually_all]
      intro i
      have hi := (hlim i.val).comp hφ_mono.tendsto_atTop
      simpa only [Function.comp_apply, Real.dist_eq, xN] using Metric.tendsto_nhds.mp hi η hη
    have h3 : ∀ᶠ j in atTop, (b : ℝ) / ((u' (φ j)).p - b : ℝ) < η := by
      have ht : Tendsto (fun j => (b : ℝ) / (((u' (φ j)).p : ℝ) - (b : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (-(b : ℝ)) (tendsto_natCast_atTop_atTop.comp hptop_φ))
      exact ht.eventually (gt_mem_nhds hη)
    have h4 : ∀ᶠ j in atTop, (1 : ℝ) / ((u' (φ j)).p - b : ℝ) < η := by
      have ht : Tendsto (fun j => (1 : ℝ) / (((u' (φ j)).p : ℝ) - (b : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (-(b : ℝ)) (tendsto_natCast_atTop_atTop.comp hptop_φ))
      exact ht.eventually (gt_mem_nhds hη)
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨j, ⟨S, v, hv_tail, hv_val, hScard, hJ_approx⟩, hbp_lt, hprof_close, hb_close, h1_close⟩ :=
    (htransJ.and htail_conv).exists
  have hbad_j := hno (ψ (φ j)) S v hv_tail hv_val
  rw [hScard] at hbad_j
  set p := (u' (φ j)).p
  have hvp_eq : v.p + b = p := by rw [← hScard]; exact hv_tail.2.2.1
  have hvp_pos : (0 : ℝ) < v.p := by exact_mod_cast (show 0 < v.p by omega)
  let x' : Head N → ℝ := fun i => (v.n i.val : ℝ) / (v.p : ℝ)
  let w' : Head N → ℝ := optWeight x' σ
  let w : Head N → ℝ := optWeight xN σ
  have hdrop := Phi_drop_lower (fun i : Head N => ((u' (φ j)).n i.val : ℝ))
    (fun i : Head N => (v.n i.val : ℝ)) hvp_pos (Nat.cast_nonneg b)
    (show (v.p : ℝ) + (b : ℝ) = (p : ℝ) by exact_mod_cast hvp_eq) hσ_pos
  have hsq_nn : 0 ≤ (σ * (b : ℝ) / 2) * (1 - ∑ i : Head N, (w' i) ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (simplex_sum_sq_le_one (optWeight_onSimplex x' hσ_pos)))
  have hPhi_ge : ∑ i : Head N, w' i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) ≤
      statePhi N hN σ (u' (φ j)) - statePhi N hN σ v := by
    unfold statePhi
    linarith
  -- Bound |x' i - xN i| <= 3 * η, so by optWeight_lipschitz, |w' i - w i| <= ε / (3 * |Head N| + 1)!
  set η : ℝ := σ * (ε / (3 * ((headSet N).card : ℝ) + 1)) / (2 * ((headSet N).card : ℝ) + 1)
  have hx_diff : ∀ i : Head N, |x' i - xN i| ≤ 3 * η := by
    intro i
    have hndiff : 0 ≤ ((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ) ∧
        ((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ) ≤ 1 := by
      have h1 := hv_tail.2.2.2.1 i.val
      exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr h1.1),
        by
          have : ((u' (φ j)).n i.val : ℝ) ≤ (v.n i.val : ℝ) + 1 := by exact_mod_cast h1.2
          linarith only [this]⟩
    have hv_le_p : (v.n i.val : ℝ) ≤ (v.p : ℝ) := by exact_mod_cast v.n_le i.val
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hvp_eq_r : (v.p : ℝ) = (p : ℝ) - (b : ℝ) := by
      have : (v.p : ℝ) + (b : ℝ) = (p : ℝ) := by exact_mod_cast hvp_eq
      linarith
    have hsplit : x' i - (u' (φ j)).profile i.val =
        ((v.n i.val : ℝ) / (p : ℝ)) * ((b : ℝ) / (v.p : ℝ)) -
        (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) / (p : ℝ) := by
      unfold x' State.profile
      change _ / (v.p : ℝ) - _ / (p : ℝ) = _
      field_simp
      rw [hvp_eq_r]
      ring
    have hterm1 : |((v.n i.val : ℝ) / (p : ℝ)) * ((b : ℝ) / (v.p : ℝ))| ≤ (b : ℝ) / ((p : ℝ) - (b : ℝ)) := by
      rw [abs_of_nonneg (by positivity), ← hvp_eq_r]
      have hle1 : (v.n i.val : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one hp_pos).mpr (hv_le_p.trans (by linarith : (v.p : ℝ) ≤ (p : ℝ)))
      calc (v.n i.val : ℝ) / (p : ℝ) * ((b : ℝ) / (v.p : ℝ))
          ≤ 1 * ((b : ℝ) / (v.p : ℝ)) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = (b : ℝ) / (v.p : ℝ) := one_mul _
    have hterm2 : |(((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) / (p : ℝ)| ≤ 1 / ((p : ℝ) - (b : ℝ)) := by
      rw [abs_of_nonneg (div_nonneg hndiff.1 hp_pos.le), ← hvp_eq_r]
      exact (div_le_div_of_nonneg_right hndiff.2 hp_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one hvp_pos (by linarith))
    have htri1 : |x' i - (u' (φ j)).profile i.val| ≤ 2 * η := by
      rw [hsplit]
      have h := abs_sub (((v.n i.val : ℝ) / (p : ℝ)) * ((b : ℝ) / (v.p : ℝ)))
        ((((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) / (p : ℝ))
      linarith [hb_close, h1_close]
    have htri2 := abs_sub_le (x' i) ((u' (φ j)).profile i.val) (xN i)
    linarith [hprof_close i]
  have hlip := optWeight_lipschitz x' xN hσ_pos
  have hw_diff : ∑ i : Head N, |w' i - w i| ≤ ε / 3 := by
    -- By Cauchy-Schwarz: (sum |w' - w|)^2 <= |Head N| * sum (w' - w)^2 <= |Head N| / σ^2 * |Head N| * (3 η)^2!
    set M : ℝ := ((headSet N).card : ℝ)
    have hM_nn : 0 ≤ M := Nat.cast_nonneg _
    have hsum_sq : ∑ i : Head N, (w' i - w i) ^ 2 ≤ (1 / σ ^ 2) * (M * (3 * η) ^ 2) := by
      refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ∑ i : Head N, (x' i - xN i) ^ 2
          ≤ ∑ _i : Head N, (3 * η) ^ 2 := Finset.sum_le_sum fun i _ => by
            have := hx_diff i
            rw [← sq_abs (x' i - xN i)]
            exact sq_le_sq' (by linarith [abs_nonneg (x' i - xN i)]) this
        _ = M * (3 * η) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hcs_sq : (∑ i : Head N, |w' i - w i|) ^ 2 ≤ M * ∑ i : Head N, (w' i - w i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Head N => (1 : ℝ)) (fun i => |w' i - w i|)
      simpa [M] using h
    have hη_nn : 0 ≤ η := by unfold η; positivity
    have hbound_sq : M * ((1 / σ ^ 2) * (M * (3 * η) ^ 2)) ≤ (ε / 3) ^ 2 := by
      have hstep : M * (3 * η) / σ ≤ ε / 3 := by
        unfold η
        have hpos1 : 0 < 3 * M + 1 := by linarith
        have hpos2 : 0 < 2 * M + 1 := by linarith
        have h1 : M * (3 * (σ * (ε / (3 * M + 1)) / (2 * M + 1))) / σ =
            (3 * M / ((3 * M + 1) * (2 * M + 1))) * ε := by
          field_simp [hσ_pos.ne', hpos1.ne', hpos2.ne']
        rw [h1]
        have hfrac : 3 * M / ((3 * M + 1) * (2 * M + 1)) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [sq_nonneg (3 * M - 1)]
        linarith only [mul_le_mul_of_nonneg_right hfrac hε.le]
      have heq : M * ((1 / σ ^ 2) * (M * (3 * η) ^ 2)) = (M * (3 * η) / σ) ^ 2 := by
        field_simp [hσ_pos.ne']
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hstep 2
    have htot : (∑ i : Head N, |w' i - w i|) ^ 2 ≤ (ε / 3) ^ 2 :=
      hcs_sq.trans ((mul_le_mul_of_nonneg_left hsum_sq hM_nn).trans hbound_sq)
    exact le_of_sq_le_sq htot (by positivity)
  have hsum_close : ∑ i : Head N, w i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) -
      ∑ i : Head N, w' i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Head N, (w i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) -
            w' i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)))
        = ∑ i : Head N, (w i - w' i) * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Head N, |w' i - w i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hv_tail.2.2.2.1 i.val
          have hnn : 0 ≤ ((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ) :=
            sub_nonneg.mpr (Nat.cast_le.mpr h1.1)
          have hle1 : ((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ) ≤ 1 := by
            have : ((u' (φ j)).n i.val : ℝ) ≤ (v.n i.val : ℝ) + 1 := by exact_mod_cast h1.2
            linarith
          have habs : w i - w' i ≤ |w' i - w i| := by
            rw [abs_sub_comm]; exact le_abs_self _
          exact (mul_le_mul_of_nonneg_right habs hnn).trans
            (mul_le_of_le_one_right (abs_nonneg _) hle1)
      _ ≤ ε / 3 := hw_diff
  -- Relate headSet L sum to Head N sum (since wOrd vanishes outside headSet N!).
  have hsumL_eq : ∑ i ∈ headSet L, wOrd i * (((u' (φ j)).n i : ℝ) - (v.n i : ℝ)) =
      ∑ i : Head N, w i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) := by
    rw [← Finset.sum_subset (head_mono hNL) (fun i _ hi => by rw [hwOrd_out i hi, zero_mul])]
    rw [← Finset.sum_attach (headSet N)]
    exact Finset.sum_congr rfl fun i _ => by rw [hwOrd_eq i]
  rw [hsumL_eq] at hJ_approx
  have hJ_lo : (∑ x ∈ J, wExt x) - ε / 3 <
      ∑ i : Head N, w i * (((u' (φ j)).n i.val : ℝ) - (v.n i.val : ℝ)) := by
    have hh := (abs_lt.mp hJ_approx).1
    change -(ε / 3) < _ - ∑ x ∈ J, wExt x at hh
    linarith only [hh]
  change statePhi N hN σ (u' (φ j)) - _ + _ < _ at hbad_j
  linarith only [hbad_j, hJ_lo, hC_le_J, hsum_close, hPhi_ge, hε]

/-- Telescoping of `statePhi` down to `p < p₀`, finishing by singletons. -/
theorem telescope_statePhi {N : ℕ} (hN : 1 ≤ N) {lam σ C ε : ℝ} {p₀ : ℕ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hCε : 0 < C - ε)
    (hstep : ∀ u : State, H.valid u → p₀ ≤ u.p →
      ∃ (S : Finset (Fin u.p)) (v : State), u.Tail S v ∧ H.valid v ∧
        C - ε ≤ statePhi N hN σ u - statePhi N hN σ v + lam * (S.card : ℝ))
    {u : State} (hu : H.valid u) :
    ∃ r : ℕ, Survives u.f r ∧
      (r : ℝ) ≤ (statePhi N hN σ u + lam * (u.p : ℝ)) / (C - ε) + (p₀ : ℝ) := by
  induction u using WellFounded.induction (measure (fun s : State => s.p)).wf with
  | h u ih =>
    have hPhi_nn : 0 ≤ statePhi N hN σ u := by
      have : Nonempty (Head N) := ⟨⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩⟩⟩
      unfold statePhi
      have hlo := (Phi_sandwich (fun i : Head N => (u.n i.val : ℝ)) (Nat.cast_nonneg u.p) hσ).1
      have h0 : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Head N => (u.n i.val : ℝ)) :=
        (Nat.cast_nonneg _).trans (Finset.le_sup' (fun i : Head N => (u.n i.val : ℝ))
          (Finset.mem_univ ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩⟩))
      linarith
    by_cases small : u.p < p₀
    · obtain ⟨L, hL, hc, hn⟩ := (singletons _ u.p).extract (by simp) u.diag u.ne
      refine ⟨u.p, ⟨L, hL, hc.le, hn⟩, ?_⟩
      have hnn : 0 ≤ (statePhi N hN σ u + lam * (u.p : ℝ)) / (C - ε) := by positivity
      have hlt : (u.p : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast small.le
      linarith
    · obtain ⟨S, v, hv_tail, hv_val, hgain⟩ := hstep u hu (by omega)
      obtain ⟨hSne, _, hvp_eq, _, hlift⟩ := hv_tail
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
      obtain ⟨r, hr, hr_le⟩ := ih v (show v.p < u.p by omega) hv_val
      obtain ⟨L, hL, hLlen, hLne⟩ := hlift r hr
      refine ⟨r + 1, ⟨S :: L, hL, by simpa using hLlen, hLne⟩, ?_⟩
      have hvp_r : (v.p : ℝ) + (S.card : ℝ) = (u.p : ℝ) := by exact_mod_cast hvp_eq
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : 1 ≤ (statePhi N hN σ u - statePhi N hN σ v + lam * (S.card : ℝ)) / (C - ε) :=
        (one_le_div hCε).mpr hgain
      have hadd : (statePhi N hN σ u - statePhi N hN σ v + lam * (S.card : ℝ)) / (C - ε) +
          (statePhi N hN σ v + lam * (v.p : ℝ)) / (C - ε) =
          (statePhi N hN σ u + lam * (u.p : ℝ)) / (C - ε) := by
        rw [← add_div]
        congr 1
        rw [← hvp_r]
        ring
      linarith

include H in
/-- Derivation of `PriceEnvelope` (Eq. 9) for both `C_lam` and `C'_lam`. -/
theorem priceEnvelope_of_boundedBlock (useStrong : Bool) :
    PriceEnvelope (if useStrong then cPrimeLam else cLam) := by
  intro lam hlam K hK ε hε
  set C := if useStrong then cPrimeLam lam else cLam lam
  have hC_pos : 0 < C := by
    unfold C; cases useStrong
    · exact cLam_pos hlam
    · exact cPrimeLam_pos hlam
  let B : ℕ := max 2 (⌈C / lam⌉₊ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_price : C < lam * (B : ℝ) := by
    have h1 : ⌈C / lam⌉₊ < B := by omega
    have h2 : C / lam < (B : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    rwa [div_lt_iff₀ hlam, mul_comm] at h2
  -- Choose small σ and η so that (1 + (lam + σ/2) K) / (C - η) < (1 + lam K) / C + ε / 2.
  let f : ℝ → ℝ := fun t => (1 + (lam + t / 2) * K) / (C - t)
  have hf_cont : ContinuousAt f 0 := by
    unfold f
    exact ContinuousAt.div (f := fun t : ℝ => 1 + (lam + t / 2) * K)
      (g := fun t : ℝ => C - t) (by fun_prop) (by fun_prop) (by simpa using hC_pos.ne')
  have hf0 : f 0 = (1 + lam * K) / C := by simp [f]
  have hlt_goal : f 0 < (1 + lam * K) / C + ε / 2 := by rw [hf0]; linarith
  have hev_t := (hf_cont.tendsto.eventually (gt_mem_nhds hlt_goal))
  rw [Metric.eventually_nhds_iff] at hev_t
  obtain ⟨r₀, hr₀, hball⟩ := hev_t
  let t := min (r₀ / 2) (min (C / 2) (1 / (200 * (B : ℝ) ^ 2)))
  have ht_pos : 0 < t := by
    unfold t
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    positivity
  have ht_lt_r₀ : dist t 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have ht_small : t < 1 / (100 * (B : ℝ) ^ 2) := by
    have h1 : t ≤ 1 / (200 * (B : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have h2 : 1 / (200 * (B : ℝ) ^ 2) < 1 / (100 * (B : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hCt_pos : 0 < C - t := by
    have h1 : t ≤ C / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hft : (1 + (lam + t / 2) * K) / (C - t) < (1 + lam * K) / C + ε / 2 := hball ht_lt_r₀
  obtain ⟨p₀, hp₀⟩ := local_assertion H hlam ht_pos useStrong B hB2 hB_price ht_pos ht_small
  let N := 8 * B
  have hN : 1 ≤ N := by omega
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((p₀ : ℝ) / (ε / 2)))] with d hd
  change (p₀ : ℝ) / (ε / 2) < (d : ℝ) at hd
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd
  have hp₀_lt : (p₀ : ℝ) < (ε / 2) * d := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hd
    linarith
  intro p hpK
  -- Bound W p d via telescoping!
  have hW_bound : (W p d : ℝ) ≤ ((d : ℝ) + (lam + t / 2) * (p : ℝ)) / (C - t) + (p₀ : ℝ) := by
    have hnn : 0 ≤ ((d : ℝ) + (lam + t / 2) * (p : ℝ)) / (C - t) + (p₀ : ℝ) := by positivity
    refine le_trans ?_ (Nat.floor_le hnn)
    apply Nat.cast_le.mpr
    apply W_le
    intro D hD f hf hne
    obtain ⟨u, hvu, hup, hun, hlift, _⟩ := H.select D f hf hne
    obtain ⟨r, hr_surv, hr_le⟩ := telescope_statePhi H hN hlam ht_pos hCt_pos hp₀ hvu
    have hPhi_cap : statePhi N hN t u ≤ (d : ℝ) + t * (p : ℝ) / 2 := by
      have : Nonempty (Head N) := ⟨⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hN⟩⟩⟩
      unfold statePhi
      have hsw := (Phi_sandwich (fun i : Head N => (u.n i.val : ℝ)) (Nat.cast_nonneg u.p) ht_pos).2
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Head N => (u.n i.val : ℝ)) ≤ d := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        have h1 : u.n i.val ≤ u.n (i.val.1, 0) := u.sorted i.val.1 (Nat.zero_le _)
        have h2 : u.n (i.val.1, 0) ≤ d := (hun i.val.1).trans (hD i.val.1)
        exact_mod_cast h1.trans h2
      rw [hup] at hsw ⊢
      linarith
    have hr_le' : (r : ℝ) ≤ ((d : ℝ) + (lam + t / 2) * (p : ℝ)) / (C - t) + (p₀ : ℝ) := by
      rw [hup] at hr_le
      have hnum : statePhi N hN t u + lam * (p : ℝ) ≤ (d : ℝ) + (lam + t / 2) * (p : ℝ) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hCt_pos.le
      linarith
    have hr_floor : r ≤ ⌊((d : ℝ) + (lam + t / 2) * (p : ℝ)) / (C - t) + (p₀ : ℝ)⌋₊ :=
      Nat.le_floor hr_le'
    obtain ⟨L, hL, hLlen, hLne⟩ := hr_surv
    exact hlift _ ⟨L, hL, hLlen.trans hr_floor, hLne⟩
  calc (W p d : ℝ)
      ≤ ((d : ℝ) + (lam + t / 2) * (p : ℝ)) / (C - t) + (p₀ : ℝ) := hW_bound
    _ ≤ ((d : ℝ) + (lam + t / 2) * (K * (d : ℝ))) / (C - t) + (p₀ : ℝ) := by
        have h1 : (lam + t / 2) * (p : ℝ) ≤ (lam + t / 2) * (K * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpK (by positivity)
        exact add_le_add_left (div_le_div_of_nonneg_right (add_le_add_right h1 (d : ℝ))
          hCt_pos.le) _
    _ = ((1 + (lam + t / 2) * K) / (C - t)) * (d : ℝ) + (p₀ : ℝ) := by ring
    _ ≤ ((1 + lam * K) / C + ε / 2) * (d : ℝ) + (ε / 2) * (d : ℝ) := by
        nlinarith
    _ = ((1 + lam * K) / C + ε) * (d : ℝ) := by ring
    _ = ((1 + lam * K) / (if useStrong then cPrimeLam else cLam) lam + ε) * (d : ℝ) := by
        cases useStrong <;> rfl

include H in
/-- Full Theorem 1: sharp base envelope (Eq. 1), stronger piecewise envelope,
endpoint divergence at `liminf r(d)/d >= 2`, linear lower bounds (Eq. 2),
and `Theta_c(d)` scaling for all `0 < c < 2`. -/
theorem theorem_one :
    EndpointEnvelope ∧
    StrongerEndpointEnvelope ∧
    (∀ r : ℕ → ℕ, (∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop, (2 - δ) * d ≤ (r d : ℝ)) →
      ∀ K : ℝ, 0 < K → ∀ᶠ d : ℕ in atTop,
        (∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) (r d) p) ∧
        ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg (r d) d) ∧
    (∀ c : ℝ, 0 < c → c < 2 →
      (∀ K : ℝ, 0 < K → K < max c (c / (2 * (2 - c))) →
        ∀ᶠ d : ℕ in atTop, ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg ⌊c * d⌋₊ d) ∧
      (∃ M : ℕ, ∀ᶠ d : ℕ in atTop, alphaDeg ⌊c * d⌋₊ d ≤ ((M * d : ℕ) : ENat))) := by
  have hBase := endpointEnvelope_of_priceEnvelope (priceEnvelope_of_boundedBlock H false)
  have hStrong := strongerEndpointEnvelope_of_priceEnvelope (priceEnvelope_of_boundedBlock H true)
  exact ⟨hBase, hStrong, fun r hr => endpoint_divergence hBase r hr,
    fun c hc0 hc2 => theta_linear_degrees hBase hc0 hc2⟩

end DeductionsFromBoundedBlock

end SecantEndpoint
