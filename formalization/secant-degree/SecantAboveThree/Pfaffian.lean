import SecantAboveThree.Homogenize
import SecantAboveThree.SignedModel
import SecantThreshold.Bounds

/-!
# Pfaffian Test Space, Skew Pencil Degree Cap, and Section 1 Eq. (2) Reduction

Unconditional proofs for Section 1:
1. Allowed two-odd pair count `w = Q^2 + 2 * Q * U` and compressed variable count `3 * w^2`.
2. Even-factor compression to `<= w` coordinates per bank preserving nonvanishing.
3. Exact bank-to-slot crossing sign on two-odd slots, proving diagonal invariants become
   symmetric tensors in slot order.
4. Recursive principal Pfaffian `pfaffian M S`, its homogeneity (`deg = |S|/2`), degree-1
   recovery of all variables (`pfaffian M {i, j} = M i j`), and the unconditional vanishing
   theorem proving every nonzero restricted Pfaffian (zero second-second entries) has degree `<= 3 * Q`.
5. Odd-coordinate degree cap preservation under powers `f^k` (`k * D`).
6. Asymptotic fixed-ratio lemma `StrictFixedRatioBound -> exists k >= 1, W (k*s) (k*D + w) < 2*k*D`
   and full assembly of Eq. (2) via `pfaffian_span_cost_reduction`.
-/

noncomputable section
namespace SecantAboveThree
open Finset Equiv MvPolynomial SecantDegree
open scoped Classical

section TwoOddCounting

/-- Odd letter in a single bank: first odd (`Fin Q`) or second odd (`Fin U`). -/
abbrev OddLetter (Q U : ℕ) := Fin Q ⊕ Fin U

/-- Pairs of odd letters in two distinct banks with at least one first-odd letter. -/
abbrev AllowedPair (Q U : ℕ) :=
  {p : OddLetter Q U × OddLetter Q U // p.1.isLeft ∨ p.2.isLeft}

/-- Exact count of allowed odd pairs for a fixed missing bank: `w = Q^2 + 2 * Q * U`. -/
theorem allowedPair_card (Q U : ℕ) :
    Fintype.card (AllowedPair Q U) = Q ^ 2 + 2 * Q * U := by
  let all : Finset (OddLetter Q U × OddLetter Q U) := univ
  let bad : Finset (OddLetter Q U × OddLetter Q U) :=
    all.filter fun p => ¬ (p.1.isLeft ∨ p.2.isLeft)
  let good : Finset (OddLetter Q U × OddLetter Q U) :=
    all.filter fun p => p.1.isLeft ∨ p.2.isLeft
  have hcard_good : Fintype.card (AllowedPair Q U) = good.card := Fintype.card_subtype _
  have hsum : good.card + bad.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) (fun p => p.1.isLeft ∨ p.2.isLeft)
  have hall : all.card = (Q + U) ^ 2 := by
    simp [all, sq]
  have hbad : bad.card = U ^ 2 := by
    let e : Fin U × Fin U ↪ OddLetter Q U × OddLetter Q U :=
      ⟨fun p => (Sum.inr p.1, Sum.inr p.2), fun a b h => by
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 h.2⟩
    have hbad_eq : bad = univ.map e := by
      ext ⟨x, y⟩
      simp only [bad, all, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro h
        cases x with
        | inl _ => simp at h
        | inr ux =>
          cases y with
          | inl _ => simp at h
          | inr uy => exact ⟨(ux, uy), rfl⟩
      · rintro ⟨⟨ux, uy⟩, heq⟩
        change (Sum.inr ux, Sum.inr uy) = (x, y) at heq
        simp only [Prod.mk.injEq] at heq
        rw [← heq.1, ← heq.2]
        simp
    rw [hbad_eq, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hident : Q ^ 2 + 2 * Q * U + U ^ 2 = (Q + U) ^ 2 := by ring
  omega

/-- Compressed two-odd slot variables: missing bank `c : Fin 3`, allowed odd pair, and
compressed even coordinate in `Fin (Q^2 + 2*Q*U)`. -/
abbrev TwoOddVar (Q U : ℕ) :=
  Fin 3 × AllowedPair Q U × Fin (Q ^ 2 + 2 * Q * U)

/-- Exact count of compressed two-odd variables: `3 * w^2` where `w = Q^2 + 2*Q*U`. -/
theorem twoOddVar_card (Q U : ℕ) :
    Fintype.card (TwoOddVar Q U) = 3 * (Q ^ 2 + 2 * Q * U) ^ 2 := by
  simp only [TwoOddVar, Fintype.card_prod, Fintype.card_fin, allowedPair_card]
  ring

end TwoOddCounting

section EvenCompression

/-- Uncompressed two-odd variables with bank-dependent even dimensions `E : Fin 3 → ℕ`. -/
abbrev RawTwoOddVar (Q U : ℕ) (E : Fin 3 → ℕ) :=
  Σ c : Fin 3, AllowedPair Q U × Fin (E c)

/-- Even-factor compression: given any nonzero homogeneous polynomial `f` of degree `s` in
`RawTwoOddVar Q U E`, there exist bank-wise linear maps from `Fin w` (`w = Q^2 + 2*Q*U`) into
each even space `Fin (E c)` whose pullback `f_comp` in `TwoOddVar Q U` is homogeneous of
degree `s` and nonzero (Section 1). -/
theorem even_factor_compression {Q U s : ℕ} {E : Fin 3 → ℕ}
    {f : MvPolynomial (RawTwoOddVar Q U E) ℂ}
    (hfhom : f.IsHomogeneous s) (hfne : f ≠ 0) :
    ∃ (L : (c : Fin 3) → Fin (E c) → Fin (Q ^ 2 + 2 * Q * U) → ℂ),
      let sub : MvPolynomial (RawTwoOddVar Q U E) ℂ →ₐ[ℂ] MvPolynomial (TwoOddVar Q U) ℂ :=
        aeval (fun v => ∑ t : Fin (Q ^ 2 + 2 * Q * U), C (L v.1 v.2.2 t) * X (v.1, v.2.1, t))
      (sub f).IsHomogeneous s ∧ sub f ≠ 0 := by
  have hex : ∃ a : RawTwoOddVar Q U E → ℂ, eval a f ≠ 0 := by
    by_contra! hall
    apply hfne
    exact MvPolynomial.funext fun a => by simpa using hall a
  obtain ⟨a, ha⟩ := hex
  let eqP : AllowedPair Q U ≃ Fin (Q ^ 2 + 2 * Q * U) :=
    Fintype.equivFinOfCardEq (allowedPair_card Q U)
  let L : (c : Fin 3) → Fin (E c) → Fin (Q ^ 2 + 2 * Q * U) → ℂ :=
    fun c e t => a ⟨c, eqP.symm t, e⟩
  let sub : MvPolynomial (RawTwoOddVar Q U E) ℂ →ₐ[ℂ] MvPolynomial (TwoOddVar Q U) ℂ :=
    aeval (fun v => ∑ t : Fin (Q ^ 2 + 2 * Q * U), C (L v.1 v.2.2 t) * X (v.1, v.2.1, t))
  refine ⟨L, ?_, ?_⟩
  · -- Each substituted variable is a linear combination of X's (homogeneous of degree 1).
    have hvar : ∀ v : RawTwoOddVar Q U E,
        (∑ t : Fin (Q ^ 2 + 2 * Q * U), C (L v.1 v.2.2 t) * X (v.1, v.2.1, t)).IsHomogeneous 1 := by
      intro v
      refine IsHomogeneous.sum _ _ _ fun t _ => ?_
      simpa using (isHomogeneous_C _ (L v.1 v.2.2 t)).mul (isHomogeneous_X ℂ (v.1, v.2.1, t))
    simpa [sub] using aeval_homogeneous_isHomogeneous hvar hfhom
  · -- Evaluate `sub f` at the coordinate point `b (c, p, t) = if eqP p = t then 1 else 0`.
    let b : TwoOddVar Q U → ℂ := fun w => if eqP w.2.1 = w.2.2 then 1 else 0
    intro h0
    apply ha
    have heval : eval b (sub f) = eval a f := by
      have hcomp : (eval b).comp sub = (eval a : MvPolynomial (RawTwoOddVar Q U E) ℂ →+* ℂ) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [sub]
        · intro v
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, sub, aeval_X,
            eval_X, map_sum, map_mul, eval_C, b, mul_ite, mul_one, mul_zero, sum_ite_eq,
            mem_univ, ite_true, L, Equiv.symm_apply_apply]
      have := congrArg (fun φ => φ f) hcomp
      simpa using this
    rw [← heval, h0, map_zero]

end EvenCompression

section CrossingSign

/-- A slot in the signed model is two-odd if exactly two of its three bank letters are odd. -/
def TwoOddAt {T : Type} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (x : SWord α T) (j : T) : Prop :=
  (univ.filter fun a : Fin 3 => isOdd a (x a j) = true).card = 2

/-- Permutation of `Fin (2 * s)` acting on `s` blocks of size 2 via `π : Perm (Fin s)`. -/
def blockPerm2 {s : ℕ} (π : Perm (Fin s)) : Perm (Fin s × Fin 2) where
  toFun p := (π p.1, p.2)
  invFun p := (π⁻¹ p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem blockPerm2_swap_parity {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    parity (blockPerm2 (swap i j)) = 1 := by
  have heq : blockPerm2 (swap i j) =
      swap (i, (0 : Fin 2)) (j, 0) * swap (i, (1 : Fin 2)) (j, 1) := by
    apply Equiv.ext
    rintro ⟨k, b⟩
    fin_cases b
    · by_cases h1 : k = i
      · subst h1; simp [blockPerm2, swap_apply_of_ne_of_ne]
      by_cases h2 : k = j
      · subst h2; simp [blockPerm2, swap_apply_of_ne_of_ne]
      simp [blockPerm2, swap_apply_of_ne_of_ne, h1, h2]
    · by_cases h1 : k = i
      · subst h1; simp [blockPerm2, swap_apply_of_ne_of_ne]
      by_cases h2 : k = j
      · subst h2; simp [blockPerm2, swap_apply_of_ne_of_ne]
      simp [blockPerm2, swap_apply_of_ne_of_ne, h1, h2]
  have hne0 : (i, (0 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
  have hne1 : (i, (1 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
  rw [heq, parity_mul]
  have hs {x y : Fin s × Fin 2} (h : x ≠ y) : parity (swap x y) = -1 := by
    convert parity_swap h
  rw [hs hne0, hs hne1, neg_mul_neg, one_mul]

/-- Permuting `s` two-odd slots in slot order always has positive sign (`+1`). -/
theorem blockPerm2_parity {s : ℕ} (π : Perm (Fin s)) :
    parity (blockPerm2 π) = 1 := by
  refine Perm.swap_induction_on π ?_ ?_
  · have h1 : blockPerm2 (1 : Perm (Fin s)) = 1 := by ext ⟨k, b⟩ <;> simp [blockPerm2]
    rw [h1]; simp [parity]
  · intro f i j hij ih
    have hmul : blockPerm2 (swap i j * f) = blockPerm2 (swap i j) * blockPerm2 f := by
      ext ⟨k, b⟩ <;> simp [blockPerm2]
    rw [hmul, parity_mul, blockPerm2_swap_parity hij, ih, one_mul]

/-- Exact crossing sign reordering all odd factors of a word `x` from bank-first order
`Lex (Fin 3 × Fin s)` to slot-first order `Lex (Fin s × Fin 3)`. -/
def crossingSign {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (x : SWord α (Fin s)) : ℂ :=
  let oddBank : Finset (Lex (Fin 3 × Fin s)) :=
    univ.filter fun p => isOdd (ofLex p).1 (x (ofLex p).1 (ofLex p).2) = true
  let oddSlot : Finset (Lex (Fin s × Fin 3)) :=
    univ.filter fun p => isOdd (ofLex p).2 (x (ofLex p).2 (ofLex p).1) = true
  have hcard : oddSlot.card = oddBank.card := by
    refine Finset.card_bij (fun p _ => toLex ((ofLex p).2, (ofLex p).1)) ?_ ?_ ?_
    · intro p hp; simpa [oddBank, oddSlot] using hp
    · intro a _ b _ hab
      have h := congrArg ofLex hab
      simp only [ofLex_toLex, Prod.mk.injEq] at h
      exact ofLex.injective (Prod.ext h.2 h.1)
    · intro p hp
      refine ⟨toLex ((ofLex p).2, (ofLex p).1), ?_, ?_⟩
      · simpa [oddBank, oddSlot] using hp
      · exact ofLex.injective (by simp)
  let eB := oddBank.orderEmbOfFin rfl
  let eS := oddSlot.orderEmbOfFin hcard
  have hex : ∀ r : Fin oddBank.card, ∃ t : Fin oddBank.card,
      ofLex (eB t) = ((ofLex (eS r)).2, (ofLex (eS r)).1) := by
    intro r
    have hmem : toLex ((ofLex (eS r)).2, (ofLex (eS r)).1) ∈ oddBank := by
      have hm : eS r ∈ oddSlot := orderEmbOfFin_mem oddSlot hcard r
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩
    have hrg : toLex ((ofLex (eS r)).2, (ofLex (eS r)).1) ∈ Set.range eB := by
      rw [range_orderEmbOfFin]; exact hmem
    obtain ⟨t, ht⟩ := hrg
    exact ⟨t, congrArg ofLex ht⟩
  let f : Fin oddBank.card → Fin oddBank.card := fun r => Classical.choose (hex r)
  have hf : ∀ r, ofLex (eB (f r)) = ((ofLex (eS r)).2, (ofLex (eS r)).1) :=
    fun r => Classical.choose_spec (hex r)
  have hinj : Function.Injective f := by
    intro r₁ r₂ heq
    apply eS.injective
    have h := (hf r₁).symm.trans (congrArg (fun t => ofLex (eB t)) heq |>.trans (hf r₂))
    simp only [Prod.mk.injEq] at h
    exact ofLex.injective (Prod.ext h.2 h.1)
  parity (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩))

theorem crossingSign_mul_self {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (x : SWord α (Fin s)) :
    crossingSign isOdd x * crossingSign isOdd x = 1 := by
  have hs {ι : Type} [Fintype ι] (π : Perm ι) : parity π * parity π = 1 := by
    unfold parity
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  exact hs _

/-- Vector `f` is supported on words where every slot in `Fin s` has two odd factors. -/
def TwoOddSupport {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (f : SForm α (Fin s)) : Prop :=
  ∀ x, f x ≠ 0 → ∀ j : Fin s, TwoOddAt isOdd x j

private theorem parity_conj_equiv {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (ρ : Perm ι₁) :
    parity (e.symm.trans (ρ.trans e)) = parity ρ := by
  refine Perm.swap_induction_on ρ ?_ ?_
  · have h1 : e.symm.trans ((1 : Perm ι₁).trans e) = 1 := by ext x; simp
    rw [h1]; simp [parity]
  · intro f i j hij ih
    have hmul : e.symm.trans ((swap i j * f).trans e) =
        swap (e i) (e j) * (e.symm.trans (f.trans e)) := by
      ext x
      simp only [Equiv.trans_apply, Perm.mul_apply]
      by_cases h1 : e.symm x = f⁻¹ i
      · have hx : f (e.symm x) = i := by simp [h1]
        rw [hx, swap_apply_left, swap_apply_left]
      by_cases h2 : e.symm x = f⁻¹ j
      · have hx : f (e.symm x) = j := by simp [h2]
        rw [hx, swap_apply_right, swap_apply_right]
      have hne1 : f (e.symm x) ≠ i := fun h => h1 (by rw [← h]; exact (Equiv.symm_apply_apply f _).symm)
      have hne2 : f (e.symm x) ≠ j := fun h => h2 (by rw [← h]; exact (Equiv.symm_apply_apply f _).symm)
      rw [swap_apply_of_ne_of_ne hne1 hne2,
        swap_apply_of_ne_of_ne (fun h => hne1 (e.injective h)) (fun h => hne2 (e.injective h))]
    rw [hmul, parity_mul, parity_mul, ih]
    have hs1 : parity (swap (e i) (e j)) = -1 := by convert parity_swap (e.injective.ne hij)
    have hs2 : parity (swap i j) = -1 := by convert parity_swap hij
    rw [hs1, hs2]

private theorem parity_sumCongr {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (f : Perm ι₁) (g : Perm ι₂) :
    parity (Equiv.sumCongr f g) = parity f * parity g := by
  have hleft : ∀ p : Perm ι₁, parity (Equiv.sumCongr p (1 : Perm ι₂)) = parity p := by
    intro p
    refine Perm.swap_induction_on p ?_ ?_
    · have h1 : Equiv.sumCongr (1 : Perm ι₁) (1 : Perm ι₂) = 1 := by ext x; cases x <;> rfl
      rw [h1]; simp [parity]
    · intro q i j hij ih
      have hmul : Equiv.sumCongr (swap i j * q) (1 : Perm ι₂) =
          swap (Sum.inl i) (Sum.inl j) * Equiv.sumCongr q (1 : Perm ι₂) := by
        ext x; cases x with
        | inl a =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Perm.mul_apply]
          by_cases h1 : q a = i
          · rw [h1, swap_apply_left, swap_apply_left]
          by_cases h2 : q a = j
          · rw [h2, swap_apply_right, swap_apply_right]
          rw [swap_apply_of_ne_of_ne h1 h2,
            swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])]
        | inr b =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr, Perm.one_apply, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
      rw [hmul, parity_mul, parity_mul, ih]
      have hs1 : parity (swap (Sum.inl i : ι₁ ⊕ ι₂) (Sum.inl j)) = -1 := by
        convert parity_swap (show (Sum.inl i : ι₁ ⊕ ι₂) ≠ Sum.inl j by simp [hij])
      have hs2 : parity (swap i j) = -1 := by convert parity_swap hij
      rw [hs1, hs2]
  have hright : ∀ q : Perm ι₂, parity (Equiv.sumCongr (1 : Perm ι₁) q) = parity q := by
    intro q
    refine Perm.swap_induction_on q ?_ ?_
    · have h1 : Equiv.sumCongr (1 : Perm ι₁) (1 : Perm ι₂) = 1 := by ext x; cases x <;> rfl
      rw [h1]; simp [parity]
    · intro p i j hij ih
      have hmul : Equiv.sumCongr (1 : Perm ι₁) (swap i j * p) =
          swap (Sum.inr i) (Sum.inr j) * Equiv.sumCongr (1 : Perm ι₁) p := by
        ext x; cases x with
        | inl a =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Perm.one_apply, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
        | inr b =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr, Perm.mul_apply]
          by_cases h1 : p b = i
          · rw [h1, swap_apply_left, swap_apply_left]
          by_cases h2 : p b = j
          · rw [h2, swap_apply_right, swap_apply_right]
          rw [swap_apply_of_ne_of_ne h1 h2,
            swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])]
      rw [hmul, parity_mul, parity_mul, ih]
      have hs1 : parity (swap (Sum.inr i : ι₁ ⊕ ι₂) (Sum.inr j)) = -1 := by
        convert parity_swap (show (Sum.inr i : ι₁ ⊕ ι₂) ≠ Sum.inr j by simp [hij])
      have hs2 : parity (swap i j) = -1 := by convert parity_swap hij
      rw [hs1, hs2]
  have hcomp : Equiv.sumCongr f g = Equiv.sumCongr f (1 : Perm ι₂) * Equiv.sumCongr (1 : Perm ι₁) g := by
    ext x; cases x <;> simp
  rw [hcomp, parity_mul, hleft, hright]

private theorem orderEmbOfFin_eq_of_strictMono {γ : Type*} [LinearOrder γ]
    {S : Finset γ} {k : ℕ} (hS : S.card = k) (e : Fin k → γ)
    (hmono : StrictMono e) (hmem : ∀ r : Fin k, e r ∈ S) :
    ∀ r : Fin k, e r = S.orderEmbOfFin hS r := by
  let f := S.orderEmbOfFin hS
  have himg : univ.image e = S := by
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨r, _, rfl⟩ := mem_image.mp hy; exact hmem r
    · rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin, hS]
  intro r
  induction hr : r.val using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rcases lt_trichotomy (e r) (f r) with hlt | heq | hgt
    · have hrg : e r ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hmem r
      obtain ⟨t, ht⟩ := hrg
      have htr : t < r := f.strictMono.lt_iff_lt.mp (ht.symm ▸ hlt)
      have hih : e t = f t := ih t.val (by omega) t rfl
      exact (htr.ne (hmono.injective (hih.trans ht))).elim
    · exact heq
    · have hfm : f r ∈ univ.image e := himg.symm ▸ orderEmbOfFin_mem S hS r
      obtain ⟨t, _, ht⟩ := mem_image.mp hfm
      have htr : t < r := hmono.lt_iff_lt.mp (ht.symm ▸ hgt)
      have hih : e t = f t := ih t.val (by omega) t rfl
      exact (htr.ne (f.strictMono.injective (hih.symm.trans ht))).elim

/-- Crossing-sign cocycle on two-odd words: permuting slots diagonally by `π` multiplies
`crossingSign` by the bank sign `sSign isOdd x (fun _ => π)`. -/
theorem crossingSign_sMove_diag {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    {x : SWord α (Fin s)} (hx : ∀ j : Fin s, TwoOddAt isOdd x j) (π : Perm (Fin s)) :
    crossingSign isOdd (sMove (fun _ => π) x) =
      crossingSign isOdd x * sSign isOdd x (fun _ => π) := by
  let y : SWord α (Fin s) := sMove (fun _ => π) x
  let oddBank (z : SWord α (Fin s)) : Finset (Lex (Fin 3 × Fin s)) :=
    univ.filter fun p => isOdd (ofLex p).1 (z (ofLex p).1 (ofLex p).2) = true
  let oddSlot (z : SWord α (Fin s)) : Finset (Lex (Fin s × Fin 3)) :=
    univ.filter fun p => isOdd (ofLex p).2 (z (ofLex p).2 (ofLex p).1) = true
  have hcardBS (z : SWord α (Fin s)) : (oddSlot z).card = (oddBank z).card := by
    refine Finset.card_bij (fun p _ => toLex ((ofLex p).2, (ofLex p).1)) ?_ ?_ ?_
    · intro p hp; simpa [oddBank, oddSlot] using hp
    · intro a _ b _ hab
      have h := congrArg ofLex hab
      simp only [ofLex_toLex, Prod.mk.injEq] at h
      exact ofLex.injective (Prod.ext h.2 h.1)
    · intro p hp
      refine ⟨toLex ((ofLex p).2, (ofLex p).1), ?_, ofLex.injective (by simp)⟩
      simpa [oddBank, oddSlot] using hp
  have hy2 (j : Fin s) : TwoOddAt isOdd y j := by
    simpa [TwoOddAt, y, sMove] using hx (π j)
  have hcard2s (z : SWord α (Fin s)) (hz : ∀ j : Fin s, TwoOddAt isOdd z j) :
      (oddSlot z).card = 2 * s := by
    have hbij : (oddSlot z).card = ∑ j : Fin s, (univ.filter fun a : Fin 3 => isOdd a (z a j) = true).card := by
      have hpart : oddSlot z = univ.biUnion (fun j : Fin s =>
          (univ.filter fun a : Fin 3 => isOdd a (z a j) = true).map
            ⟨fun a => toLex (j, a), fun a₁ a₂ h => (Prod.mk.inj (congrArg ofLex h)).2⟩) := by
        ext p
        simp only [oddSlot, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
        constructor
        · intro hp
          exact ⟨(ofLex p).1, (ofLex p).2, hp, ofLex.injective rfl⟩
        · rintro ⟨j, a, ha, rfl⟩; exact ha
      rw [hpart, card_biUnion]
      · refine sum_congr rfl fun j _ => by simp
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_map.mp h1
        obtain ⟨_, _, heq⟩ := mem_map.mp h2
        exact hne (Prod.mk.inj (congrArg ofLex heq)).1.symm
    rw [hbij]
    have hsum : ∑ j : Fin s, (univ.filter fun a : Fin 3 => isOdd a (z a j) = true).card =
        ∑ _j : Fin s, 2 := sum_congr rfl fun j _ => hz j
    rw [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hBx_card : (oddBank x).card = 2 * s := (hcardBS x).symm.trans (hcard2s x hx)
  have hBy_card : (oddBank y).card = 2 * s := (hcardBS y).symm.trans (hcard2s y hy2)
  have hSx_card : (oddSlot x).card = 2 * s := hcard2s x hx
  have hSy_card : (oddSlot y).card = 2 * s := hcard2s y hy2
  let eBx := (oddBank x).orderEmbOfFin hBx_card
  let eBy := (oddBank y).orderEmbOfFin hBy_card
  let eSx := (oddSlot x).orderEmbOfFin hSx_card
  let eSy := (oddSlot y).orderEmbOfFin hSy_card
  -- Helper to extract the crossing permutation on `Fin (2 * s)` matching `crossingSign`.
  have mkCross : ∀ (z : SWord α (Fin s)) (hB : (oddBank z).card = 2 * s) (hS : (oddSlot z).card = 2 * s),
      ∃ σ : Perm (Fin (2 * s)), parity σ = crossingSign isOdd z ∧
        ∀ r : Fin (2 * s), ofLex ((oddBank z).orderEmbOfFin hB (σ r)) =
          ((ofLex ((oddSlot z).orderEmbOfFin hS r)).2, (ofLex ((oddSlot z).orderEmbOfFin hS r)).1) := by
    intro z hB hS
    unfold crossingSign
    dsimp only
    let eCast : Fin (oddBank z).card ≃ Fin (2 * s) := finCongr hB
    set σ₀ : Perm (Fin (oddBank z).card) := _
    refine ⟨eCast.symm.trans (σ₀.trans eCast), parity_conj_equiv eCast σ₀, fun r => ?_⟩
    have hspec : ∀ u : Fin (oddBank z).card,
        ofLex ((oddBank z).orderEmbOfFin rfl (σ₀ u)) =
          ((ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).2,
           (ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).1) :=
      fun u => Classical.choose_spec (by
        have hmem : toLex ((ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).2,
            (ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).1) ∈ oddBank z := by
          have hm := orderEmbOfFin_mem (oddSlot z) (hcardBS z) u
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩
        have hrg : toLex ((ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).2,
            (ofLex ((oddSlot z).orderEmbOfFin (hcardBS z) u)).1) ∈ Set.range ((oddBank z).orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]; exact hmem
        obtain ⟨t, ht⟩ := hrg
        exact ⟨t, congrArg ofLex ht⟩)
    have h1 := hspec (eCast.symm r)
    have hEqB : ∀ u : Fin (oddBank z).card,
        (oddBank z).orderEmbOfFin hB (eCast u) = (oddBank z).orderEmbOfFin rfl u := fun u => by
      have hgen : ∀ (n : ℕ) (hn : (oddBank z).card = n) (u : Fin (oddBank z).card),
          (oddBank z).orderEmbOfFin hn (finCongr hn u) = (oddBank z).orderEmbOfFin rfl u := by
        rintro _ rfl u; rfl
      exact hgen (2 * s) hB u
    have hEqS : ∀ u : Fin (oddBank z).card,
        (oddSlot z).orderEmbOfFin hS (eCast u) = (oddSlot z).orderEmbOfFin (hcardBS z) u := fun u => by
      have hgen : ∀ (n : ℕ) (h1 : (oddBank z).card = n) (h2 : (oddSlot z).card = n)
          (u : Fin (oddBank z).card),
          (oddSlot z).orderEmbOfFin h2 (finCongr h1 u) =
            (oddSlot z).orderEmbOfFin (hcardBS z) u := by
        rintro _ rfl h2 u; rfl
      exact hgen (2 * s) hB hS u
    simp only [Equiv.trans_apply, hEqB, h1, ← hEqS, Equiv.apply_symm_apply]
  obtain ⟨σx, hσx_par, hσx_spec⟩ := mkCross x hBx_card hSx_card
  obtain ⟨σy, hσy_par, hσy_spec⟩ := mkCross y hBy_card hSy_card
  -- Define τSlot : Perm (Fin (2 * s)) mapping (j, a) in oddSlot y to (π j, a) in oddSlot x.
  have hτSlot_ex : ∀ r : Fin (2 * s), ∃ t : Fin (2 * s),
      ofLex (eSx t) = (π (ofLex (eSy r)).1, (ofLex (eSy r)).2) := by
    intro r
    have hmem : toLex (π (ofLex (eSy r)).1, (ofLex (eSy r)).2) ∈ oddSlot x := by
      have hm := orderEmbOfFin_mem (oddSlot y) hSy_card r
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩
    have hrg : toLex (π (ofLex (eSy r)).1, (ofLex (eSy r)).2) ∈ Set.range eSx := by
      rw [range_orderEmbOfFin]; exact hmem
    obtain ⟨t, ht⟩ := hrg
    exact ⟨t, congrArg ofLex ht⟩
  let τSlotFun : Fin (2 * s) → Fin (2 * s) := fun r => Classical.choose (hτSlot_ex r)
  have hτSlot_spec : ∀ r, ofLex (eSx (τSlotFun r)) = (π (ofLex (eSy r)).1, (ofLex (eSy r)).2) :=
    fun r => Classical.choose_spec (hτSlot_ex r)
  have hτSlot_inj : Function.Injective τSlotFun := by
    intro r₁ r₂ heq
    apply eSy.injective
    have h := (hτSlot_spec r₁).symm.trans (congrArg (fun t => ofLex (eSx t)) heq |>.trans (hτSlot_spec r₂))
    simp only [Prod.mk.injEq] at h
    exact ofLex.injective (Prod.ext (π.injective h.1) h.2)
  let τSlot : Perm (Fin (2 * s)) :=
    Equiv.ofBijective τSlotFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτSlot_inj, rfl⟩)
  -- Define τBank : Perm (Fin (2 * s)) mapping (a, j) in oddBank y to (a, π j) in oddBank x.
  have hτBank_ex : ∀ r : Fin (2 * s), ∃ t : Fin (2 * s),
      ofLex (eBx t) = ((ofLex (eBy r)).1, π (ofLex (eBy r)).2) := by
    intro r
    have hmem : toLex ((ofLex (eBy r)).1, π (ofLex (eBy r)).2) ∈ oddBank x := by
      have hm := orderEmbOfFin_mem (oddBank y) hBy_card r
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩
    have hrg : toLex ((ofLex (eBy r)).1, π (ofLex (eBy r)).2) ∈ Set.range eBx := by
      rw [range_orderEmbOfFin]; exact hmem
    obtain ⟨t, ht⟩ := hrg
    exact ⟨t, congrArg ofLex ht⟩
  let τBankFun : Fin (2 * s) → Fin (2 * s) := fun r => Classical.choose (hτBank_ex r)
  have hτBank_spec : ∀ r, ofLex (eBx (τBankFun r)) = ((ofLex (eBy r)).1, π (ofLex (eBy r)).2) :=
    fun r => Classical.choose_spec (hτBank_ex r)
  have hτBank_inj : Function.Injective τBankFun := by
    intro r₁ r₂ heq
    apply eBy.injective
    have h := (hτBank_spec r₁).symm.trans (congrArg (fun t => ofLex (eBx t)) heq |>.trans (hτBank_spec r₂))
    simp only [Prod.mk.injEq] at h
    exact ofLex.injective (Prod.ext h.1 (π.injective h.2))
  let τBank : Perm (Fin (2 * s)) :=
    Equiv.ofBijective τBankFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτBank_inj, rfl⟩)
  -- Square commutativity: σx * τSlot = τBank * σy.
  have hsq : σx * τSlot = τBank * σy := by
    refine Equiv.ext fun r => ?_
    apply eBx.injective
    apply ofLex.injective
    change ofLex (eBx (σx (τSlotFun r))) = ofLex (eBx (τBankFun (σy r)))
    rw [hσx_spec, hτSlot_spec, hτBank_spec, hσy_spec]
  -- Identify τSlot with a conjugate of `blockPerm2 π`, hence `parity τSlot = 1`.
  have hτSlot_par : parity τSlot = 1 := by
    let eIdx : Fin s × Fin 2 ≃ Fin (2 * s) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        invFun := fun r => (⟨r.val / 2, by have := r.isLt; omega⟩, ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨j, b⟩ => Prod.ext (Fin.ext (by dsimp only; have := b.isLt; omega))
          (Fin.ext (by dsimp only; have := b.isLt; omega))
        right_inv := fun r => Fin.ext (by dsimp only; omega) }
    have hslot_eq : ∀ (z : SWord α (Fin s)) (hz : ∀ j, TwoOddAt isOdd z j) (hS : (oddSlot z).card = 2 * s),
        ∀ p : Fin s × Fin 2,
          (oddSlot z).orderEmbOfFin hS (eIdx p) =
            toLex (p.1, (univ.filter fun a : Fin 3 => isOdd a (z a p.1) = true).orderEmbOfFin (hz p.1) p.2) := by
      intro z hz hS
      let g : Fin (2 * s) → Lex (Fin s × Fin 3) := fun r =>
        let p := eIdx.symm r
        toLex (p.1, (univ.filter fun a : Fin 3 => isOdd a (z a p.1) = true).orderEmbOfFin (hz p.1) p.2)
      have hg_mono : StrictMono g := by
        intro r₁ r₂ hlt
        change toLex ((eIdx.symm r₁).1, _) < toLex ((eIdx.symm r₂).1, _)
        rw [Prod.Lex.lt_iff]
        have h1 : (eIdx.symm r₁).1.val = r₁.val / 2 := rfl
        have h2 : (eIdx.symm r₂).1.val = r₂.val / 2 := rfl
        by_cases hdiv : r₁.val / 2 < r₂.val / 2
        · left; exact hdiv
        · right
          have heq : (eIdx.symm r₁).1 = (eIdx.symm r₂).1 := Fin.ext (by omega)
          refine ⟨heq, ?_⟩
          have hmod : (eIdx.symm r₁).2 < (eIdx.symm r₂).2 := by
            change r₁.val % 2 < r₂.val % 2; omega
          have hsub : ∀ (j₁ j₂ : Fin s) (hj : j₁ = j₂) (b₁ b₂ : Fin 2), b₁ < b₂ →
              (univ.filter fun a : Fin 3 => isOdd a (z a j₁) = true).orderEmbOfFin (hz j₁) b₁ <
              (univ.filter fun a : Fin 3 => isOdd a (z a j₂) = true).orderEmbOfFin (hz j₂) b₂ := by
            rintro j _ rfl b₁ b₂ hb; exact ((univ.filter _).orderEmbOfFin (hz j)).strictMono hb
          exact hsub _ _ heq _ _ hmod
      have hg_mem : ∀ r, g r ∈ oddSlot z := by
        intro r
        have hm := orderEmbOfFin_mem (univ.filter fun a : Fin 3 => isOdd a (z a (eIdx.symm r).1) = true)
          (hz (eIdx.symm r).1) (eIdx.symm r).2
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩
      intro p
      have := orderEmbOfFin_eq_of_strictMono hS g hg_mono hg_mem (eIdx p)
      simpa [g] using this.symm
    have hτ_eq : τSlot = eIdx.symm.trans ((blockPerm2 π).trans eIdx) := by
      refine Equiv.ext fun r => ?_
      obtain ⟨p, rfl⟩ := eIdx.surjective r
      apply eSx.injective
      apply ofLex.injective
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change ofLex (eSx (τSlotFun (eIdx p))) = ofLex (eSx (eIdx (π p.1, p.2)))
      rw [hτSlot_spec, hslot_eq y hy2 hSy_card p, hslot_eq x hx hSx_card (π p.1, p.2)]
      simp only [ofLex_toLex, Prod.mk.injEq, true_and]
      rfl
    rw [hτ_eq, parity_conj_equiv, blockPerm2_parity]
  -- Identify τBank with a conjugate of the 3-block direct sum of `oddPermAux`, hence `parity τBank = sSign`.
  have hτBank_par : parity τBank = sSign isOdd x (fun _ => π) := by
    let k0 := (oddPos (isOdd 0) (x 0)).card
    let k1 := (oddPos (isOdd 1) (x 1)).card
    let k2 := (oddPos (isOdd 2) (x 2)).card
    have hcard_bank (z : SWord α (Fin s)) :
        (oddBank z).card = (oddPos (isOdd 0) (z 0)).card + (oddPos (isOdd 1) (z 1)).card +
          (oddPos (isOdd 2) (z 2)).card := by
      have hpart : oddBank z = univ.biUnion (fun a : Fin 3 =>
          (oddPos (isOdd a) (z a)).map
            ⟨fun j => toLex (a, j), fun j₁ j₂ h => (Prod.mk.inj (congrArg ofLex h)).2⟩) := by
        ext p
        simp only [oddBank, oddPos, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
        constructor
        · intro hp; exact ⟨(ofLex p).1, (ofLex p).2, hp, ofLex.injective rfl⟩
        · rintro ⟨a, j, hj, rfl⟩; exact hj
      rw [hpart, card_biUnion]
      · simp [Fin.sum_univ_three]
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_map.mp h1
        obtain ⟨_, _, heq⟩ := mem_map.mp h2
        exact hne (Prod.mk.inj (congrArg ofLex heq)).1.symm
    have hksum : k0 + k1 + k2 = 2 * s := (hcard_bank x).symm.trans hBx_card
    have hy0 : (oddPos (isOdd 0) (y 0)).card = k0 := oddPos_comp_card (isOdd 0) (x 0) π
    have hy1 : (oddPos (isOdd 1) (y 1)).card = k1 := oddPos_comp_card (isOdd 1) (x 1) π
    have hy2' : (oddPos (isOdd 2) (y 2)).card = k2 := oddPos_comp_card (isOdd 2) (x 2) π
    let eBlk : (Fin k0 ⊕ (Fin k1 ⊕ Fin k2)) ≃ Fin (2 * s) :=
      ((Equiv.sumCongr (Equiv.refl (Fin k0)) finSumFinEquiv).trans finSumFinEquiv).trans
        (finCongr (by omega : k0 + (k1 + k2) = 2 * s))
    have hblk_eq : ∀ (z : SWord α (Fin s)) (hB : (oddBank z).card = 2 * s)
        (h0 : (oddPos (isOdd 0) (z 0)).card = k0)
        (h1 : (oddPos (isOdd 1) (z 1)).card = k1)
        (h2 : (oddPos (isOdd 2) (z 2)).card = k2),
        ∀ u : Fin k0 ⊕ (Fin k1 ⊕ Fin k2),
          (oddBank z).orderEmbOfFin hB (eBlk u) =
            match u with
            | Sum.inl r => toLex ((0 : Fin 3), (oddPos (isOdd 0) (z 0)).orderEmbOfFin h0 r)
            | Sum.inr (Sum.inl r) => toLex ((1 : Fin 3), (oddPos (isOdd 1) (z 1)).orderEmbOfFin h1 r)
            | Sum.inr (Sum.inr r) => toLex ((2 : Fin 3), (oddPos (isOdd 2) (z 2)).orderEmbOfFin h2 r) := by
      intro z hB h0 h1 h2
      let g : Fin (2 * s) → Lex (Fin 3 × Fin s) := fun idx =>
        match eBlk.symm idx with
        | Sum.inl r => toLex ((0 : Fin 3), (oddPos (isOdd 0) (z 0)).orderEmbOfFin h0 r)
        | Sum.inr (Sum.inl r) => toLex ((1 : Fin 3), (oddPos (isOdd 1) (z 1)).orderEmbOfFin h1 r)
        | Sum.inr (Sum.inr r) => toLex ((2 : Fin 3), (oddPos (isOdd 2) (z 2)).orderEmbOfFin h2 r)
      have heBlk_val : ∀ u, (eBlk u).val =
          match u with
          | Sum.inl r => r.val
          | Sum.inr (Sum.inl r) => k0 + r.val
          | Sum.inr (Sum.inr r) => k0 + k1 + r.val := by
        rintro (r | r | r) <;> simp [eBlk, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, add_assoc]
      have hg_mono : StrictMono g := by
        intro idx₁ idx₂ hlt
        obtain ⟨u₁, rfl⟩ := eBlk.surjective idx₁
        obtain ⟨u₂, rfl⟩ := eBlk.surjective idx₂
        have hv : (eBlk u₁).val < (eBlk u₂).val := hlt
        rw [heBlk_val u₁, heBlk_val u₂] at hv
        simp only [g, Equiv.symm_apply_apply]
        rcases u₁ with r₁ | (r₁ | r₁) <;> rcases u₂ with r₂ | (r₂ | r₂) <;> dsimp only at hv
        · rw [Prod.Lex.lt_iff]; right
          exact ⟨rfl, ((oddPos (isOdd 0) (z 0)).orderEmbOfFin h0).strictMono (by exact hv)⟩
        · rw [Prod.Lex.lt_iff]; left; exact show (0 : Fin 3) < 1 by decide
        · rw [Prod.Lex.lt_iff]; left; exact show (0 : Fin 3) < 2 by decide
        · have := r₁.isLt; have := r₂.isLt; omega
        · rw [Prod.Lex.lt_iff]; right
          exact ⟨rfl, ((oddPos (isOdd 1) (z 1)).orderEmbOfFin h1).strictMono (by change r₁.val < r₂.val; omega)⟩
        · rw [Prod.Lex.lt_iff]; left; exact show (1 : Fin 3) < 2 by decide
        · have := r₁.isLt; have := r₂.isLt; omega
        · have := r₁.isLt; have := r₂.isLt; omega
        · rw [Prod.Lex.lt_iff]; right
          exact ⟨rfl, ((oddPos (isOdd 2) (z 2)).orderEmbOfFin h2).strictMono (by change r₁.val < r₂.val; omega)⟩
      have hg_mem : ∀ idx, g idx ∈ oddBank z := by
        intro idx
        obtain ⟨u, rfl⟩ := eBlk.surjective idx
        simp only [g, Equiv.symm_apply_apply]
        rcases u with r | (r | r)
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (orderEmbOfFin_mem _ h0 r)).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (orderEmbOfFin_mem _ h1 r)).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (orderEmbOfFin_mem _ h2 r)).2⟩
      intro u
      have := orderEmbOfFin_eq_of_strictMono hB g hg_mono hg_mem (eBlk u)
      simpa [g] using this.symm
    let p0 : Perm (Fin k0) := oddPermAux (isOdd 0) (x 0) π k0 rfl hy0
    let p1 : Perm (Fin k1) := oddPermAux (isOdd 1) (x 1) π k1 rfl hy1
    let p2 : Perm (Fin k2) := oddPermAux (isOdd 2) (x 2) π k2 rfl hy2'
    let pSum : Perm (Fin k0 ⊕ (Fin k1 ⊕ Fin k2)) := Equiv.sumCongr p0 (Equiv.sumCongr p1 p2)
    have hτ_eq : τBank = eBlk.symm.trans (pSum.trans eBlk) := by
      refine Equiv.ext fun idx => ?_
      obtain ⟨u, rfl⟩ := eBlk.surjective idx
      apply eBx.injective
      apply ofLex.injective
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change ofLex (eBx (τBankFun (eBlk u))) = ofLex (eBx (eBlk (pSum u)))
      rw [hτBank_spec, hblk_eq y hBy_card hy0 hy1 hy2' u]
      rcases u with r | (r | r)
      · change ((0 : Fin 3), π ((oddPos (isOdd 0) (y 0)).orderEmbOfFin hy0 r)) =
          ofLex (eBx (eBlk (Sum.inl (p0 r))))
        rw [hblk_eq x hBx_card rfl rfl rfl (Sum.inl (p0 r))]
        simp only [ofLex_toLex, Prod.mk.injEq, true_and]
        exact (oddPermAux_spec (isOdd 0) (x 0) π k0 rfl hy0 r).symm
      · change ((1 : Fin 3), π ((oddPos (isOdd 1) (y 1)).orderEmbOfFin hy1 r)) =
          ofLex (eBx (eBlk (Sum.inr (Sum.inl (p1 r)))))
        rw [hblk_eq x hBx_card rfl rfl rfl (Sum.inr (Sum.inl (p1 r)))]
        simp only [ofLex_toLex, Prod.mk.injEq, true_and]
        exact (oddPermAux_spec (isOdd 1) (x 1) π k1 rfl hy1 r).symm
      · change ((2 : Fin 3), π ((oddPos (isOdd 2) (y 2)).orderEmbOfFin hy2' r)) =
          ofLex (eBx (eBlk (Sum.inr (Sum.inr (p2 r)))))
        rw [hblk_eq x hBx_card rfl rfl rfl (Sum.inr (Sum.inr (p2 r)))]
        simp only [ofLex_toLex, Prod.mk.injEq, true_and]
        exact (oddPermAux_spec (isOdd 2) (x 2) π k2 rfl hy2' r).symm
    rw [hτ_eq, parity_conj_equiv, parity_sumCongr, parity_sumCongr]
    unfold sSign
    rw [Fin.prod_univ_three]
    change parity p0 * (parity p1 * parity p2) = _
    rw [oddSign_eq_aux (isOdd 0) (x 0) π k0 rfl hy0,
      oddSign_eq_aux (isOdd 1) (x 1) π k1 rfl hy1,
      oddSign_eq_aux (isOdd 2) (x 2) π k2 rfl hy2']
    ring
  have hpar := congrArg parity hsq
  rw [parity_mul, parity_mul, hσx_par, hσy_par, hτSlot_par, hτBank_par, mul_one] at hpar
  have hsqS : sSign isOdd x (fun _ => π) * sSign isOdd x (fun _ => π) = 1 := by
    unfold sSign
    rw [← prod_mul_distrib]
    exact prod_eq_one fun a _ => oddSign_mul_self (isOdd a) (x a) π
  calc
    crossingSign isOdd y
      = 1 * crossingSign isOdd y := (one_mul _).symm
    _ = (sSign isOdd x (fun _ => π) * sSign isOdd x (fun _ => π)) * crossingSign isOdd y := by rw [hsqS]
    _ = sSign isOdd x (fun _ => π) * (sSign isOdd x (fun _ => π) * crossingSign isOdd y) := by ring
    _ = sSign isOdd x (fun _ => π) * crossingSign isOdd x := by rw [← hpar]
    _ = crossingSign isOdd x * sSign isOdd x (fun _ => π) := by ring

/-- Passage from bank order to slot order on `SForm`: multiplies by `crossingSign`. -/
def toSlotOrder {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (f : SForm α (Fin s)) : SForm α (Fin s) :=
  fun x => crossingSign isOdd x * f x

theorem toSlotOrder_involution {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    (f : SForm α (Fin s)) :
    toSlotOrder isOdd (toSlotOrder isOdd f) = f := by
  funext x
  unfold toSlotOrder
  rw [← mul_assoc, crossingSign_mul_self, one_mul]

theorem toSlotOrder_dot {s : ℕ} {α : Fin 3 → Type} [∀ a, Fintype (α a)]
    (isOdd : ∀ a, α a → Bool) (f g : SForm α (Fin s)) :
    dot (toSlotOrder isOdd f) (toSlotOrder isOdd g) = dot f g := by
  have hconj (x : SWord α (Fin s)) : starRingEnd ℂ (crossingSign isOdd x) = crossingSign isOdd x := by
    unfold crossingSign parity; simp
  unfold dot toSlotOrder
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, hconj]
  calc
    crossingSign isOdd x * g x * (crossingSign isOdd x * starRingEnd ℂ (f x))
      = (crossingSign isOdd x * crossingSign isOdd x) * (g x * starRingEnd ℂ (f x)) := by ring
    _ = g x * starRingEnd ℂ (f x) := by rw [crossingSign_mul_self, one_mul]

/-- Unconditional Section 1 slot-order symmetry theorem: on two-odd slots, passing from bank
order to slot order via `crossingSign` converts any signed diagonal invariant (`sDiag`) into an
ordinary slot-symmetric tensor (`f_slot (sMove (fun _ => π) x) = f_slot x`). -/
theorem toSlotOrder_diag_symm {s : ℕ} {α : Fin 3 → Type} (isOdd : ∀ a, α a → Bool)
    {f : SForm α (Fin s)} (hdiag : sDiag isOdd univ f) (hsupp : TwoOddSupport isOdd f)
    (π : Perm (Fin s)) (x : SWord α (Fin s)) :
    toSlotOrder isOdd f (sMove (fun _ => π) x) = toSlotOrder isOdd f x := by
  have hfix := congrFun (hdiag π (fun j hj => (hj (mem_univ j)).elim)) x
  change sSign isOdd x (fun _ => π) * f (sMove (fun _ => π) x) = f x at hfix
  by_cases hfx : f x = 0
  · have hfy : f (sMove (fun _ => π) x) = 0 := by
      have hsq : sSign isOdd x (fun _ => π) * sSign isOdd x (fun _ => π) = 1 := by
        unfold sSign; rw [← prod_mul_distrib]
        exact prod_eq_one fun a _ => oddSign_mul_self (isOdd a) (x a) π
      have hne : sSign isOdd x (fun _ => π) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
      rw [hfx] at hfix
      exact (mul_eq_zero.mp hfix).resolve_left hne
    simp [toSlotOrder, hfx, hfy]
  · unfold toSlotOrder
    rw [crossingSign_sMove_diag isOdd (hsupp x hfx) π, mul_assoc, hfix]

end CrossingSign

section PrincipalPfaffian

/-- Recursive principal Pfaffian of a matrix `M : Fin m → Fin m → R` on index subset `S`:
`pfaffian M ∅ = 1`, and for `S.Nonempty` with `i0 = S.min' hS`,
`pfaffian M S = sum_{j in S.erase i0} (-1)^(#{k in S.erase i0 | k < j}) * M i0 j * pfaffian M ((S.erase i0).erase j)`.
Matches `pf(indices)` in `verify.py` verbatim. -/
def pfaffian {R : Type*} [CommRing R] {m : ℕ} (M : Fin m → Fin m → R) (S : Finset (Fin m)) : R :=
  if hS : S.Nonempty then
    let i₀ := S.min' hS
    let S' := S.erase i₀
    ∑ j ∈ S'.attach,
      (-1 : R) ^ (S'.filter fun k => k < j.val).card * M i₀ j.val *
        pfaffian M (S'.erase j.val)
  else 1
termination_by S.card
decreasing_by
  have h1 : (S'.erase j.val).card < S'.card := card_erase_lt_of_mem j.property
  have h2 : S'.card < S.card := card_erase_lt_of_mem (min'_mem S hS)
  exact h1.trans h2

theorem pfaffian_empty {R : Type*} [CommRing R] {m : ℕ} (M : Fin m → Fin m → R) :
    pfaffian M ∅ = 1 := by
  rw [pfaffian]
  simp

theorem pfaffian_nonempty {R : Type*} [CommRing R] {m : ℕ} (M : Fin m → Fin m → R)
    {S : Finset (Fin m)} (hS : S.Nonempty) :
    let i₀ := S.min' hS
    let S' := S.erase i₀
    pfaffian M S =
      ∑ j ∈ S', (-1 : R) ^ (S'.filter fun k => k < j).card * M i₀ j *
        pfaffian M (S'.erase j) := by
  intro i₀ S'
  conv_lhs => rw [pfaffian]
  rw [dite_eq_left hS]
  exact Finset.sum_attach S' (fun j => (-1 : R) ^ (S'.filter fun k => k < j).card * M i₀ j *
    pfaffian M (S'.erase j))

/-- Principal Pfaffian on a 2-element set `{i, j}` with `i < j` is the entry `M i j`. -/
theorem pfaffian_pair {R : Type*} [CommRing R] {m : ℕ} (M : Fin m → Fin m → R)
    {i j : Fin m} (hij : i < j) :
    pfaffian M ({i, j} : Finset (Fin m)) = M i j := by
  have hne : ({i, j} : Finset (Fin m)).Nonempty := ⟨i, by simp⟩
  rw [pfaffian_nonempty M hne]
  have hmin : ({i, j} : Finset (Fin m)).min' hne = i := by
    apply le_antisymm (min'_le _ _ (by simp))
    refine le_min' _ _ _ fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · rw [mem_singleton.mp hx]; exact hij.le
  have herase : ({i, j} : Finset (Fin m)).erase i = {j} := by
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxi, rfl | rfl⟩
      · exact (hxi rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hij.ne', Or.inr rfl⟩
  rw [hmin, herase, sum_singleton]
  have hflt : ({j} : Finset (Fin m)).filter (fun k => k < j) = ∅ := by
    ext x; simp; rintro rfl; exact le_rfl
  have her2 : ({j} : Finset (Fin m)).erase j = ∅ := by simp
  rw [hflt, her2, pfaffian_empty]
  simp

/-- Principal Pfaffian of odd size is zero. -/
theorem pfaffian_odd_card {R : Type*} [CommRing R] {m : ℕ} (M : Fin m → Fin m → R)
    (S : Finset (Fin m)) (hodd : S.card % 2 = 1) :
    pfaffian M S = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    rw [pfaffian_nonempty M hne]
    refine sum_eq_zero fun j hj => ?_
    have h1 : (S.erase (S.min' hne)).card = n - 1 := by
      rw [card_erase_of_mem (min'_mem S hne), hn]
    have h2 : ((S.erase (S.min' hne)).erase j).card = n - 2 := by
      rw [card_erase_of_mem hj, h1, Nat.sub_sub]
    have hn2 : 2 ≤ n := by
      have : 0 < (S.erase (S.min' hne)).card := card_pos.mpr ⟨j, hj⟩
      omega
    have hih := ih (n - 2) (by omega) ((S.erase (S.min' hne)).erase j) (by rw [h2]; omega) h2
    rw [hih, mul_zero]

/-- If every entry of `M` is a homogeneous polynomial of degree 1, then `pfaffian M S`
is homogeneous of degree `S.card / 2`. -/
theorem pfaffian_isHomogeneous {σ : Type*} {m : ℕ}
    {M : Fin m → Fin m → MvPolynomial σ ℂ}
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (S : Finset (Fin m)) :
    (pfaffian M S).IsHomogeneous (S.card / 2) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h0 : n = 0
    · have hS0 : S = ∅ := card_eq_zero.mp (hn.trans h0)
      subst hS0
      rw [pfaffian_empty]
      simpa [h0] using isHomogeneous_one σ ℂ
    · have hne : S.Nonempty := card_pos.mp (by omega)
      by_cases hodd : n % 2 = 1
      · rw [pfaffian_odd_card M S (by rw [hn]; exact hodd)]
        exact isHomogeneous_zero σ ℂ _
      · rw [pfaffian_nonempty M hne]
        refine IsHomogeneous.sum _ _ _ fun j hj => ?_
        have h1 : (S.erase (S.min' hne)).card = n - 1 := by
          rw [card_erase_of_mem (min'_mem S hne), hn]
        have h2 : ((S.erase (S.min' hne)).erase j).card = n - 2 := by
          rw [card_erase_of_mem hj, h1, Nat.sub_sub]
        have hih := ih (n - 2) (by omega) ((S.erase (S.min' hne)).erase j) h2
        have hsign : ((-1 : MvPolynomial σ ℂ) ^ ((S.erase (S.min' hne)).filter fun k => k < j).card).IsHomogeneous 0 := by
          have hC : ((-1 : MvPolynomial σ ℂ) ^ ((S.erase (S.min' hne)).filter fun k => k < j).card) =
              C ((-1 : ℂ) ^ ((S.erase (S.min' hne)).filter fun k => k < j).card) := by
            simp [map_pow]
          rw [hC]
          exact isHomogeneous_C σ _
        have hmul1 : (((-1 : MvPolynomial σ ℂ) ^ ((S.erase (S.min' hne)).filter fun k => k < j).card) *
            M (S.min' hne) j).IsHomogeneous 1 := by
          simpa using hsign.mul (hM (S.min' hne) j)
        have hmul2 := hmul1.mul hih
        have hdeg : 1 + (n - 2) / 2 = n / 2 := by omega
        rwa [hdeg] at hmul2

/-- Unconditional Section 1 degree-cap vanishing theorem:
if `F ⊆ Fin m` is the set of first-odd coordinates and `M i j = 0` whenever neither `i` nor `j`
belongs to `F` (second-second entries set to zero), then `pfaffian M S = 0` whenever
`2 * (S ∩ F).card < S.card`. -/
theorem restricted_pfaffian_eq_zero_of_gt {R : Type*} [CommRing R] {m : ℕ}
    (F : Finset (Fin m)) (M : Fin m → Fin m → R)
    (hzero : ∀ i j, i ∉ F → j ∉ F → M i j = 0)
    (S : Finset (Fin m)) (hgt : 2 * (S ∩ F).card < S.card) :
    pfaffian M S = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    rw [pfaffian_nonempty M hne]
    refine sum_eq_zero fun j hj => ?_
    let i₀ := S.min' hne
    let S' := S.erase i₀
    have hi₀S : i₀ ∈ S := min'_mem S hne
    have hjS : j ∈ S := erase_subset i₀ S hj
    have hji₀ : j ≠ i₀ := (mem_erase.mp hj).1
    by_cases hboth : i₀ ∉ F ∧ j ∉ F
    · rw [hzero i₀ j hboth.1 hboth.2, mul_zero, zero_mul]
    · -- At least one of i₀, j lies in S ∩ F, so removing {i₀, j} drops (S ∩ F).card by >= 1.
      have hdrop : ((S'.erase j) ∩ F).card + 1 ≤ (S ∩ F).card := by
        have hsub : (S'.erase j) ∩ F ⊆ S ∩ F :=
          inter_subset_inter_right ((erase_subset j S').trans (erase_subset i₀ S))
        rcases Classical.not_and_iff_not_or_not.mp hboth with hiF | hjF
        · push Not at hiF
          have hss : (S'.erase j) ∩ F ⊂ S ∩ F := by
            rw [ssubset_iff_of_subset hsub]
            exact ⟨i₀, mem_inter.mpr ⟨hi₀S, hiF⟩, fun h => (mem_erase.mp (mem_erase.mp (mem_inter.mp h).1).2).1 rfl⟩
          exact card_lt_card hss
        · push Not at hjF
          have hss : (S'.erase j) ∩ F ⊂ S ∩ F := by
            rw [ssubset_iff_of_subset hsub]
            exact ⟨j, mem_inter.mpr ⟨hjS, hjF⟩, fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl⟩
          exact card_lt_card hss
      have hcard' : (S'.erase j).card = n - 2 := by
        rw [card_erase_of_mem hj, card_erase_of_mem hi₀S, hn, Nat.sub_sub]
      have hgt' : 2 * ((S'.erase j) ∩ F).card < (S'.erase j).card := by omega
      have hih := ih (n - 2) (by omega) (S'.erase j) hgt' hcard'
      rw [hih, mul_zero]

/-- Corollary: when `F.card = 3 * Q` and second-second entries are zero, every nonzero principal
Pfaffian `pfaffian M S` has degree `S.card / 2 <= 3 * Q`. -/
theorem restricted_pfaffian_degree_le {R : Type*} [CommRing R] {m Q : ℕ}
    (F : Finset (Fin m)) (hF : F.card = 3 * Q) (M : Fin m → Fin m → R)
    (hzero : ∀ i j, i ∉ F → j ∉ F → M i j = 0)
    (S : Finset (Fin m)) (hne : pfaffian M S ≠ 0) :
    S.card / 2 ≤ 3 * Q := by
  by_contra hgt
  have h1 : 2 * (S ∩ F).card ≤ 2 * F.card :=
    Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)
  have h2 : 2 * (S ∩ F).card < S.card := by omega
  exact hne (restricted_pfaffian_eq_zero_of_gt F M hzero S h2)

/-- Ring homomorphisms commute with `pfaffian`. -/
theorem pfaffian_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    {m : ℕ} (M : Fin m → Fin m → R₁) (S : Finset (Fin m)) :
    φ (pfaffian M S) = pfaffian (fun i j => φ (M i j)) S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · rw [pfaffian_nonempty M hne, pfaffian_nonempty _ hne, map_sum]
      refine sum_congr rfl fun j hj => ?_
      have h1 : (S.erase (S.min' hne)).card = n - 1 := by
        rw [card_erase_of_mem (min'_mem S hne), hn]
      have h2 : ((S.erase (S.min' hne)).erase j).card = n - 2 := by
        rw [card_erase_of_mem hj, h1, Nat.sub_sub]
      have hn2 : 2 ≤ n := by
        have : 0 < (S.erase (S.min' hne)).card := card_pos.mpr ⟨j, hj⟩
        omega
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih (n - 2) (by omega) _ h2]
    · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst hS0
      rw [pfaffian_empty, pfaffian_empty, map_one]

/-- Unique third bank omitted by two banks `a < b` in `Fin 3`. -/
def missingBank (a b : Fin 3) : Fin 3 :=
  ⟨(3 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Smaller of the two banks different from missing bank `c`. -/
def lowBank (c : Fin 3) : Fin 3 :=
  if c = 0 then 1 else 0

/-- Larger of the two banks different from missing bank `c`. -/
def highBank (c : Fin 3) : Fin 3 :=
  if c = 2 then 1 else 2

theorem lowBank_lt_highBank (c : Fin 3) : lowBank c < highBank c := by
  fin_cases c <;> decide

theorem missingBank_low_high (c : Fin 3) : missingBank (lowBank c) (highBank c) = c := by
  fin_cases c <;> decide

theorem lowBank_missingBank {a b : Fin 3} (hab : a < b) : lowBank (missingBank a b) = a := by
  fin_cases a <;> fin_cases b <;> simp_all [lowBank, missingBank]

theorem highBank_missingBank {a b : Fin 3} (hab : a < b) : highBank (missingBank a b) = b := by
  fin_cases a <;> fin_cases b <;> simp_all [highBank, missingBank]

/-- Bank-ordered bijection `Fin 3 × OddLetter Q U ≃ Fin (3 * (Q + U))`. -/
def oddIdx (Q U : ℕ) : Fin 3 × OddLetter Q U ≃ Fin (3 * (Q + U)) :=
  { toFun := fun p => ⟨p.1.val * (Q + U) + (finSumFinEquiv p.2).val, by
      have h1 : p.1.val < 3 := p.1.isLt
      have h2 : (finSumFinEquiv p.2).val < Q + U := (finSumFinEquiv p.2).isLt
      nlinarith⟩
    invFun := fun r =>
      have hQU : 0 < Q + U := by have := r.isLt; omega
      (⟨r.val / (Q + U), (Nat.div_lt_iff_lt_mul hQU).mpr (by have := r.isLt; omega)⟩,
        finSumFinEquiv.symm ⟨r.val % (Q + U), Nat.mod_lt _ hQU⟩)
    left_inv := fun ⟨a, u⟩ => by
      have hQU : 0 < Q + U := by have := (finSumFinEquiv u).isLt; omega
      have hu : (finSumFinEquiv u).val < Q + U := (finSumFinEquiv u).isLt
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp only
        rw [mul_comm a.val (Q + U), Nat.mul_add_div hQU, Nat.div_eq_of_lt hu, add_zero]
      · dsimp only
        have hmod : (a.val * (Q + U) + (finSumFinEquiv u).val) % (Q + U) = (finSumFinEquiv u).val := by
          rw [mul_comm a.val (Q + U), Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
        have hfin : (⟨(a.val * (Q + U) + (finSumFinEquiv u).val) % (Q + U),
            Nat.mod_lt _ hQU⟩ : Fin (Q + U)) = finSumFinEquiv u := Fin.ext hmod
        rw [hfin, Equiv.symm_apply_apply]
    right_inv := fun r => by
      have hQU : 0 < Q + U := by have := r.isLt; omega
      refine Fin.ext ?_
      dsimp only
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [mul_comm]
      exact Nat.div_add_mod r.val (Q + U) }

theorem oddIdx_lt_of_bank_lt {Q U : ℕ} {a b : Fin 3} (hab : a < b) (u v : OddLetter Q U) :
    oddIdx Q U (a, u) < oddIdx Q U (b, v) := by
  change a.val * (Q + U) + (finSumFinEquiv u).val < b.val * (Q + U) + (finSumFinEquiv v).val
  have hu := (finSumFinEquiv u).isLt
  have hab' : a.val + 1 ≤ b.val := hab
  nlinarith

/-- Subset of first-odd indices in `Fin (3 * (Q + U))`, of exact cardinality `3 * Q`. -/
def firstOddIdx (Q U : ℕ) : Finset (Fin (3 * (Q + U))) :=
  univ.filter fun p => ((oddIdx Q U).symm p).2.isLeft = true

theorem firstOddIdx_card (Q U : ℕ) : (firstOddIdx Q U).card = 3 * Q := by
  let e : Fin 3 × Fin Q ↪ Fin (3 * (Q + U)) :=
    ⟨fun p => oddIdx Q U (p.1, Sum.inl p.2), fun p₁ p₂ h => by
      have ⟨h1, h2⟩ := Prod.mk.inj ((oddIdx Q U).injective h)
      exact Prod.ext h1 (Sum.inl.inj h2)⟩
  have heq : firstOddIdx Q U = univ.map e := by
    ext p
    simp only [firstOddIdx, mem_filter, mem_univ, true_and, mem_map, e]
    constructor
    · intro h
      rcases hu : ((oddIdx Q U).symm p).2 with q | u
      · refine ⟨(((oddIdx Q U).symm p).1, q), ?_⟩
        change oddIdx Q U (((oddIdx Q U).symm p).1, Sum.inl q) = p
        rw [← hu]
        exact (oddIdx Q U).apply_symm_apply p
      · simp [hu] at h
    · rintro ⟨⟨a, q⟩, rfl⟩
      change (((oddIdx Q U).symm (oddIdx Q U (a, Sum.inl q))).2).isLeft = true
      rw [Equiv.symm_apply_apply]
      rfl
  rw [heq, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Generalized two-odd slot variables with even dimension `w` and odd-pair predicate `allowed`. -/
abbrev SlotVar (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop) :=
  Fin 3 × {p : OddLetter Q U × OddLetter Q U // allowed p.1 p.2} × Fin w

/-- Full two-odd slot variables (all pairs between distinct banks) after even compression to `w`. -/
abbrev FullTwoOddVar (Q U : ℕ) :=
  SlotVar Q U (Q ^ 2 + 2 * Q * U) (fun _ _ => True)

/-- Actual Section 1 skew pencil matrix of size `3 * (Q + U)` with entries in
`(ℂ[SlotVar])[z_{c, e}]`: upper entry `∑ e, X_{ij, e} * z_{c, e}` across distinct banks when
`allowed u v`, zero within banks and on forbidden pairs, skew-symmetric below the diagonal. -/
def skewPencil (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (p q : Fin (3 * (Q + U))) :
    MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w allowed) ℂ) :=
  let a := ((oddIdx Q U).symm p).1
  let u := ((oddIdx Q U).symm p).2
  let b := ((oddIdx Q U).symm q).1
  let v := ((oddIdx Q U).symm q).2
  if a < b then
    if hal : allowed u v then
      ∑ e : Fin w, MvPolynomial.C (MvPolynomial.X (missingBank a b, ⟨(u, v), hal⟩, e)) *
        MvPolynomial.X (missingBank a b, e)
    else 0
  else if b < a then
    if hal : allowed v u then
      - ∑ e : Fin w, MvPolynomial.C (MvPolynomial.X (missingBank b a, ⟨(v, u), hal⟩, e)) *
        MvPolynomial.X (missingBank b a, e)
    else 0
  else 0

/-- Exact `z`-coefficient of the principal Pfaffian `pfaffian (skewPencil Q U w allowed) S`. -/
def pfaffianCoeff (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (S : Finset (Fin (3 * (Q + U)))) (α : (Fin 3 × Fin w) →₀ ℕ) :
    MvPolynomial (SlotVar Q U w allowed) ℂ :=
  (pfaffian (skewPencil Q U w allowed) S).coeff α

/-- Set of all `z`-coefficients of principal Pfaffians of `skewPencil Q U w allowed`. -/
def pfaffianGen (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop) :
    Set (MvPolynomial (SlotVar Q U w allowed) ℂ) :=
  {g | ∃ S α, g = pfaffianCoeff Q U w allowed S α}

/-- Concrete restricted Pfaffian generators (second-second entries zero) in `TwoOddVar Q U`. -/
def restrictedPfaffianGen (Q U : ℕ) : Set (MvPolynomial (TwoOddVar Q U) ℂ) :=
  pfaffianGen Q U (Q ^ 2 + 2 * Q * U) (fun u v => u.isLeft ∨ v.isLeft)

/-- Concrete full Pfaffian generators (all inter-bank odd pairs) in `FullTwoOddVar Q U`. -/
def fullPfaffianGen (Q U : ℕ) : Set (MvPolynomial (FullTwoOddVar Q U) ℂ) :=
  pfaffianGen Q U (Q ^ 2 + 2 * Q * U) (fun _ _ => True)

private theorem skewPencil_entry_z_hom (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop) (p q : Fin (3 * (Q + U))) :
    (skewPencil Q U w allowed p q).IsHomogeneous 1 := by
  unfold skewPencil
  dsimp only
  split_ifs
  · refine IsHomogeneous.sum _ _ _ fun e _ => ?_
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero _ _ _
  · refine IsHomogeneous.neg (IsHomogeneous.sum _ _ _ fun e _ => ?_)
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _

private theorem coeff_X_ite {σ R : Type*} [CommSemiring R] (i : σ) (m : σ →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff m = if Finsupp.single i 1 = m then 1 else 0 := by
  by_cases h : Finsupp.single i 1 = m
  · subst h; simp [MvPolynomial.X, coeff_monomial]
  · simp [MvPolynomial.X, coeff_monomial, h, Ne.symm h]

private theorem skewPencil_entry_X_hom (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop) (p q : Fin (3 * (Q + U)))
    (α : (Fin 3 × Fin w) →₀ ℕ) :
    ((skewPencil Q U w allowed p q).coeff α).IsHomogeneous 1 := by
  unfold skewPencil
  dsimp only
  split_ifs
  · rw [coeff_sum]
    refine IsHomogeneous.sum _ _ _ fun e _ => ?_
    rw [coeff_C_mul, coeff_X_ite]
    split_ifs
    · simpa using isHomogeneous_X ℂ _
    · rw [mul_zero]; exact isHomogeneous_zero _ _ _
  · rw [AddMonoidAlgebra.coeff_zero]; exact isHomogeneous_zero _ _ _
  · rw [← lcoeff_apply, map_neg, lcoeff_apply, coeff_sum]
    refine IsHomogeneous.neg (IsHomogeneous.sum _ _ _ fun e _ => ?_)
    rw [coeff_C_mul, coeff_X_ite]
    split_ifs
    · simpa using isHomogeneous_X ℂ _
    · rw [mul_zero]; exact isHomogeneous_zero _ _ _
  · rw [AddMonoidAlgebra.coeff_zero]; exact isHomogeneous_zero _ _ _
  · rw [AddMonoidAlgebra.coeff_zero]; exact isHomogeneous_zero _ _ _

/-- Every `z`-coefficient of `pfaffian (skewPencil Q U w allowed) S` is homogeneous of degree
`S.card / 2` in the slot variables `X`. -/
theorem pfaffianCoeff_isHomogeneous (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (S : Finset (Fin (3 * (Q + U)))) (α : (Fin 3 × Fin w) →₀ ℕ) :
    (pfaffianCoeff Q U w allowed S α).IsHomogeneous (S.card / 2) := by
  unfold pfaffianCoeff
  induction hn : S.card using Nat.strong_induction_on generalizing S α with
  | ind n ih =>
    by_cases h0 : n = 0
    · have hS0 : S = ∅ := card_eq_zero.mp (hn.trans h0)
      subst hS0
      rw [pfaffian_empty, coeff_one]
      split_ifs
      · simpa [h0] using isHomogeneous_one _ ℂ
      · exact isHomogeneous_zero _ _ _
    · by_cases hodd : n % 2 = 1
      · rw [pfaffian_odd_card _ S (by rw [hn]; exact hodd)]
        simp only [AddMonoidAlgebra.coeff_zero]
        exact isHomogeneous_zero _ _ _
      · have hne : S.Nonempty := card_pos.mp (by omega)
        rw [pfaffian_nonempty _ hne, coeff_sum]
        refine IsHomogeneous.sum _ _ _ fun j hj => ?_
        have h1 : (S.erase (S.min' hne)).card = n - 1 := by
          rw [card_erase_of_mem (min'_mem S hne), hn]
        have h2 : ((S.erase (S.min' hne)).erase j).card = n - 2 := by
          rw [card_erase_of_mem hj, h1, Nat.sub_sub]
        have hC : ((-1 : MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w allowed) ℂ)) ^
            ((S.erase (S.min' hne)).filter fun k => k < j).card) =
            MvPolynomial.C ((-1 : MvPolynomial (SlotVar Q U w allowed) ℂ) ^
              ((S.erase (S.min' hne)).filter fun k => k < j).card) := by
          simp [map_pow]
        rw [mul_assoc, hC, coeff_C_mul, coeff_mul]
        have hsign_hom : ((-1 : MvPolynomial (SlotVar Q U w allowed) ℂ) ^
            ((S.erase (S.min' hne)).filter fun k => k < j).card).IsHomogeneous 0 := by
          have : ((-1 : MvPolynomial (SlotVar Q U w allowed) ℂ) ^
              ((S.erase (S.min' hne)).filter fun k => k < j).card) =
              MvPolynomial.C ((-1 : ℂ) ^ ((S.erase (S.min' hne)).filter fun k => k < j).card) := by
            simp [map_pow]
          rw [this]; exact isHomogeneous_C _ _
        have hmul_hom : (∑ x ∈ antidiagonal α,
            (skewPencil Q U w allowed (S.min' hne) j).coeff x.1 *
              (pfaffian (skewPencil Q U w allowed) ((S.erase (S.min' hne)).erase j)).coeff x.2).IsHomogeneous (n / 2) := by
          refine IsHomogeneous.sum _ _ _ fun p _ => ?_
          have hA := skewPencil_entry_X_hom Q U w allowed (S.min' hne) j p.1
          have hB := ih (n - 2) (by omega) ((S.erase (S.min' hne)).erase j) p.2 h2
          have hAB := hA.mul hB
          have hdeg : 1 + (n - 2) / 2 = n / 2 := by omega
          rwa [hdeg] at hAB
        simpa using hsign_hom.mul hmul_hom

/-- Every nonzero `pfaffianCoeff Q U w allowed S α` has `z`-degree `α.degree = S.card / 2`. -/
theorem pfaffianCoeff_z_degree (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (S : Finset (Fin (3 * (Q + U)))) (α : (Fin 3 × Fin w) →₀ ℕ)
    (hne : pfaffianCoeff Q U w allowed S α ≠ 0) :
    α.degree = S.card / 2 := by
  have hhom : ∀ S' : Finset (Fin (3 * (Q + U))),
      (pfaffian (skewPencil Q U w allowed) S').IsHomogeneous (S'.card / 2) := by
    intro S'
    induction hn : S'.card using Nat.strong_induction_on generalizing S' with
    | ind n ih =>
      by_cases h0 : n = 0
      · have hS0 : S' = ∅ := card_eq_zero.mp (hn.trans h0)
        subst hS0; rw [pfaffian_empty]; simpa [h0] using isHomogeneous_one _ _
      · by_cases hodd : n % 2 = 1
        · rw [pfaffian_odd_card _ S' (by rw [hn]; exact hodd)]
          exact isHomogeneous_zero _ _ _
        · have hneS : S'.Nonempty := card_pos.mp (by omega)
          rw [pfaffian_nonempty _ hneS]
          refine IsHomogeneous.sum _ _ _ fun j hj => ?_
          have h1 : (S'.erase (S'.min' hneS)).card = n - 1 := by
            rw [card_erase_of_mem (min'_mem S' hneS), hn]
          have h2 : ((S'.erase (S'.min' hneS)).erase j).card = n - 2 := by
            rw [card_erase_of_mem hj, h1, Nat.sub_sub]
          have hsign : ((-1 : MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w allowed) ℂ)) ^
              ((S'.erase (S'.min' hneS)).filter fun k => k < j).card).IsHomogeneous 0 := by
            have : ((-1 : MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w allowed) ℂ)) ^
                ((S'.erase (S'.min' hneS)).filter fun k => k < j).card) =
                MvPolynomial.C ((-1 : MvPolynomial (SlotVar Q U w allowed) ℂ) ^
                  ((S'.erase (S'.min' hneS)).filter fun k => k < j).card) := by simp [map_pow]
            rw [this]; exact isHomogeneous_C _ _
          have hmul := (hsign.mul (skewPencil_entry_z_hom Q U w allowed (S'.min' hneS) j)).mul
            (ih (n - 2) (by omega) _ h2)
          have hdeg : 0 + 1 + (n - 2) / 2 = n / 2 := by omega
          rwa [hdeg] at hmul
  rw [Finsupp.degree_eq_weight_one]
  exact hhom S hne

/-- Unconditional degree bound `<= 3 * Q` for every nonzero restricted Pfaffian coefficient. -/
theorem restrictedPfaffianCoeff_degree_le (Q U w : ℕ)
    (S : Finset (Fin (3 * (Q + U)))) (α : (Fin 3 × Fin w) →₀ ℕ)
    (hne : pfaffianCoeff Q U w (fun u v => u.isLeft ∨ v.isLeft) S α ≠ 0) :
    S.card / 2 ≤ 3 * Q := by
  have hpf_ne : pfaffian (skewPencil Q U w (fun u v => u.isLeft ∨ v.isLeft)) S ≠ 0 :=
    fun h0 => hne (by simp [pfaffianCoeff, h0])
  refine restricted_pfaffian_degree_le (firstOddIdx Q U) (firstOddIdx_card Q U) _ ?_ S hpf_ne
  intro p q hp hq
  have hp' : ((oddIdx Q U).symm p).2.isLeft = false := by
    have : ¬ ((oddIdx Q U).symm p).2.isLeft = true := fun h => hp (mem_filter.mpr ⟨mem_univ _, h⟩)
    cases hv : ((oddIdx Q U).symm p).2.isLeft <;> simp [hv] at this ⊢
  have hq' : ((oddIdx Q U).symm q).2.isLeft = false := by
    have : ¬ ((oddIdx Q U).symm q).2.isLeft = true := fun h => hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    cases hv : ((oddIdx Q U).symm q).2.isLeft <;> simp [hv] at this ⊢
  unfold skewPencil
  simp [hp', hq']

/-- Degree-1 principal Pfaffian coefficients supply every individual slot variable `X v`. -/
theorem var_mem_pfaffianGen (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (v : SlotVar Q U w allowed) :
    (MvPolynomial.X v : MvPolynomial (SlotVar Q U w allowed) ℂ) ∈ pfaffianGen Q U w allowed := by
  rcases v with ⟨c, ⟨⟨u₁, u₂⟩, hal⟩, e⟩
  let p := oddIdx Q U (lowBank c, u₁)
  let q := oddIdx Q U (highBank c, u₂)
  have hpq : p < q := oddIdx_lt_of_bank_lt (lowBank_lt_highBank c) u₁ u₂
  refine ⟨{p, q}, Finsupp.single (c, e) 1, ?_⟩
  unfold pfaffianCoeff
  rw [pfaffian_pair _ hpq]
  unfold skewPencil
  simp only [p, q, Equiv.symm_apply_apply, lowBank_lt_highBank c, ite_true, hal, dite_true,
    missingBank_low_high c, coeff_sum, coeff_C_mul]
  rw [sum_eq_single e]
  · simp [MvPolynomial.coeff_X]
  · intro e' _ hne
    rw [coeff_X_ite]
    have hne' : ¬ (Finsupp.single (c, e') 1 : (Fin 3 × Fin w) →₀ ℕ) = Finsupp.single (c, e) 1 := by
      intro heq
      have := DFunLike.congr_fun heq (c, e')
      simp [hne.symm] at this
    simp [hne']
  · intro h; exact (h (mem_univ e)).elim

/-- Embedding of allowed slot variables into full inter-bank slot variables (zero on forbidden). -/
def embedAllowed (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop) :
    MvPolynomial (SlotVar Q U w allowed) ℂ →ₐ[ℂ]
      MvPolynomial (SlotVar Q U w (fun _ _ => True)) ℂ :=
  aeval fun v => MvPolynomial.X (v.1, ⟨v.2.1.val, trivial⟩, v.2.2)

/-- Specialization setting forbidden (second-second) variables to `0` and keeping allowed ones. -/
def restrictAllowed (Q U w : ℕ) (allowed : OddLetter Q U → OddLetter Q U → Prop) :
    MvPolynomial (SlotVar Q U w (fun _ _ => True)) ℂ →ₐ[ℂ]
      MvPolynomial (SlotVar Q U w allowed) ℂ :=
  aeval fun v =>
    if h : allowed v.2.1.val.1 v.2.1.val.2 then MvPolynomial.X (v.1, ⟨v.2.1.val, h⟩, v.2.2) else 0

theorem restrictAllowed_embedAllowed (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (f : MvPolynomial (SlotVar Q U w allowed) ℂ) :
    restrictAllowed Q U w allowed (embedAllowed Q U w allowed f) = f := by
  have hcomp : (restrictAllowed Q U w allowed).comp (embedAllowed Q U w allowed) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro v
    change restrictAllowed Q U w allowed (embedAllowed Q U w allowed (MvPolynomial.X v)) =
      MvPolynomial.X v
    simp only [embedAllowed, restrictAllowed, aeval_X, dite_eq_left v.2.1.property]
  exact congrArg (fun φ => φ f) hcomp

theorem embedAllowed_isHomogeneous (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop) {s : ℕ}
    {f : MvPolynomial (SlotVar Q U w allowed) ℂ} (hf : f.IsHomogeneous s) :
    (embedAllowed Q U w allowed f).IsHomogeneous s := by
  unfold embedAllowed
  let g : SlotVar Q U w allowed → MvPolynomial (SlotVar Q U w (fun _ _ => True)) ℂ :=
    fun v => MvPolynomial.X (v.1, ⟨v.2.1.val, trivial⟩, v.2.2)
  change (MvPolynomial.aeval g f).IsHomogeneous s
  simpa only [one_mul] using aeval_homogeneous_isHomogeneous (g := g) (fun v => isHomogeneous_X ℂ _) hf

/-- Setting forbidden entries to zero maps every full Pfaffian coefficient to the corresponding
restricted Pfaffian coefficient. -/
theorem restrictAllowed_pfaffianCoeff (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop)
    (S : Finset (Fin (3 * (Q + U)))) (α : (Fin 3 × Fin w) →₀ ℕ) :
    restrictAllowed Q U w allowed (pfaffianCoeff Q U w (fun _ _ => True) S α) =
      pfaffianCoeff Q U w allowed S α := by
  unfold pfaffianCoeff
  let φ : MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w (fun _ _ => True)) ℂ) →+*
      MvPolynomial (Fin 3 × Fin w) (MvPolynomial (SlotVar Q U w allowed) ℂ) :=
    MvPolynomial.map (restrictAllowed Q U w allowed).toRingHom
  have hM : ∀ p q, φ (skewPencil Q U w (fun _ _ => True) p q) = skewPencil Q U w allowed p q := by
    intro p q
    set a := ((oddIdx Q U).symm p).1
    set u := ((oddIdx Q U).symm p).2
    set b := ((oddIdx Q U).symm q).1
    set v := ((oddIdx Q U).symm q).2
    unfold skewPencil
    dsimp only
    by_cases h1 : a < b
    · rw [ite_eq_left h1, ite_eq_left h1, dite_eq_left trivial]
      by_cases h2 : allowed u v
      · rw [dite_eq_left h2, map_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [map_mul, map_C, map_X]
        congr 1; congr 1
        change restrictAllowed Q U w allowed (MvPolynomial.X (missingBank a b, ⟨(u, v), trivial⟩, e)) = _
        unfold restrictAllowed
        rw [aeval_X]
        dsimp only
        rw [dite_eq_left h2]
      · rw [dite_eq_right h2, map_sum]
        refine sum_eq_zero fun e _ => ?_
        rw [map_mul, map_C]
        have h0 : (restrictAllowed Q U w allowed).toRingHom
            (MvPolynomial.X (missingBank a b, ⟨(u, v), trivial⟩, e)) = 0 := by
          change restrictAllowed Q U w allowed _ = 0
          simp only [restrictAllowed, aeval_X, dite_eq_right h2]
        rw [h0, map_zero, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h3 : b < a
      · rw [ite_eq_left h3, ite_eq_left h3, dite_eq_left trivial]
        by_cases h4 : allowed v u
        · rw [dite_eq_left h4, map_neg, map_sum]
          congr 1
          refine sum_congr rfl fun e _ => ?_
          rw [map_mul, map_C, map_X]
          congr 1; congr 1
          change restrictAllowed Q U w allowed (MvPolynomial.X (missingBank b a, ⟨(v, u), trivial⟩, e)) = _
          unfold restrictAllowed
          rw [aeval_X]
          dsimp only
          rw [dite_eq_left h4]
        · rw [dite_eq_right h4, map_neg, map_sum]
          rw [sum_eq_zero, neg_zero]
          intro e _
          rw [map_mul, map_C]
          have h0 : (restrictAllowed Q U w allowed).toRingHom
              (MvPolynomial.X (missingBank b a, ⟨(v, u), trivial⟩, e)) = 0 := by
            change restrictAllowed Q U w allowed _ = 0
            simp only [restrictAllowed, aeval_X, dite_eq_right h4]
          rw [h0, map_zero, zero_mul]
      · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
  have hpf := pfaffian_map φ (skewPencil Q U w (fun _ _ => True)) S
  have hMfun : (fun p q => φ (skewPencil Q U w (fun _ _ => True) p q)) = skewPencil Q U w allowed := by
    funext p q; exact hM p q
  rw [hMfun] at hpf
  have hc := congrArg (fun P => P.coeff α) hpf
  simpa [φ, coeff_map] using hc

theorem restrictAllowed_prodSpan (Q U w : ℕ)
    (allowed : OddLetter Q U → OddLetter Q U → Prop) {r : ℕ}
    {p : MvPolynomial (SlotVar Q U w (fun _ _ => True)) ℂ}
    (hp : p ∈ ProdSpan (pfaffianGen Q U w (fun _ _ => True)) r) :
    restrictAllowed Q U w allowed p ∈ ProdSpan (pfaffianGen Q U w allowed) r := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hp
  rintro _ ⟨L, hlen, hmem, rfl⟩
  rw [map_list_prod]
  refine mem_prodSpan_of_list (L.map (restrictAllowed Q U w allowed)) (by simpa using hlen) ?_
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨S, α, rfl⟩ := hmem g₀ hg₀
  exact ⟨S, α, restrictAllowed_pfaffianCoeff Q U w allowed S α⟩

/-- Finiteness of nonzero restricted Pfaffian generators: there exists a finite indexed family
`G : Fin M → MvPolynomial (TwoOddVar Q U) ℂ` of homogeneous generators of degrees `<= 3 * Q`
having the exact same `ProdSpan` as `restrictedPfaffianGen Q U`. -/
theorem restrictedPfaffianGen_finite_family (Q U : ℕ) :
    ∃ (M : ℕ) (G : Fin M → MvPolynomial (TwoOddVar Q U) ℂ) (d : Fin M → ℕ),
      (∀ i, (G i).IsHomogeneous (d i)) ∧
      (∀ i, d i ≤ 3 * Q) ∧
      (∀ i, G i ∈ restrictedPfaffianGen Q U) ∧
      (∀ g ∈ restrictedPfaffianGen Q U, g ≠ 0 → g ∈ Set.range G) := by
  let w := Q ^ 2 + 2 * Q * U
  let Idx := Σ S : Finset (Fin (3 * (Q + U))), {α : (Fin 3 × Fin w) →₀ ℕ // α.degree = S.card / 2}
  have hfin : ∀ S : Finset (Fin (3 * (Q + U))),
      Finite {α : (Fin 3 × Fin w) →₀ ℕ // α.degree = S.card / 2} := by
    intro S
    have hinj : Function.Injective (fun α : {α : (Fin 3 × Fin w) →₀ ℕ // α.degree = S.card / 2} =>
        (fun i : Fin 3 × Fin w => (⟨α.val i, by
          have hle : α.val i ≤ α.val.degree := by
            rw [Finsupp.degree_eq_sum]
            exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega⟩ : Fin (S.card / 2 + 1)))) := by
      intro a b hab
      apply Subtype.ext; ext i
      exact congrArg Fin.val (congrFun hab i)
    exact Finite.of_injective _ hinj
  let : ∀ S : Finset (Fin (3 * (Q + U))),
      Finite {α : (Fin 3 × Fin w) →₀ ℕ // α.degree = S.card / 2} := hfin
  have : Finite Idx := inferInstance
  let : Fintype Idx := Fintype.ofFinite Idx
  let active : Finset Idx := univ.filter fun p => p.1.card / 2 ≤ 3 * Q
  let M := active.card
  let e : Fin M ≃ active := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
  let G : Fin M → MvPolynomial (TwoOddVar Q U) ℂ := fun i =>
    pfaffianCoeff Q U w (fun u v => u.isLeft ∨ v.isLeft) (e i).val.1 (e i).val.2.val
  let d : Fin M → ℕ := fun i => (e i).val.1.card / 2
  refine ⟨M, G, d, fun i => pfaffianCoeff_isHomogeneous Q U w _ _ _,
    fun i => (mem_filter.mp (e i).property).2,
    fun i => ⟨(e i).val.1, (e i).val.2.val, rfl⟩, ?_⟩
  rintro g ⟨S, α, rfl⟩ hne
  have hdegα : α.degree = S.card / 2 := pfaffianCoeff_z_degree Q U w _ S α hne
  have hdeg3Q : S.card / 2 ≤ 3 * Q := restrictedPfaffianCoeff_degree_le Q U w S α hne
  let idx : Idx := ⟨S, ⟨α, hdegα⟩⟩
  have hmem : idx ∈ active := mem_filter.mpr ⟨mem_univ _, hdeg3Q⟩
  refine ⟨e.symm ⟨idx, hmem⟩, ?_⟩
  change pfaffianCoeff Q U w (fun u v => u.isLeft ∨ v.isLeft) (e (e.symm ⟨idx, hmem⟩)).val.1
    (e (e.symm ⟨idx, hmem⟩)).val.2.val = _
  rw [Equiv.apply_symm_apply]

end PrincipalPfaffian

section OddDegCapAndStrictRatio

/-- Degree cap in individual odd coordinates: for a coordinate weight `wt : σ → α → ℕ`
(counting how many times odd coordinate `v : α` appears in variable `x : σ`), every monomial
in `f.support` has total `v`-weight at most `D`. -/
def HasCoordDegCap {σ α : Type*} [Fintype σ] (wt : σ → α → ℕ) (D : ℕ)
    (f : MvPolynomial σ ℂ) : Prop :=
  ∀ γ ∈ f.support, ∀ v : α, ∑ x : σ, γ x * wt x v ≤ D

/-- Coordinate degree cap scales linearly under powers: `HasCoordDegCap wt D f -> HasCoordDegCap wt (k*D) (f^k)`. -/
theorem hasCoordDegCap_mul {σ α : Type*} [Fintype σ] (wt : σ → α → ℕ) {D₁ D₂ : ℕ}
    {f₁ f₂ : MvPolynomial σ ℂ} (h₁ : HasCoordDegCap wt D₁ f₁) (h₂ : HasCoordDegCap wt D₂ f₂) :
    HasCoordDegCap wt (D₁ + D₂) (f₁ * f₂) := by
  intro γ hγ v
  have hne : (f₁ * f₂).coeff γ ≠ 0 := mem_support_iff.mp hγ
  rw [coeff_mul] at hne
  obtain ⟨p, hp, hterm⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hp1 : p.1 ∈ f₁.support := mem_support_iff.mpr (left_ne_zero_of_mul hterm)
  have hp2 : p.2 ∈ f₂.support := mem_support_iff.mpr (right_ne_zero_of_mul hterm)
  have hadd : p.1 + p.2 = γ := Finset.mem_antidiagonal.mp hp
  have hsplit : ∑ x : σ, γ x * wt x v =
      (∑ x : σ, p.1 x * wt x v) + (∑ x : σ, p.2 x * wt x v) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← hadd]
    change (p.1 x + p.2 x) * wt x v = _
    ring
  rw [hsplit]
  exact Nat.add_le_add (h₁ p.1 hp1 v) (h₂ p.2 hp2 v)

theorem hasCoordDegCap_pow {σ α : Type*} [Fintype σ] (wt : σ → α → ℕ) {D : ℕ}
    {f : MvPolynomial σ ℂ} (hf : HasCoordDegCap wt D f) (k : ℕ) :
    HasCoordDegCap wt (k * D) (f ^ k) := by
  induction k with
  | zero =>
    intro γ hγ v
    have hγ0 : γ = 0 := by
      rw [pow_zero] at hγ
      have hne : (1 : MvPolynomial σ ℂ).coeff γ ≠ 0 := mem_support_iff.mp hγ
      by_contra h
      rw [coeff_one, ite_eq_right h] at hne
      exact hne rfl
    subst hγ0
    simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasCoordDegCap_mul wt ih hf

/-- Strict fixed-ratio bound below `2` (Theorem A of `cubic-secant-equation-threshold-and-directional-budgets`):
for every fixed `K > 0`, there exist `L < 2` and `d₀` such that `W(p, d) <= L * d`
for all `d >= d₀` and `p <= K * d`. -/
def StrictFixedRatioBound : Prop :=
  ∀ K : ℝ, 0 < K → ∃ L : ℝ, L < 2 ∧ ∃ d₀ : ℕ,
    ∀ d : ℕ, d₀ ≤ d → ∀ p : ℕ, (p : ℝ) ≤ K * (d : ℝ) →
      (SecantThreshold.W p d : ℝ) ≤ L * (d : ℝ)

/-- Unconditional asymptotic step of Section 1: given `StrictFixedRatioBound` and fixed
positive integers `D, s` and `w : ℕ`, there exists `k >= 1` such that
`W(k * s, k * D + w) < 2 * k * D`. -/
theorem exists_large_power_strict_ratio (hSFR : StrictFixedRatioBound)
    {D s : ℕ} (hD : 0 < D) (hs : 0 < s) (w : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ SecantThreshold.W (k * s) (k * D + w) < 2 * k * D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨L, hL2, d₀, hbound⟩ := hSFR ((s : ℝ) / (D : ℝ)) (div_pos hs' hD')
  have hgap : 0 < (2 - L) * (D : ℝ) := mul_pos (by linarith) hD'
  let M : ℝ := max 0 L * (w : ℝ) / ((2 - L) * (D : ℝ))
  let k : ℕ := max 1 (max d₀ (⌈M⌉₊ + 1))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkd₀ : d₀ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkM : M < (k : ℝ) := by
    have h1 : ⌈M⌉₊ + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (⌈M⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    have h3 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    linarith
  have hd_ge : d₀ ≤ k * D + w := by
    have : k ≤ k * D := Nat.le_mul_of_pos_right k hD
    omega
  have hp_le : ((k * s : ℕ) : ℝ) ≤ ((s : ℝ) / (D : ℝ)) * ((k * D + w : ℕ) : ℝ) := by
    push_cast
    have hw : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
    have : (s : ℝ) / (D : ℝ) * ((k : ℝ) * (D : ℝ) + (w : ℝ)) =
        (k : ℝ) * (s : ℝ) + ((s : ℝ) / (D : ℝ)) * (w : ℝ) := by
      field_simp
    rw [this]
    have hnn : 0 ≤ (s : ℝ) / (D : ℝ) * (w : ℝ) := by positivity
    linarith
  have hW := hbound (k * D + w) hd_ge (k * s) hp_le
  have hstrict : L * ((k * D + w : ℕ) : ℝ) < (2 * k * D : ℕ) := by
    push_cast
    have hmul := (div_lt_iff₀ hgap).mp hkM
    have hLw : L * (w : ℝ) ≤ max 0 L * (w : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 L) (Nat.cast_nonneg w)
    linarith
  refine ⟨k, hk1, ?_⟩
  have hltR : (SecantThreshold.W (k * s) (k * D + w) : ℝ) < ((2 * k * D : ℕ) : ℝ) :=
    lt_of_le_of_lt hW hstrict
  exact_mod_cast hltR

/-- Narrow representation-theoretic bridge for Section 1:
if a degree-`k*s` power `f^k` of a two-odd homogeneous polynomial with odd degree cap `D`
fails to belong to `V_{2*k*D}`, then its nonzero orthogonal projection onto `V_{2*k*D}^perp`
realizes a nonzero ordinary diagonal invariant in dimension `<= k*D + w` killed by all
partitions of at most `2*k*D` blocks, forcing `2 * k * D < W(k * s, k * D + w)`. -/
structure TwoOddSpectralBridge (Q U D s : ℕ) (G : Set (MvPolynomial (TwoOddVar Q U) ℂ))
    (f : MvPolynomial (TwoOddVar Q U) ℂ) : Prop where
  ortho_realization : ∀ k : ℕ, 1 ≤ k →
    f ^ k ∉ ProdSpan G (2 * k * D) →
    2 * k * D < SecantThreshold.W (k * s) (k * D + (Q ^ 2 + 2 * Q * U))

/-- Full Section 1 Eq. (2) span theorem:
combining `StrictFixedRatioBound`, `TwoOddSpectralBridge`, and our unconditional
`pfaffian_span_cost_reduction` (Noether normalization + Frobenius ideal-power theorem +
homogenization/dehomogenization) proves `f` lies in `ProdSpan` with cost at most
`2 * D + (3 * Q - 1) * (3 * w^2 + 1)`. -/
theorem two_odd_pfaffian_cost_bound {M Q U D s : ℕ}
    (hQ : 1 ≤ Q) (hD : 0 < D) (hs : 0 < s)
    {G : Fin M → MvPolynomial (TwoOddVar Q U) ℂ} {d : Fin M → ℕ}
    (hG : ∀ i : Fin M, (G i).IsHomogeneous (d i))
    (hd : ∀ i : Fin M, d i ≤ 3 * Q)
    {f : MvPolynomial (TwoOddVar Q U) ℂ} (hfhom : f.IsHomogeneous s)
    (hSFR : StrictFixedRatioBound)
    (hBridge : TwoOddSpectralBridge Q U D s (Set.range G) f) :
    f ∈ ProdSpan (Set.range G ∪ Set.range (X : TwoOddVar Q U → MvPolynomial (TwoOddVar Q U) ℂ))
      (2 * D + (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1)) := by
  obtain ⟨k, hk1, hWlt⟩ := exists_large_power_strict_ratio hSFR hD hs (Q ^ 2 + 2 * Q * U)
  have hpow : f ^ k ∈ ProdSpan (Set.range G) (2 * k * D) := by
    by_contra hnot
    have hgt := hBridge.ortho_realization k hk1 hnot
    omega
  exact pfaffian_span_cost_reduction hQ hk1 (twoOddVar_card Q U) hG hd hfhom hpow

/-- Full Section 1 Eq. (2) span theorem on concrete skew-pencil Pfaffian generators:
starting from the full inter-bank Pfaffian span `fullPfaffianGen Q U`, specializing second-second
entries to zero (`restrictAllowed`), and applying our unconditional degree cap `<= 3 * Q` +
Noether normalization + Frobenius ideal-power reduction yields membership in
`ProdSpan (restrictedPfaffianGen Q U) (2 * D + (3 * Q - 1) * (3 * w^2 + 1))`. -/
theorem two_odd_pfaffian_span_bound {Q U D s : ℕ}
    (hQ : 1 ≤ Q) (hD : 0 < D) (hs : 0 < s)
    {f : MvPolynomial (TwoOddVar Q U) ℂ} (hfhom : f.IsHomogeneous s)
    (hSFR : StrictFixedRatioBound)
    (hFull : ∀ k : ℕ, 1 ≤ k →
      (embedAllowed Q U (Q ^ 2 + 2 * Q * U) (fun u v => u.isLeft ∨ v.isLeft) f) ^ k ∉
        ProdSpan (fullPfaffianGen Q U) (2 * k * D) →
      2 * k * D < SecantThreshold.W (k * s) (k * D + (Q ^ 2 + 2 * Q * U))) :
    f ∈ ProdSpan (restrictedPfaffianGen Q U)
      (2 * D + (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1)) := by
  obtain ⟨k, hk1, hWlt⟩ := exists_large_power_strict_ratio hSFR hD hs (Q ^ 2 + 2 * Q * U)
  have hpow_full :
      (embedAllowed Q U (Q ^ 2 + 2 * Q * U) (fun u v => u.isLeft ∨ v.isLeft) f) ^ k ∈
        ProdSpan (fullPfaffianGen Q U) (2 * k * D) := by
    by_contra hnot
    have hgt := hFull k hk1 hnot
    omega
  have hpow_rest : f ^ k ∈ ProdSpan (restrictedPfaffianGen Q U) (2 * k * D) := by
    have h := restrictAllowed_prodSpan Q U (Q ^ 2 + 2 * Q * U) (fun u v => u.isLeft ∨ v.isLeft) hpow_full
    rwa [map_pow, restrictAllowed_embedAllowed] at h
  obtain ⟨M, G, d, hGhom, hGdeg, hGsub, hGcov⟩ := restrictedPfaffianGen_finite_family Q U
  have hpow_G : f ^ k ∈ ProdSpan (Set.range G) (2 * k * D) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun _ _ _ => Submodule.smul_mem _ _) hpow_rest
    rintro _ ⟨L, hlen, hmem, rfl⟩
    by_cases h0 : ∃ g ∈ L, g = 0
    · obtain ⟨g, hgL, rfl⟩ := h0
      rw [List.prod_eq_zero hgL]
      exact Submodule.zero_mem _
    · push Not at h0
      exact mem_prodSpan_of_list L hlen fun g hg => hGcov g (hmem g hg) (h0 g hg)
  have hred := pfaffian_span_cost_reduction hQ hk1 (twoOddVar_card Q U) hGhom hGdeg hfhom hpow_G
  refine prodSpan_mono ?_ le_rfl hred
  rintro g (⟨i, rfl⟩ | ⟨v, rfl⟩)
  · exact hGsub i
  · exact var_mem_pfaffianGen Q U (Q ^ 2 + 2 * Q * U) (fun u v => u.isLeft ∨ v.isLeft) v

end OddDegCapAndStrictRatio

end SecantAboveThree
