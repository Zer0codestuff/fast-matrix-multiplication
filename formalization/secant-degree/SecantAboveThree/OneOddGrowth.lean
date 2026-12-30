import SecantAboveThree.SignedModel
import SecantAboveThree.HorizontalStrip

/-!
# Omitted-Bank Coset Bound for One-Odd Slots (Section 2)

Unconditional proof of the Section 2 omitted-bank energy inequality on the concrete
signed three-bank Hilbert space:
1. Parity-changing single swaps have zero expectation on one-odd tail support.
2. Even-even single swaps cost at worst `-b * H_a` via `SecantDegree.StarAction.head_bound`.
3. Paired swaps across the two non-omitted banks cost at worst `-b^2 * H_o` via `UnitaryStar.tail_bound`.
4. Summing over all tail fibers `T` yields `<L_B + J_B + L_C + J_C> <= (2*b + b^2) * H`.
5. Averaging over all three omitted banks yields `<sum_a (L_a + J_a)> <= (9/2) * b^2 * H`
   and existence of a supported tail component with `U_A + U_B + U_C <= (9/2) * b^2 * H`.
-/

noncomputable section
namespace SecantAboveThree
open Finset Equiv SecantDegree
open scoped Classical ComplexConjugate

section OneOddOperators
variable {T : Type} [Fintype T] [LinearOrder T]
variable {D H : Fin 3 → ℕ}

/-- Alphabet with `D a` odd letters and `H a` even letters in bank `a`. -/
abbrev OneOddAlpha (D H : Fin 3 → ℕ) (a : Fin 3) := Fin (D a) ⊕ Fin (H a)

def oneOddIsOdd (D H : Fin 3 → ℕ) (a : Fin 3) : OneOddAlpha D H a → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

/-- Slot `j` carries exactly one odd letter across the three banks. -/
def OneOddAt (x : SWord (OneOddAlpha D H) T) (j : T) : Prop :=
  (univ.filter fun a : Fin 3 => oneOddIsOdd D H a (x a j) = true).card = 1

/-- Vector `f` is supported on words where every slot in `A` has exactly one odd factor. -/
def OneOddSupport (A : Finset T) (f : SForm (OneOddAlpha D H) T) : Prop :=
  ∀ x, f x ≠ 0 → ∀ j ∈ A, OneOddAt x j

/-- Projecting on `S` preserves one-odd support on the untouched tail `A \ S`. -/
theorem OneOddSupport.sProject_tail {A S : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hf : OneOddSupport A f) :
    OneOddSupport (A \ S) (sProject (oneOddIsOdd D H) S f) := by
  intro x hx j hj
  have hjA := (mem_sdiff.mp hj).1
  have hjnotS := (mem_sdiff.mp hj).2
  unfold sProject at hx
  rw [div_ne_zero_iff] at hx
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hx.1
  unfold sAct at hp
  have hfne : f (sMove p.val x) ≠ 0 := right_ne_zero_of_mul hp
  have h1 := hf (sMove p.val x) hfne j hjA
  have hfix : ∀ a : Fin 3, sMove p.val x a j = x a j := fun a => by
    simp [sMove, p.property a j hjnotS]
  simpa [OneOddAt, hfix] using h1

/-- Diagonal number operator `L_a`: counts odd tail positions in bank `a`. -/
def L_op (R : Finset T) (a : Fin 3) (f : SForm (OneOddAlpha D H) T)
    (x : SWord (OneOddAlpha D H) T) : ℂ :=
  ((R.filter fun j => oneOddIsOdd D H a (x a j) = true).card : ℂ) * f x

/-- Signed head-tail odd transposition sum `J_a` preserving the odd assignment. -/
def J_op (S R : Finset T) (a : Fin 3) (f : SForm (OneOddAlpha D H) T)
    (x : SWord (OneOddAlpha D H) T) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ R,
    if oneOddIsOdd D H a (x a i) = true ∧ oneOddIsOdd D H a (x a j) = true then
      sAct (oneOddIsOdd D H) (bank a (swap i j)) f x
    else 0

/-- Subset of tail slots `R` carrying an even letter in omitted bank `o`. -/
def evenTail (o : Fin 3) (R : Finset T) (x : SWord (OneOddAlpha D H) T) : Finset T :=
  R.filter fun j => oneOddIsOdd D H o (x o j) = false

/-- Restriction of `f` to the fiber where `evenTail o R x = T_ev`. -/
def tailFiber (o : Fin 3) (R T_ev : Finset T) (f : SForm (OneOddAlpha D H) T)
    (x : SWord (OneOddAlpha D H) T) : ℂ :=
  if evenTail o R x = T_ev then f x else 0

private def liftPair3' (o : Fin 3) (q : Other o → Perm T) (a : Fin 3) : Perm T :=
  if h : a ≠ o then q ⟨a, h⟩ else 1

omit [Fintype T] [LinearOrder T] in
private theorem evenTail_sMove_other (o : Fin 3) (R : Finset T)
    (q : Other o → Perm T) (x : SWord (OneOddAlpha D H) T) :
    evenTail o R (sMove (liftPair3' o q) x) = evenTail o R x := by
  unfold evenTail sMove liftPair3'
  simp

omit [Fintype T] [LinearOrder T] in
private theorem evenTail_sMove_bank {o a : Fin 3} (hao : a ≠ o) (R : Finset T)
    (π : Perm T) (x : SWord (OneOddAlpha D H) T) :
    evenTail o R (sMove (bank a π) x) = evenTail o R x := by
  unfold evenTail sMove bank
  simp [hao.symm]

private theorem tailFiber_sAct_other (o : Fin 3) (R T_ev : Finset T)
    (q : Other o → Perm T) (f : SForm (OneOddAlpha D H) T) :
    sAct (oneOddIsOdd D H) (liftPair3' o q) (tailFiber o R T_ev f) =
      tailFiber o R T_ev (sAct (oneOddIsOdd D H) (liftPair3' o q) f) := by
  funext x
  unfold sAct tailFiber
  rw [evenTail_sMove_other]
  split_ifs <;> simp

private theorem tailFiber_sProjectTwo (o : Fin 3) (S R T_ev : Finset T)
    (f : SForm (OneOddAlpha D H) T) :
    sProjectTwo (oneOddIsOdd D H) o S (tailFiber o R T_ev f) =
      tailFiber o R T_ev (sProjectTwo (oneOddIsOdd D H) o S f) := by
  funext x
  unfold sProjectTwo
  change (∑ p : rows (Other o) S,
      sAct (oneOddIsOdd D H) (liftPair3' o p.val) (tailFiber o R T_ev f) x) /
      Fintype.card (rows (Other o) S) =
    tailFiber o R T_ev (fun y => (∑ p : rows (Other o) S,
      sAct (oneOddIsOdd D H) (liftPair3' o p.val) f y) /
      Fintype.card (rows (Other o) S)) x
  simp_rw [tailFiber_sAct_other]
  by_cases h : evenTail o R x = T_ev <;> simp [tailFiber, h]

private theorem tailFiber_sSym (o : Fin 3) {S R T_ev : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hf : sSym (oneOddIsOdd D H) S f) (q : Other o → Perm T) (hq : ∀ i, On S (q i)) :
    sAct (oneOddIsOdd D H) (liftPair3' o q) (tailFiber o R T_ev f) = tailFiber o R T_ev f := by
  rw [tailFiber_sAct_other]
  have hon : ∀ a : Fin 3, On S (liftPair3' o q a) := by
    intro a j hj
    unfold liftPair3'
    split_ifs with h
    · exact hq ⟨a, h⟩ j hj
    · rfl
  rw [hf _ hon]

private theorem tailFiber_sDiag (o : Fin 3) {R T_ev : Finset T} (hT : T_ev ⊆ R)
    {f : SForm (OneOddAlpha D H) T} (hf : sDiag (oneOddIsOdd D H) R f) :
    sDiag (oneOddIsOdd D H) T_ev (tailFiber o R T_ev f) := by
  intro π hπ
  have hπR : On R π := fun j hj => hπ j (mt (@hT j) hj)
  have hπT : ∀ j, π j ∈ T_ev ↔ j ∈ T_ev := fun j => by
    constructor
    · intro h
      have hinv : On T_ev π⁻¹ := fun k hk => Perm.inv_eq_iff_eq.mpr (hπ k hk).symm
      simpa using hinv.mem h
    · exact hπ.mem
  have hπR_iff : ∀ j, π j ∈ R ↔ j ∈ R := fun j => by
    by_cases hj : j ∈ T_ev
    · exact ⟨fun _ => hT hj, fun _ => hT (hπ.mem hj)⟩
    · rw [hπ j hj]
  have hmem_iff (x : SWord (OneOddAlpha D H) T) (j : T) :
      j ∈ evenTail o R (sMove (fun _ => π) x) ↔ π j ∈ evenTail o R x := by
    unfold evenTail
    rw [Finset.mem_filter, Finset.mem_filter, hπR_iff]
    rfl
  funext x
  unfold sAct tailFiber
  have heq : evenTail o R (sMove (fun _ => π) x) = T_ev ↔ evenTail o R x = T_ev := by
    constructor
    · intro h
      ext k
      have h1 := Finset.ext_iff.mp h (π⁻¹ k)
      rw [hmem_iff] at h1
      have h2 := hπT (π⁻¹ k)
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1 h2
      exact h1.trans h2.symm
    · intro h
      ext j
      rw [hmem_iff, h, hπT]
  by_cases hx : evenTail o R x = T_ev
  · rw [ite_eq_left (heq.mpr hx), ite_eq_left hx]
    exact congrFun (hf π hπR) x
  · rw [ite_eq_right (mt heq.mp hx), ite_eq_right hx, mul_zero]

omit [Fintype T] in
private theorem tailFiber_oneOddSupport (o : Fin 3) {R T_ev : Finset T}
    {f : SForm (OneOddAlpha D H) T} (hf : OneOddSupport R f) :
    OneOddSupport R (tailFiber o R T_ev f) := by
  intro x hx
  unfold tailFiber at hx
  split_ifs at hx with h
  · exact hf x hx
  · exact (hx rfl).elim

omit [Fintype T] [LinearOrder T] in
/-- On a word `x` with one-odd support at `j`, flipping the oddness of bank `a` at `j`
produces a word NOT satisfying `OneOddAt _ j`. -/
private theorem not_oneOddAt_flip {x y : SWord (OneOddAlpha D H) T} {a : Fin 3} {j : T}
    (hx : OneOddAt x j)
    (hother : ∀ b : Fin 3, b ≠ a → y b j = x b j)
    (hflip : oneOddIsOdd D H a (y a j) ≠ oneOddIsOdd D H a (x a j)) :
    ¬ OneOddAt y j := by
  unfold OneOddAt at hx ⊢
  let sX := univ.filter fun b : Fin 3 => oneOddIsOdd D H b (x b j) = true
  let sY := univ.filter fun b : Fin 3 => oneOddIsOdd D H b (y b j) = true
  have hother_mem : ∀ b : Fin 3, b ≠ a → (b ∈ sY ↔ b ∈ sX) := by
    intro b hba
    simp [sX, sY, hother b hba]
  change ¬ sY.card = 1
  by_cases haX : a ∈ sX
  · have haX' : oneOddIsOdd D H a (x a j) = true := (mem_filter.mp haX).2
    have haY : a ∉ sY := by
      intro hmem
      have htrue : oneOddIsOdd D H a (y a j) = true := (mem_filter.mp hmem).2
      exact hflip (htrue.trans haX'.symm)
    have heq : sY = sX.erase a := by
      ext b
      by_cases hba : b = a
      · subst hba; simp [haY]
      · simp [hba, hother_mem b hba]
    rw [heq, card_erase_of_mem haX, hx]
    omega
  · have haX' : oneOddIsOdd D H a (x a j) ≠ true :=
      fun h => haX (mem_filter.mpr ⟨mem_univ _, h⟩)
    have haY : a ∈ sY := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases hxval : oneOddIsOdd D H a (x a j) <;> cases hyval : oneOddIsOdd D H a (y a j)
      · rw [hxval, hyval] at hflip; exact (hflip rfl).elim
      · rfl
      · exact (haX' hxval).elim
      · exact (haX' hxval).elim
    have heq : sY = insert a sX := by
      ext b
      by_cases hba : b = a
      · subst hba; simp [haY]
      · simp [hba, hother_mem b hba]
    rw [heq, card_insert_of_notMem haX, hx]
    omega

/-- Parity-changing single swaps between head `i ∈ S` and tail `j ∈ R` have zero pairing
expectation on any vector with one-odd support on `R`. -/
theorem one_odd_parity_swap_zero {R : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hf : OneOddSupport R f) (a : Fin 3) (i : T) {j : T} (hj : j ∈ R) :
    pair f (fun x => if oneOddIsOdd D H a (x a i) ≠ oneOddIsOdd D H a (x a j) then
      sAct (oneOddIsOdd D H) (bank a (swap i j)) f x else 0) = 0 := by
  have hzero : ∀ x, (if oneOddIsOdd D H a (x a i) ≠ oneOddIsOdd D H a (x a j) then
      sAct (oneOddIsOdd D H) (bank a (swap i j)) f x else 0) * conj (f x) = 0 := by
    intro x
    by_cases hfx : f x = 0
    · simp [hfx]
    split_ifs with hneq
    · unfold sAct
      have hnot : ¬ OneOddAt (sMove (bank a (swap i j)) x) j := by
        apply not_oneOddAt_flip (a := a) (hf x hfx j hj)
        · intro b hba; simp [sMove, bank, hba]
        · simpa [sMove, bank] using hneq
      have hf0 : f (sMove (bank a (swap i j)) x) = 0 := by
        by_contra hne
        exact hnot (hf _ hne j hj)
      simp [hf0]
    · simp
  unfold pair dot
  simp_rw [hzero]
  simp

/-- Even-even single swaps in bank `a` from head `i` to tail `T_ev` (`i ∉ T_ev`)
have pairing expectation at least `-H a * energy f`, via `SecantDegree.StarAction.head_bound`. -/
theorem one_odd_even_swap_bound (a : Fin 3) {T_ev : Finset T} {i : T} (hi : i ∉ T_ev)
    (f : SForm (OneOddAlpha D H) T) :
    -(H a : ℝ) * energy f ≤
      ∑ j ∈ T_ev, pair f (fun x =>
        if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
          sAct (oneOddIsOdd D H) (bank a (swap i j)) f x
        else 0) := by
  rcases Nat.eq_zero_or_pos (H a) with hH0 | hHpos
  · -- If H a = 0, no letter in bank a can be even, so every term is 0.
    have hno : ∀ x : SWord (OneOddAlpha D H) T, ∀ t : T, oneOddIsOdd D H a (x a t) = true := by
      intro x t
      cases hv : x a t with
      | inl _ => rfl
      | inr v => exact (by have := v.isLt; omega)
    have hzero : ∀ j ∈ T_ev,
        (fun x => if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
          sAct (oneOddIsOdd D H) (bank a (swap i j)) f x else 0) = 0 := by
      intro j _
      funext x
      simp [hno x i]
    rw [hH0, Nat.cast_zero, neg_zero, zero_mul]
    refine le_of_eq (Eq.symm ?_)
    refine sum_eq_zero fun j hj => by rw [hzero j hj]; simp [pair, dot]
  -- Otherwise H a > 0; split into fibers according to the odd-position mask m : T → Bool in bank a.
  let mask (x : SWord (OneOddAlpha D H) T) : T → Bool := fun t => oneOddIsOdd D H a (x a t)
  let g (m : T → Bool) (x : SWord (OneOddAlpha D H) T) : ℂ := if mask x = m then f x else 0
  let evenIdx (m : T → Bool) : Finset T := T_ev.filter fun j => m j = false
  have hfiber (m : T → Bool) :
      -(H a : ℝ) * energy (g m) ≤
        ∑ j ∈ T_ev, pair (g m) (fun x =>
          if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
            sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x
          else 0) := by
    by_cases hmi : m i = false
    · -- On fiber m with m i = false, restrict to E = {j ∈ T_ev | m j = false}.
      let E := evenIdx m
      let A_star : StarAction (SWord (OneOddAlpha D H) T) E :=
        { u := fun j => sShuffle (bank a (swap i j.val))
          t := fun j k => sShuffle (bank a (swap j.val k.val))
          inv := fun j x => by
            funext b t
            by_cases hb : b = a <;> simp [sShuffle, sMove, bank, hb]
          shift := fun j k hjk x => by
            funext b t
            by_cases hb : b = a
            · subst hb
              simp only [sShuffle, Equiv.coe_fn_mk, sMove, bank, ite_true]
              have hne1 : i ≠ j.val := fun h => hi (h ▸ (mem_filter.mp j.property).1)
              have hne2 : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
              rw [← (swap i k.val).injective.swap_apply, swap_apply_right,
                swap_apply_of_ne_of_ne hne1.symm hne2, swap_comm j.val i]
            · simp [sShuffle, sMove, bank, hb]
          cov := fun j k l x => by
            funext b t
            by_cases hb : b = a
            · subst hb
              simp only [sShuffle, Equiv.coe_fn_mk, sMove, bank, ite_true]
              have hne1 : i ≠ j.val := fun h => hi (h ▸ (mem_filter.mp j.property).1)
              have hne2 : i ≠ k.val := fun h => hi (h ▸ (mem_filter.mp k.property).1)
              rw [← Subtype.val_injective.swap_apply j k l,
                ← (swap j.val k.val).injective.swap_apply, swap_apply_self,
                swap_apply_of_ne_of_ne hne1 hne2]
            · simp [sShuffle, sMove, bank, hb] }
      let evVal : OneOddAlpha D H a → Fin (H a) :=
        Sum.elim (fun _ => ⟨0, hHpos⟩) id
      let col (x : SWord (OneOddAlpha D H) T) (j : E) : Fin (H a) := evVal (x a j.val)
      -- Restrict color fix to words where mask x = m (outside that, g m is 0; wait: head_bound
      -- needs fix on ALL x : X, so use a fiber type X_m = {x // mask x = m}!).
      let Xm := {x : SWord (OneOddAlpha D H) T // mask x = m}
      have hmask_swap : ∀ {t₁ t₂ : T}, m t₁ = false → m t₂ = false →
          ∀ x : SWord (OneOddAlpha D H) T, mask x = m →
            mask (sMove (bank a (swap t₁ t₂)) x) = m := by
        intro t₁ t₂ ht₁ ht₂ x hx
        have h1x : oneOddIsOdd D H a (x a t₁) = false := (congrFun hx t₁).trans ht₁
        have h2x : oneOddIsOdd D H a (x a t₂) = false := (congrFun hx t₂).trans ht₂
        funext t
        simp only [mask, sMove, bank, ite_true]
        by_cases h1 : t = t₁
        · rw [h1, swap_apply_left, h2x, ht₁]
        by_cases h2 : t = t₂
        · rw [h2, swap_apply_right, h1x, ht₂]
        rw [swap_apply_of_ne_of_ne h1 h2]
        exact congrFun hx t
      let permU (j : E) : Perm Xm :=
        { toFun := fun x => ⟨sMove (bank a (swap i j.val)) x.val,
            hmask_swap hmi (mem_filter.mp j.property).2 x.val x.property⟩
          invFun := fun x => ⟨sMove (bank a (swap i j.val)) x.val,
            hmask_swap hmi (mem_filter.mp j.property).2 x.val x.property⟩
          left_inv := fun x => Subtype.ext (A_star.inv j x.val)
          right_inv := fun x => Subtype.ext (A_star.inv j x.val) }
      let permT (j k : E) : Perm Xm :=
        { toFun := fun x => ⟨sMove (bank a (swap j.val k.val)) x.val,
            hmask_swap (mem_filter.mp j.property).2 (mem_filter.mp k.property).2 x.val x.property⟩
          invFun := fun x => ⟨sMove (bank a (swap j.val k.val)) x.val,
            hmask_swap (mem_filter.mp j.property).2 (mem_filter.mp k.property).2 x.val x.property⟩
          left_inv := fun x => Subtype.ext (by
            funext b t; by_cases hb : b = a <;> simp [sMove, bank, hb])
          right_inv := fun x => Subtype.ext (by
            funext b t; by_cases hb : b = a <;> simp [sMove, bank, hb]) }
      let B_star : StarAction Xm E :=
        { u := permU
          t := permT
          inv := fun j x => Subtype.ext (A_star.inv j x.val)
          shift := fun j k hjk x => Subtype.ext (A_star.shift j k hjk x.val)
          cov := fun j k l x => Subtype.ext (A_star.cov j k l x.val) }
      let fm : Xm → ℂ := fun x => f x.val
      have hbd := B_star.head_bound (fun x j => col x.val j) (by
        intro x j k hjk
        apply Subtype.ext
        funext b t
        by_cases hb : b = a
        · rcases hb.symm with rfl
          simp only [B_star, permT, Equiv.coe_fn_mk, sMove, bank, ite_true]
          have hxj : oneOddIsOdd D H a (x.val a j.val) = false := by
            have := congrFun x.property j.val
            simpa [mask] using this.trans (mem_filter.mp j.property).2
          have hxk : oneOddIsOdd D H a (x.val a k.val) = false := by
            have := congrFun x.property k.val
            simpa [mask] using this.trans (mem_filter.mp k.property).2
          have hsame : x.val a j.val = x.val a k.val := by
            cases hjv : x.val a j.val with
            | inl _ => simp [oneOddIsOdd, hjv] at hxj
            | inr vj =>
              cases hkv : x.val a k.val with
              | inl _ => simp [oneOddIsOdd, hkv] at hxk
              | inr vk =>
                simp only [col, evVal, hjv, hkv, Sum.elim_inr, id_eq] at hjk
                rw [hjk]
          by_cases h1 : t = j.val
          · rw [h1, swap_apply_left, hsame]
          by_cases h2 : t = k.val
          · rw [h2, swap_apply_right, hsame]
          rw [swap_apply_of_ne_of_ne h1 h2]
        · simp [B_star, permT, sMove, bank, hb]) fm
      rw [Fintype.card_fin] at hbd
      have he_eq : energy fm = energy (g m) := by
        simp only [energy, dot, fm, g]
        congr 1
        rw [← Finset.sum_subtype (univ.filter fun x => mask x = m) (fun x => by simp)
          (fun x => f x * conj (f x)), sum_filter]
        refine sum_congr rfl fun x _ => by split_ifs <;> simp
      have hp_eq : pair fm (starSum B_star.u fm) =
          ∑ j ∈ T_ev, pair (g m) (fun x =>
            if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
              sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x
            else 0) := by
        unfold starSum
        rw [pair_sum]
        have hE_sum : ∑ j ∈ T_ev, pair (g m) (fun x =>
              if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
                sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x
              else 0) =
            ∑ j ∈ E, pair (g m) (fun x =>
              if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
                sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x
              else 0) := by
          symm
          refine sum_subset (filter_subset _ _) fun j hjT hjnotE => ?_
          have hmj : m j ≠ false := fun h => hjnotE (mem_filter.mpr ⟨hjT, h⟩)
          unfold pair dot
          have h0 : ∀ x, (if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
              sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x else 0) * conj (g m x) = 0 := by
            intro x
            by_cases hmx : mask x = m
            · have hne : oneOddIsOdd D H a (x a j) ≠ false := by
                have := congrFun hmx j; simpa [mask, this] using hmj
              simp [hne]
            · simp [g, hmx]
          simp [h0]
        rw [hE_sum, ← Finset.sum_attach E]
        refine sum_congr rfl fun j _ => ?_
        unfold pair dot
        congr 1
        dsimp only [fm, B_star, permU, Equiv.coe_fn_mk]
        rw [← Finset.sum_subtype (univ.filter fun x => mask x = m) (fun x => by simp)
          (fun x => f (sMove (bank a (swap i j.val)) x) * conj (f x)), sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases hmx : mask x = m
        · rw [ite_eq_left hmx]
          have hxi : oneOddIsOdd D H a (x a i) = false := by
            have := congrFun hmx i; simpa [mask] using this.trans hmi
          have hxj : oneOddIsOdd D H a (x a j.val) = false := by
            have := congrFun hmx j.val
            simpa [mask] using this.trans (mem_filter.mp j.property).2
          have hmask' : mask (sMove (bank a (swap i j.val)) x) = m :=
            hmask_swap hmi (mem_filter.mp j.property).2 x hmx
          have hsign : sSign (oneOddIsOdd D H) x (bank a (swap i j.val)) = 1 := by
            unfold sSign
            refine prod_eq_one fun b _ => ?_
            by_cases hba : b = a
            · rcases hba.symm with rfl
              simpa [bank] using oddSign_swap_even_even (oneOddIsOdd D H a) (x a) hxi hxj
            · simp [bank, hba, oddSign_one]
          simp [g, hmx, hxi, hxj, sAct, hsign, hmask']
        · rw [ite_eq_right hmx]
          simp [g, hmx]
      rw [he_eq, hp_eq] at hbd
      exact hbd
    · -- On fiber m with m i = true, every even-even swap term is 0, and -(H a) * energy <= 0.
      have h0 : ∀ j ∈ T_ev, pair (g m) (fun x =>
          if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
            sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x else 0) = 0 := by
        intro j _
        unfold pair dot
        have hterm : ∀ x, (if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
            sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x else 0) * conj (g m x) = 0 := by
          intro x
          by_cases hmx : mask x = m
          · have hne : oneOddIsOdd D H a (x a i) ≠ false := by
              have := congrFun hmx i; simpa [mask, this] using hmi
            simp [hne]
          · simp [g, hmx]
        simp [hterm]
      rw [sum_eq_zero h0]
      have : 0 ≤ (H a : ℝ) * energy (g m) := mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _)
      linarith
  -- Sum hfiber over all m : T → Bool.
  have hsum := sum_le_sum (s := (univ : Finset (T → Bool))) fun m _ => hfiber m
  rw [← mul_sum, sum_comm] at hsum
  have he_sum : ∑ m : T → Bool, energy (g m) = energy f := by
    simp only [energy, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [g, apply_ite, ite_mul]
  have hp_sum (j : T) :
      ∑ m : T → Bool, pair (g m) (fun x =>
        if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
          sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x
        else 0) =
      pair f (fun x =>
        if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
          sAct (oneOddIsOdd D H) (bank a (swap i j)) f x
        else 0) := by
    simp only [pair, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hsplit : ∀ m : T → Bool,
        ((if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
            sAct (oneOddIsOdd D H) (bank a (swap i j)) (g m) x else 0) * conj (g m x)).re =
        if mask x = m then
          ((if oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false then
            sAct (oneOddIsOdd D H) (bank a (swap i j)) f x else 0) * conj (f x)).re
        else 0 := by
      intro m
      by_cases hmx : mask x = m
      · rw [ite_eq_left hmx]
        by_cases hev : oneOddIsOdd D H a (x a i) = false ∧ oneOddIsOdd D H a (x a j) = false
        · have hmask' : mask (sMove (bank a (swap i j)) x) = m := by
            funext t
            simp only [mask, sMove, bank, ite_true]
            by_cases h1 : t = i
            · rw [h1, swap_apply_left, hev.2, ← hev.1]; exact congrFun hmx i
            by_cases h2 : t = j
            · rw [h2, swap_apply_right, hev.1, ← hev.2]; exact congrFun hmx j
            rw [swap_apply_of_ne_of_ne h1 h2]; exact congrFun hmx t
          simp [hev, g, hmx, sAct, hmask']
        · simp [hev]
      · rw [ite_eq_right hmx]
        simp [g, hmx]
    simp_rw [hsplit]
    simp
  rw [he_sum] at hsum
  refine hsum.trans_eq ?_
  exact sum_congr rfl fun j _ => hp_sum j

/-- Paired-swap bound on a fiber `ψ_T` with `evenTail o R = T_ev`: for any pair of head positions
`s : univ → S`, summing the paired swaps across `Other o` over `j ∈ T_ev` costs at worst
`-H o * energy ψ_T` (Section 2, via `UnitaryStar.tail_bound`). -/
theorem one_odd_paired_swap_bound (o : Fin 3) {S R T_ev : Finset T}
    (hdis : Disjoint S R) (hT : T_ev ⊆ R)
    (s : ↥(univ : Finset (Other o)) → S)
    {ψ : SForm (OneOddAlpha D H) T} (hdiag : sDiag (oneOddIsOdd D H) R ψ) :
    let ψT := tailFiber o R T_ev ψ;
    -(H o : ℝ) * energy ψT ≤
      ∑ j : T_ev, pair ψT (sAct (oneOddIsOdd D H)
        (liftPair3' o (picks univ s j.val)) ψT) := by
  intro ψT
  rcases Nat.eq_zero_or_pos (H o) with hH0 | hHpos
  · -- If H o = 0, no slot has an even letter in bank o, so either T_ev = ∅ or ψT = 0.
    rw [hH0, Nat.cast_zero, neg_zero, zero_mul]
    by_cases hTe : T_ev = ∅
    · subst hTe; simp
    · obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.mp hTe
      have hψ0 : ψT = 0 := by
        funext x
        unfold ψT tailFiber
        refine ite_eq_right fun heq => ?_
        have hmem : j₀ ∈ evenTail o R x := heq.symm ▸ hj₀
        have hev := (mem_filter.mp hmem).2
        cases hv : x o j₀ with
        | inl _ => simp [oneOddIsOdd, hv] at hev
        | inr v => exact (by have := v.isLt; omega)
      rw [hψ0]
      refine le_of_eq (Eq.symm (sum_eq_zero fun j _ => ?_))
      rw [sAct_zero]; simp [pair, dot]
  -- Otherwise H o > 0; instantiate UnitaryStar on SWord and T_ev.
  let U_op (j : T_ev) : SForm (OneOddAlpha D H) T → SForm (OneOddAlpha D H) T :=
    sAct (oneOddIsOdd D H) (liftPair3' o (picks univ s j.val))
  let T_op (j k : T_ev) : SForm (OneOddAlpha D H) T → SForm (OneOddAlpha D H) T :=
    sAct (oneOddIsOdd D H) (liftPair3' o (fun _ => swap j.val k.val))
  have hU_inv (j : T_ev) :
      liftPair3' o (picks univ s j.val) * liftPair3' o (picks univ s j.val) = 1 := by
    funext a
    by_cases ha : a ≠ o <;> simp [liftPair3', picks, ha]
  have hU_inv' (j : T_ev) :
      (liftPair3' o (picks univ s j.val))⁻¹ = liftPair3' o (picks univ s j.val) := by
    rw [inv_eq_iff_mul_eq_one, hU_inv]
  have hU_shift (j k : T_ev) (hjk : j ≠ k) :
      liftPair3' o (picks univ s j.val) * liftPair3' o (picks univ s k.val) =
      liftPair3' o (picks univ s k.val) * liftPair3' o (fun _ => swap j.val k.val) := by
    funext a
    by_cases ha : a ≠ o
    · simp only [Pi.mul_apply, liftPair3', dite_eq_left ha, picks,
        dite_eq_left (mem_univ (⟨a, ha⟩ : Other o))]
      ext t
      simp only [Perm.mul_apply]
      let p0 : T := (s ⟨⟨a, ha⟩, mem_univ _⟩).val
      have hne1 : p0 ≠ j.val := by
        intro h
        have hp : p0 ∈ S := (s ⟨⟨a, ha⟩, mem_univ _⟩).property
        rw [h] at hp
        exact disjoint_left.mp hdis hp (hT j.property)
      have hne3 : p0 ≠ k.val := by
        intro h
        have hp : p0 ∈ S := (s ⟨⟨a, ha⟩, mem_univ _⟩).property
        rw [h] at hp
        exact disjoint_left.mp hdis hp (hT k.property)
      have hne2 : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
      have hdec : (fun a b : T => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq T) := Subsingleton.elim _ _
      rw [hdec]
      change swap p0 j.val (swap p0 k.val t) = swap p0 k.val (swap j.val k.val t)
      rw [← (swap p0 k.val).injective.swap_apply, swap_apply_right,
        swap_apply_of_ne_of_ne hne1.symm hne2, swap_comm]
    · simp [liftPair3', ha]
  let A_star : UnitaryStar (SWord (OneOddAlpha D H) T) T_ev :=
    { U := U_op
      T := T_op
      add := fun j => sAct_add _ _
      zero := fun j => sAct_zero _ _
      inv := fun j f => by dsimp only [U_op]; rw [← sAct_mul, hU_inv, sAct_one]
      selfAdj := fun j => sAct_pair_selfAdjoint _ (hU_inv' j)
      shift := fun j k hjk f => by dsimp only [U_op, T_op]; rw [← sAct_mul, ← sAct_mul, hU_shift j k hjk] }
  let evVal : OneOddAlpha D H o → Fin (H o) := Sum.elim (fun _ => ⟨0, hHpos⟩) id
  let col (x : SWord (OneOddAlpha D H) T) (j : T_ev) : Fin (H o) := evVal (x o j.val)
  have hcol_inv (q : Other o → Perm T) (x : SWord (OneOddAlpha D H) T) :
      col (sMove (liftPair3' o q) x) = col x := by
    funext j; simp [col, sMove, liftPair3']
  have hdiagT : sDiag (oneOddIsOdd D H) T_ev ψT := tailFiber_sDiag o hT hdiag
  have hbd := A_star.tail_bound col ψT
    (fun c j => by
      funext x
      dsimp only [A_star, U_op, sAct]
      rw [hcol_inv]
      by_cases hcx : col x = c <;> simp [hcx])
    (fun c i j hcij => by
      funext x
      dsimp only [A_star, T_op, sAct]
      rw [hcol_inv]
      by_cases hcx : col x = c
      · simp only [hcx, ite_true]
        by_cases hxT : evenTail o R x = T_ev
        · have hiE : i.val ∈ evenTail o R x := by rw [hxT]; exact i.property
          have hjE : j.val ∈ evenTail o R x := by rw [hxT]; exact j.property
          have hxi : oneOddIsOdd D H o (x o i.val) = false := (mem_filter.mp hiE).2
          have hxj : oneOddIsOdd D H o (x o j.val) = false := (mem_filter.mp hjE).2
          have hsame : x o i.val = x o j.val := by
            have hce : col x i = col x j := by rw [hcx, hcij]
            cases hiv : x o i.val with
            | inl _ => simp [oneOddIsOdd, hiv] at hxi
            | inr vi =>
              cases hjv : x o j.val with
              | inl _ => simp [oneOddIsOdd, hjv] at hxj
              | inr vj =>
                simp only [col, evVal, hiv, hjv, Sum.elim_inr, id_eq] at hce
                rw [hce]
          have hmove_eq : sMove (liftPair3' o (fun _ => swap i.val j.val)) x =
              sMove (fun _ : Fin 3 => swap i.val j.val) x := by
            funext b t
            by_cases hbo : b = o
            · subst b
              simp only [sMove, liftPair3', ne_eq, not_true_eq_false, dite_false, Perm.one_apply]
              by_cases h1 : t = i.val
              · rw [h1, swap_apply_left, hsame]
              by_cases h2 : t = j.val
              · rw [h2, swap_apply_right, hsame]
              rw [swap_apply_of_ne_of_ne h1 h2]
            · simp [sMove, liftPair3', hbo]
          have hsign_eq : sSign (oneOddIsOdd D H) x (liftPair3' o (fun _ => swap i.val j.val)) =
              sSign (oneOddIsOdd D H) x (fun _ : Fin 3 => swap i.val j.val) := by
            unfold sSign
            refine prod_congr rfl fun b _ => ?_
            by_cases hbo : b = o
            · subst b
              simp only [liftPair3', ne_eq, not_true_eq_false, dite_false, oddSign_one]
              exact (oddSign_swap_even_even (oneOddIsOdd D H o) (x o) hxi hxj).symm
            · simp [liftPair3', hbo]
          rw [hsign_eq, hmove_eq]
          have hon : On T_ev (swap i.val j.val) := fun t ht =>
            swap_apply_of_ne_of_ne (fun h => ht (h ▸ i.property)) (fun h => ht (h ▸ j.property))
          exact congrFun (hdiagT (swap i.val j.val) hon) x
        · have hxT' : evenTail o R (sMove (liftPair3' o (fun _ => swap i.val j.val)) x) ≠ T_ev := by
            rwa [evenTail_sMove_other]
          simp [ψT, tailFiber, hxT, hxT']
      · simp [hcx])
  simpa [Fintype.card_fin] using hbd

/-- Helper: splitting `∑ I : Finset (Other o)` into `∅`, singletons `{a}`, and `univ`. -/
private theorem sum_finset_other_split (o : Fin 3) (F : Finset (Other o) → ℝ) :
    ∑ I : Finset (Other o), F I =
      F ∅ + (∑ a : Other o, F {a}) + F univ := by
  have hcard : (univ : Finset (Other o)).card = 2 := by
    simp [Other, Fintype.card_subtype_compl]
  have hu : (univ : Finset (Other o)) ∈ (univ : Finset (Finset (Other o))).erase ∅ :=
    mem_erase.mpr ⟨by intro h; simp [h] at hcard, mem_univ _⟩
  have he : ((univ : Finset (Finset (Other o))).erase ∅).erase univ =
      univ.image (fun a : Other o => ({a} : Finset (Other o))) := by
    ext I
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hlt : I.card < (univ : Finset (Other o)).card := card_lt_card (ssubset_univ_iff.mpr h1)
      have hne : I.card ≠ 0 := card_ne_zero.mpr (ne_empty_iff_nonempty.mp h2)
      obtain ⟨a, ha⟩ := card_eq_one.mp (show I.card = 1 by omega)
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun h => by rw [← h, card_singleton] at hcard; contradiction, by simp⟩
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Other o))),
    ← sum_erase_add _ _ hu, he, sum_image (fun a _ b _ h => by simpa using h)]
  ring

/-- Section 2 Omitted-Bank Inequality on a single fiber and summed over all fibers:
if `ψ = sProject S F` is a maximal surviving block (all `insert j S` vanish for `j ∈ A \ S`)
and `F` has one-odd support on `A`, then omitting bank `o` yields:
`sum_{a != o} (<L_a> + <J_a>) <= (b * sum_{a != o} H_a + b^2 * H_o) * energy ψ`. -/
theorem one_odd_omitted_bank_bound (o : Fin 3) {A S : Finset T}
    {F : SForm (OneOddAlpha D H) T}
    (hdiag : sDiag (oneOddIsOdd D H) A F) (hSA : S ⊆ A)
    (hsupp : OneOddSupport A F)
    (hmax : ∀ j ∈ A \ S, sProject (oneOddIsOdd D H) (insert j S) F = 0) :
    let R := A \ S
    let ψ := sProject (oneOddIsOdd D H) S F
    ∑ a : Other o, (pair ψ (L_op R a.val ψ) + pair ψ (J_op S R a.val ψ)) ≤
      ((S.card : ℝ) * (∑ a : Other o, (H a.val : ℝ)) + (S.card : ℝ) ^ 2 * (H o : ℝ)) *
        energy ψ := by
  intro R ψ
  have hdis : Disjoint S R := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have hdiagR : sDiag (oneOddIsOdd D H) R ψ := (hdiag.mono _ sdiff_subset).sProject _ hdis
  have hsuppR : OneOddSupport R ψ := hsupp.sProject_tail
  have hsymS : sSym (oneOddIsOdd D H) S ψ := sProject_sym (oneOddIsOdd D H) S F
  -- First prove the bound on each fiber ψT = tailFiber o R T_ev ψ for T_ev ⊆ R.
  have hfiber (T_ev : Finset T) (hT : T_ev ⊆ R) :
      let ψT := tailFiber o R T_ev ψ
      ∑ a : Other o, (pair ψT (L_op R a.val ψT) + pair ψT (J_op S R a.val ψT)) ≤
        ((S.card : ℝ) * (∑ a : Other o, (H a.val : ℝ)) + (S.card : ℝ) ^ 2 * (H o : ℝ)) *
          energy ψT := by
    intro ψT
    have hsuppT : OneOddSupport R ψT := tailFiber_oneOddSupport o hsuppR
    -- Step 1: On each j ∈ T_ev, sProjectTwo o (insert j S) ψT = 0, so the coset sum vanishes.
    have hcoset_zero (j : T_ev) :
        ∑ I : Finset (Other o), ∑ s : I → S,
          pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT) = 0 := by
      have hjR : j.val ∈ R := hT j.property
      have hjA : j.val ∈ A := (mem_sdiff.mp hjR).1
      have hjnotS : j.val ∉ S := (mem_sdiff.mp hjR).2
      have hv0 : sProjectTwo (oneOddIsOdd D H) o (insert j.val S) ψ = 0 := by
        rw [← sProject_two_bank (oneOddIsOdd D H) o hdiag hSA hjA]
        exact hmax j.val hjR
      have hvt : sProjectTwo (oneOddIsOdd D H) o (insert j.val S) ψT = 0 := by
        unfold ψT
        rw [tailFiber_sProjectTwo, hv0]
        funext x; simp [tailFiber]
      have hcos (x : SWord (OneOddAlpha D H) T) :
          ∑ I : Finset (Other o), ∑ s : I → S,
            sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT x = 0 := by
        -- Prove coset expansion directly on ψT using tailFiber_sSym and sCoset_two on ψ!
        have hψc := sCoset_two (oneOddIsOdd D H) o hsymS hjnotS x
        rw [hv0] at hψc
        simp only [Pi.zero_apply, zero_mul] at hψc
        by_cases hxT : evenTail o R x = T_ev
        · have heq : ∀ (I : Finset (Other o)) (s : I → S),
              sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT x =
              sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψ x := by
            intro I s
            unfold ψT
            rw [tailFiber_sAct_other]
            simp [tailFiber, hxT]
          simp_rw [heq]
          exact hψc.symm
        · refine sum_eq_zero fun I _ => sum_eq_zero fun s _ => ?_
          unfold ψT
          rw [tailFiber_sAct_other]
          simp [tailFiber, hxT]
      have hps : ∑ I : Finset (Other o), ∑ s : I → S,
            pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT) =
          pair ψT (fun x => ∑ I : Finset (Other o), ∑ s : I → S,
            sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT x) := by
        rw [pair_sum]
        refine sum_congr rfl fun I _ => (pair_sum _ _ _).symm
      rw [hps]
      simp [hcos, pair, dot]
    -- Sum hcoset_zero over j : T_ev and split I into ∅, singletons {a}, and univ.
    have htotal : (∑ j : T_ev, ∑ I : Finset (Other o), ∑ s : I → S,
        pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT)) = 0 :=
      sum_eq_zero fun j _ => hcoset_zero j
    rw [sum_comm] at htotal
    rw [sum_finset_other_split o (fun I => ∑ j : T_ev, ∑ s : I → S,
      pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψT))] at htotal
    -- Term I = ∅: equals |T_ev| * energy ψT = ∑ a : Other o, pair ψT (L_op R a.val ψT).
    have h_empty : (∑ j : T_ev, ∑ s : (∅ : Finset (Other o)) → S,
        pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks ∅ s j.val)) ψT)) =
        ∑ a : Other o, pair ψT (L_op R a.val ψT) := by
      have h1 : (∑ j : T_ev, ∑ s : (∅ : Finset (Other o)) → S,
          pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks ∅ s j.val)) ψT)) =
          (T_ev.card : ℝ) * energy ψT := by
        have hid (j : T_ev) (s : (∅ : Finset (Other o)) → S) :
            liftPair3' o (picks ∅ s j.val) = 1 := by
          funext a; by_cases ha : a ≠ o <;> simp [liftPair3', picks, ha]
        simp_rw [hid, sAct_one]
        simp [energy, pair]
      rw [h1]
      -- On every x in supp ψT, |T_ev| = sum_{a != o} |{j ∈ R | x a j is odd}|.
      have hcard_eq : ∀ x, ψT x ≠ 0 →
          (T_ev.card : ℂ) = ∑ a : Other o, ((R.filter fun j => oneOddIsOdd D H a.val (x a.val j) = true).card : ℂ) := by
        intro x hx
        have hevT : evenTail o R x = T_ev := by
          by_contra hne
          exact hx (by simp [ψT, tailFiber, hne])
        rw [← hevT]
        norm_cast
        -- Every j ∈ evenTail o R x has odd in bank b₁ or b₂ (uniquely, since OneOddAt x j and bank o is even).
        have hdis_pair : Pairwise (fun a b : Other o =>
            Disjoint (R.filter fun j => oneOddIsOdd D H a.val (x a.val j) = true)
                     (R.filter fun j => oneOddIsOdd D H b.val (x b.val j) = true)) := by
          intro a b hab
          rw [disjoint_left]
          intro j hja hjb
          have hjR := (mem_filter.mp hja).1
          have h1o := hsuppT x hx j hjR
          unfold OneOddAt at h1o
          have ha_mem : a.val ∈ univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true) :=
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hja).2⟩
          have hb_mem : b.val ∈ univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true) :=
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjb).2⟩
          have hcard2 : 2 ≤ (univ.filter fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true).card := by
            have hsub : ({a.val, b.val} : Finset (Fin 3)) ⊆
                univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true) := by
              intro c hc
              rcases mem_insert.mp hc with rfl | hc
              · exact ha_mem
              · rw [mem_singleton.mp hc]; exact hb_mem
            have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
            calc
              2 = ({a.val, b.val} : Finset (Fin 3)).card := by simp [hne]
              _ ≤ _ := card_le_card hsub
          omega
        rw [← card_biUnion (fun a _ b _ hab => hdis_pair hab)]
        congr 1
        ext j
        simp only [evenTail, mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨hjR, hjo⟩
          have h1o := hsuppT x hx j hjR
          unfold OneOddAt at h1o
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (univ.filter fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true).card)
          have hodd := (mem_filter.mp ha).2
          have hao : a ≠ o := fun h => by subst h; rw [hjo] at hodd; contradiction
          exact ⟨⟨a, hao⟩, hjR, hodd⟩
        · rintro ⟨a, hjR, hja⟩
          refine ⟨hjR, ?_⟩
          by_contra hnotf
          have hjo : oneOddIsOdd D H o (x o j) = true := by
            cases hv : oneOddIsOdd D H o (x o j) <;> simp [hv] at hnotf ⊢
          have h1o := hsuppT x hx j hjR
          unfold OneOddAt at h1o
          have hsub : ({a.val, o} : Finset (Fin 3)) ⊆ univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true) := by
            intro c hc
            rcases mem_insert.mp hc with rfl | hc
            · exact mem_filter.mpr ⟨mem_univ _, hja⟩
            · rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨mem_univ _, hjo⟩
          have hcard2 : 2 ≤ (univ.filter fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true).card := by
            calc
              2 = ({a.val, o} : Finset (Fin 3)).card := by simp [a.property]
              _ ≤ _ := card_le_card hsub
          omega
      rw [← pair_sum]
      unfold energy pair dot
      have hre : (T_ev.card : ℝ) * (∑ x, ψT x * conj (ψT x)).re =
          ((T_ev.card : ℂ) * ∑ x, ψT x * conj (ψT x)).re := by
        simp [Complex.mul_re]
      rw [hre]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : ψT x = 0
      · simp [hx, L_op]
      · simp only [L_op, ← sum_mul]
        rw [← hcard_eq x hx]
        ring
    -- Term I = {a}: splits into odd-odd (= J_op S R a.val), even-even (>= -b * H a.val), mixed (= 0).
    have h_single (a : Other o) :
        pair ψT (J_op S R a.val ψT) - (S.card : ℝ) * (H a.val : ℝ) * energy ψT ≤
          ∑ j : T_ev, ∑ s : ({a} : Finset (Other o)) → S,
            pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks {a} s j.val)) ψT) := by
      -- Rewrite the RHS as ∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (sAct (bank a.val (swap i j)) ψT).
      have hrhs : (∑ j : T_ev, ∑ s : ({a} : Finset (Other o)) → S,
            pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks {a} s j.val)) ψT)) =
          ∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT) := by
        rw [sum_comm]
        let eS : (({a} : Finset (Other o)) → S) ≃ S :=
          { toFun := fun s => s ⟨a, mem_singleton_self a⟩
            invFun := fun i _ => i
            left_inv := fun s => by funext ⟨x, hx⟩; obtain rfl := mem_singleton.mp hx; rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eS.symm]
        rw [← Finset.sum_attach S]
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_attach T_ev]
        refine sum_congr rfl fun j _ => ?_
        congr 2
        funext b
        by_cases hba : b = a.val
        · subst hba
          simp only [liftPair3', picks, bank, eS, mem_singleton, dite_true, ite_true,
            Equiv.coe_fn_symm_mk, dite_eq_left a.property]
          ext t
          by_cases h1 : t = i.val <;> by_cases h2 : t = j.val <;>
            simp [swap_apply_def, h1, h2]
        · by_cases hbo : b = o
          · subst hbo; simp [liftPair3', bank, hba]
          · have hne : (⟨b, hbo⟩ : Other o) ≠ a := fun h => hba (congrArg Subtype.val h)
            simp [liftPair3', picks, bank, hbo, hba, hne]
      rw [hrhs]
      -- Split each swap (i, j) into odd-odd + even-even + mixed.
      have hsplit_swap (i : T) (j : T) (hjT : j ∈ T_ev) :
          pair ψT (sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT) =
          pair ψT (fun x => if oneOddIsOdd D H a.val (x a.val i) = true ∧ oneOddIsOdd D H a.val (x a.val j) = true then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) +
          pair ψT (fun x => if oneOddIsOdd D H a.val (x a.val i) = false ∧ oneOddIsOdd D H a.val (x a.val j) = false then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) := by
        have hmix := one_odd_parity_swap_zero hsuppT a.val i (hT hjT)
        have hfun : sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT =
            (fun x =>
              (if oneOddIsOdd D H a.val (x a.val i) = true ∧ oneOddIsOdd D H a.val (x a.val j) = true then
                sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) +
              (if oneOddIsOdd D H a.val (x a.val i) = false ∧ oneOddIsOdd D H a.val (x a.val j) = false then
                sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) +
              (if oneOddIsOdd D H a.val (x a.val i) ≠ oneOddIsOdd D H a.val (x a.val j) then
                sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0)) := by
          funext x
          cases h1 : oneOddIsOdd D H a.val (x a.val i) <;>
            cases h2 : oneOddIsOdd D H a.val (x a.val j) <;> simp
        have hadd (g₁ g₂ : SForm (OneOddAlpha D H) T) :
            pair ψT (fun x => g₁ x + g₂ x) = pair ψT g₁ + pair ψT g₂ := by
          simp [pair, dot, add_mul, sum_add_distrib]
        conv_lhs => rw [hfun]
        rw [hadd, hadd, hmix, add_zero]
      have hsum_split :
          ∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT) =
          (∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (fun x =>
            if oneOddIsOdd D H a.val (x a.val i) = true ∧ oneOddIsOdd D H a.val (x a.val j) = true then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0)) +
          (∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (fun x =>
            if oneOddIsOdd D H a.val (x a.val i) = false ∧ oneOddIsOdd D H a.val (x a.val j) = false then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0)) := by
        simp_rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => hsplit_swap i j hj
      rw [hsum_split]
      -- First sum equals pair ψT (J_op S R a.val ψT), because every odd tail position of bank a != o is in T_ev!
      have hJ_eq :
          (∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (fun x =>
            if oneOddIsOdd D H a.val (x a.val i) = true ∧ oneOddIsOdd D H a.val (x a.val j) = true then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0)) =
          pair ψT (J_op S R a.val ψT) := by
        unfold J_op
        rw [pair_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pair_sum]
        refine sum_subset hT fun j hjR hjnotT => ?_
        unfold pair dot
        have h0 : ∀ x, (if oneOddIsOdd D H a.val (x a.val i) = true ∧ oneOddIsOdd D H a.val (x a.val j) = true then
            sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) * conj (ψT x) = 0 := by
          intro x
          by_cases hx : ψT x = 0
          · simp [hx]
          split_ifs with hodd
          · exfalso
            have hevT : evenTail o R x = T_ev := by
              by_contra hne; exact hx (by simp [ψT, tailFiber, hne])
            have hjnotEv : j ∉ evenTail o R x := hevT.symm ▸ hjnotT
            have hjo : oneOddIsOdd D H o (x o j) = true := by
              simp only [evenTail, mem_filter, hjR, true_and] at hjnotEv
              cases hv : oneOddIsOdd D H o (x o j) <;> simp [hv] at hjnotEv ⊢
            have h1o := hsuppT x hx j hjR
            unfold OneOddAt at h1o
            have hsub : ({a.val, o} : Finset (Fin 3)) ⊆ univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true) := by
              intro c hc
              rcases mem_insert.mp hc with rfl | hc
              · exact mem_filter.mpr ⟨mem_univ _, hodd.2⟩
              · rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨mem_univ _, hjo⟩
            have hcard2 : 2 ≤ (univ.filter fun c : Fin 3 => oneOddIsOdd D H c (x c j) = true).card := by
              calc
                2 = ({a.val, o} : Finset (Fin 3)).card := by simp [a.property]
                _ ≤ _ := card_le_card hsub
            omega
          · simp
        simp [h0]
      -- Second sum is >= -S.card * H a.val * energy ψT by one_odd_even_swap_bound!
      have hev_bd : -(S.card : ℝ) * (H a.val : ℝ) * energy ψT ≤
          ∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (fun x =>
            if oneOddIsOdd D H a.val (x a.val i) = false ∧ oneOddIsOdd D H a.val (x a.val j) = false then
              sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) := by
        calc
          -(S.card : ℝ) * (H a.val : ℝ) * energy ψT
            = ∑ _i ∈ S, -(H a.val : ℝ) * energy ψT := by simp; ring
          _ ≤ ∑ i ∈ S, ∑ j ∈ T_ev, pair ψT (fun x =>
              if oneOddIsOdd D H a.val (x a.val i) = false ∧ oneOddIsOdd D H a.val (x a.val j) = false then
                sAct (oneOddIsOdd D H) (bank a.val (swap i j)) ψT x else 0) :=
            sum_le_sum fun i hi =>
              one_odd_even_swap_bound a.val (fun hiT => disjoint_left.mp hdis hi (hT hiT)) ψT
      rw [hJ_eq]
      linarith
    -- Term I = univ: >= -S.card^2 * H o * energy ψT by one_odd_paired_swap_bound!
    have h_univ : -(S.card : ℝ) ^ 2 * (H o : ℝ) * energy ψT ≤
        ∑ j : T_ev, ∑ s : ↥(univ : Finset (Other o)) → S,
          pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks univ s j.val)) ψT) := by
      rw [sum_comm]
      have hcard_fun : Fintype.card (↥(univ : Finset (Other o)) → S) = S.card ^ 2 := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_univ]
        simp [Other, Fintype.card_subtype_compl]
      calc
        -(S.card : ℝ) ^ 2 * (H o : ℝ) * energy ψT
          = ∑ _s : ↥(univ : Finset (Other o)) → S, -(H o : ℝ) * energy ψT := by
            rw [sum_const, card_univ, hcard_fun, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ s : ↥(univ : Finset (Other o)) → S, ∑ j : T_ev,
              pair ψT (sAct (oneOddIsOdd D H) (liftPair3' o (picks univ s j.val)) ψT) :=
          sum_le_sum fun s _ => one_odd_paired_swap_bound o hdis hT s hdiagR
    -- Combine all three terms!
    have hsingle_sum := sum_le_sum (s := (univ : Finset (Other o))) fun a _ => h_single a
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum] at hsingle_sum
    rw [h_empty] at htotal
    rw [sum_add_distrib]
    linarith
  -- Sum hfiber over all T_ev ∈ R.powerset!
  have hsum := sum_le_sum (s := R.powerset) fun T_ev hT => hfiber T_ev (mem_powerset.mp hT)
  rw [← mul_sum] at hsum
  have he_tot : ∑ T_ev ∈ R.powerset, energy (tailFiber o R T_ev ψ) = energy ψ := by
    simp only [energy, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hmem : evenTail o R x ∈ R.powerset := mem_powerset.mpr (filter_subset _ _)
    simp [tailFiber, apply_ite, ite_mul, hmem]
  have hL_tot (a : Other o) :
      ∑ T_ev ∈ R.powerset, pair (tailFiber o R T_ev ψ) (L_op R a.val (tailFiber o R T_ev ψ)) =
        pair ψ (L_op R a.val ψ) := by
    simp only [pair, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hmem : evenTail o R x ∈ R.powerset := mem_powerset.mpr (filter_subset _ _)
    simp [tailFiber, L_op, apply_ite, ite_mul, hmem]
  have hJ_tot (a : Other o) :
      ∑ T_ev ∈ R.powerset, pair (tailFiber o R T_ev ψ) (J_op S R a.val (tailFiber o R T_ev ψ)) =
        pair ψ (J_op S R a.val ψ) := by
    simp only [pair, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hmem : evenTail o R x ∈ R.powerset := mem_powerset.mpr (filter_subset _ _)
    have hterm (T_ev : Finset T) :
        (J_op S R a.val (tailFiber o R T_ev ψ) x * conj (tailFiber o R T_ev ψ x)).re =
        if evenTail o R x = T_ev then (J_op S R a.val ψ x * conj (ψ x)).re else 0 := by
      by_cases hx : evenTail o R x = T_ev
      · rw [ite_eq_left hx]
        have hJe : J_op S R a.val (tailFiber o R T_ev ψ) x = J_op S R a.val ψ x := by
          unfold J_op
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          split_ifs
          · unfold sAct tailFiber
            rw [evenTail_sMove_bank a.property, ite_eq_left hx]
          · rfl
        rw [hJe]
        simp [tailFiber, hx]
      · rw [ite_eq_right hx]
        simp [tailFiber, hx]
    simp_rw [hterm]
    simp [hmem]
  rw [he_tot] at hsum
  have hlhs :
      (∑ T_ev ∈ R.powerset, ∑ a : Other o,
        (pair (tailFiber o R T_ev ψ) (L_op R a.val (tailFiber o R T_ev ψ)) +
         pair (tailFiber o R T_ev ψ) (J_op S R a.val (tailFiber o R T_ev ψ)))) =
      ∑ a : Other o, (pair ψ (L_op R a.val ψ) + pair ψ (J_op S R a.val ψ)) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_add_distrib, hL_tot a, hJ_tot a]
  rwa [hlhs] at hsum

/-- Averaging the omitted-bank inequality over all three omitted banks `o = 0, 1, 2`
yields `sum_a (<L_a> + <J_a>) <= (3/2) * (2*b + b^2) * H_max * energy ψ <= (9/2) * b^2 * H_max * energy ψ`. -/
theorem one_odd_three_bank_average {A S : Finset T} {H_max : ℕ}
    (hH : ∀ a : Fin 3, H a ≤ H_max) (hb : 1 ≤ S.card)
    {F : SForm (OneOddAlpha D H) T}
    (hdiag : sDiag (oneOddIsOdd D H) A F) (hSA : S ⊆ A)
    (hsupp : OneOddSupport A F)
    (hmax : ∀ j ∈ A \ S, sProject (oneOddIsOdd D H) (insert j S) F = 0) :
    let R := A \ S
    let ψ := sProject (oneOddIsOdd D H) S F
    ∑ a : Fin 3, (pair ψ (L_op R a ψ) + pair ψ (J_op S R a ψ)) ≤
      (9 / 2 : ℝ) * (S.card : ℝ) ^ 2 * (H_max : ℝ) * energy ψ := by
  intro R ψ
  have hbound (o : Fin 3) :
      ∑ a : Other o, (pair ψ (L_op R a.val ψ) + pair ψ (J_op S R a.val ψ)) ≤
        (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * (H_max : ℝ) * energy ψ := by
    refine (one_odd_omitted_bank_bound o hdiag hSA hsupp hmax).trans ?_
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
    have hsumH : ∑ a : Other o, (H a.val : ℝ) ≤ 2 * (H_max : ℝ) := by
      have hcard : Fintype.card (Other o) = 2 := by simp [Other, Fintype.card_subtype_compl]
      calc
        ∑ a : Other o, (H a.val : ℝ) ≤ ∑ _a : Other o, (H_max : ℝ) :=
          sum_le_sum fun a _ => Nat.cast_le.mpr (hH a.val)
        _ = 2 * (H_max : ℝ) := by rw [sum_const, card_univ, hcard, nsmul_eq_mul]; norm_num
    have hHo : (H o : ℝ) ≤ (H_max : ℝ) := Nat.cast_le.mpr (hH o)
    nlinarith [sq_nonneg (S.card : ℝ), Nat.cast_nonneg (α := ℝ) S.card]
  have hsum3 := sum_le_sum (s := (univ : Finset (Fin 3))) fun o _ => hbound o
  -- On LHS, each bank a : Fin 3 appears in Other o for exactly 2 values of o.
  have hlhs :
      (∑ o : Fin 3, ∑ a : Other o, (pair ψ (L_op R a.val ψ) + pair ψ (J_op S R a.val ψ))) =
      2 * ∑ a : Fin 3, (pair ψ (L_op R a ψ) + pair ψ (J_op S R a ψ)) := by
    let g (a : Fin 3) := pair ψ (L_op R a ψ) + pair ψ (J_op S R a ψ)
    have h_o (o : Fin 3) : ∑ a : Other o, g a.val = (∑ a : Fin 3, g a) - g o := by
      have h1 : (∑ a : Fin 3, g a) = g o + ∑ a ∈ univ.erase o, g a :=
        (add_sum_erase univ g (mem_univ o)).symm
      have h2 : ∑ a : Other o, g a.val = ∑ a ∈ univ.erase o, g a := by
        refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
        · intro a _; exact mem_erase.mpr ⟨a.property, mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro b hb; exact ⟨⟨b, (mem_erase.mp hb).1⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      linarith
    change ∑ o : Fin 3, ∑ a : Other o, g a.val = 2 * ∑ a : Fin 3, g a
    simp_rw [h_o]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [hlhs] at hsum3
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum3
  norm_num at hsum3
  have hbR : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hb
  have hb2 : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  have hE : 0 ≤ energy ψ := energy_nonneg ψ
  have hHm : 0 ≤ (H_max : ℝ) := Nat.cast_nonneg H_max
  have hstep : (3 / 2 : ℝ) * (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * (H_max : ℝ) * energy ψ ≤
      (9 / 2 : ℝ) * (S.card : ℝ) ^ 2 * (H_max : ℝ) * energy ψ := by
    have h1 : (3 / 2 : ℝ) * (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) ≤ (9 / 2 : ℝ) * (S.card : ℝ) ^ 2 := by
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hHm) hE
  linarith

/-- Pigeonhole over orthogonal tail-type components: if `energy ψ = sum_ν energy (ψ_ν) > 0`
and each component satisfies `U_a ν * energy (ψ_ν) <= pair (ψ_ν) (L_a + J_a) (ψ_ν)`
with total average `<= B * energy ψ`, then some nonzero component satisfies `sum_a U_a ν <= B`. -/
theorem exists_supported_tail_bound {Ω : Type*} (s : Finset Ω)
    (e : Ω → ℝ) (U : Ω → Fin 3 → ℕ) (B : ℝ)
    (he_nonneg : ∀ ν ∈ s, 0 ≤ e ν)
    (he_pos : 0 < ∑ ν ∈ s, e ν)
    (havg : ∑ ν ∈ s, (∑ a : Fin 3, (U ν a : ℝ)) * e ν ≤ B * ∑ ν ∈ s, e ν) :
    ∃ ν ∈ s, 0 < e ν ∧ ∑ a : Fin 3, (U ν a : ℝ) ≤ B := by
  by_contra! hall
  have hstrict : B * ∑ ν ∈ s, e ν < ∑ ν ∈ s, (∑ a : Fin 3, (U ν a : ℝ)) * e ν := by
    rw [mul_sum]
    have hex : ∃ ν ∈ s, 0 < e ν := by
      by_contra! hle
      have h0 : ∑ ν ∈ s, e ν ≤ 0 := sum_nonpos fun ν hν => hle ν hν
      linarith
    obtain ⟨ν₀, hν₀s, hν₀pos⟩ := hex
    refine sum_lt_sum ?_ ⟨ν₀, hν₀s, ?_⟩
    · intro ν hν
      rcases (he_nonneg ν hν).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, mul_zero]
      · exact (mul_lt_mul_of_pos_right (hall ν hν hpos) hpos).le
    · exact mul_lt_mul_of_pos_right (hall ν₀ hν₀s hν₀pos) hν₀pos
  linarith

/-- Single-species support on `A`: every slot in `A` is odd in bank `a` and even in all other banks. -/
def SingleSpeciesSupport (a : Fin 3) (A : Finset T) (f : SForm (OneOddAlpha D H) T) : Prop :=
  ∀ x, f x ≠ 0 → ∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = a)

omit [Fintype T] [LinearOrder T] in
theorem SingleSpeciesSupport.mono {a : Fin 3} {A B : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hf : SingleSpeciesSupport a A f) (hBA : B ⊆ A) : SingleSpeciesSupport a B f :=
  fun x hx j hj => hf x hx j (hBA hj)

omit [Fintype T] [LinearOrder T] in
theorem SingleSpeciesSupport.oneOdd {a : Fin 3} {A : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hf : SingleSpeciesSupport a A f) : OneOddSupport A f := by
  intro x hx j hj
  unfold OneOddAt
  have hflt : (univ.filter fun b : Fin 3 => oneOddIsOdd D H b (x b j) = true) = {a} := by
    ext b
    simp [hf x hx j hj b]
  rw [hflt, card_singleton]

theorem SingleSpeciesSupport.sProject_on {a : Fin 3} {A S : Finset T}
    {f : SForm (OneOddAlpha D H) T} (hf : SingleSpeciesSupport a A f) (hSA : S ⊆ A) :
    SingleSpeciesSupport a A (sProject (oneOddIsOdd D H) S f) := by
  intro x hx j hj b
  unfold sProject at hx
  rw [div_ne_zero_iff] at hx
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hx.1
  have hne : f (sMove p.val x) ≠ 0 := right_ne_zero_of_mul hp
  have hinv_on : On S (p.val b)⁻¹ := fun k hk => Perm.inv_eq_iff_eq.mpr (p.property b k hk).symm
  have hj' : (p.val b)⁻¹ j ∈ A := by
    by_cases hjS : j ∈ S
    · exact hSA (hinv_on.mem hjS)
    · rwa [hinv_on j hjS]
  simpa [sMove] using hf (sMove p.val x) hne ((p.val b)⁻¹ j) hj' b

private theorem one_species_even_bank_bound {a c : Fin 3} (hca : c ≠ a)
    {A S R : Finset T} {H_max : ℕ} (hSA : S ⊆ A) (hRA : R ⊆ A) (hdis : Disjoint S R)
    (hH : H c ≤ H_max) {ψ : SForm (OneOddAlpha D H) T}
    (hsuppA : SingleSpeciesSupport a A ψ) :
    -(S.card : ℝ) * (H_max : ℝ) * energy ψ ≤
      ∑ i ∈ S, ∑ j ∈ R, pair ψ (sAct (oneOddIsOdd D H) (bank c (swap i j)) ψ) := by
  have hrew : ∑ i ∈ S, ∑ j ∈ R, pair ψ (sAct (oneOddIsOdd D H) (bank c (swap i j)) ψ) =
      ∑ i ∈ S, ∑ j ∈ R, pair ψ (fun x =>
        if oneOddIsOdd D H c (x c i) = false ∧ oneOddIsOdd D H c (x c j) = false then
          sAct (oneOddIsOdd D H) (bank c (swap i j)) ψ x else 0) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    unfold pair dot
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ψ x = 0
    · rw [hx, map_zero, mul_zero, mul_zero]
    · have hi' : oneOddIsOdd D H c (x c i) = false := by
        simpa [hca] using hsuppA x hx i (hSA hi) c
      have hj' : oneOddIsOdd D H c (x c j) = false := by
        simpa [hca] using hsuppA x hx j (hRA hj) c
      simp only [hi', hj', and_self, ite_true]
  rw [hrew]
  have hHle : (H c : ℝ) ≤ (H_max : ℝ) := Nat.cast_le.mpr hH
  calc
    -(S.card : ℝ) * (H_max : ℝ) * energy ψ
      ≤ -(S.card : ℝ) * (H c : ℝ) * energy ψ := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (energy_nonneg ψ)]
    _ = ∑ _i ∈ S, -(H c : ℝ) * energy ψ := by simp; ring
    _ ≤ ∑ i ∈ S, ∑ j ∈ R, pair ψ (fun x =>
          if oneOddIsOdd D H c (x c i) = false ∧ oneOddIsOdd D H c (x c j) = false then
            sAct (oneOddIsOdd D H) (bank c (swap i j)) ψ x else 0) :=
        sum_le_sum fun i hi =>
          one_odd_even_swap_bound c (disjoint_left.mp hdis hi) ψ

private theorem one_species_odd_bank_eq {a : Fin 3}
    {A S R : Finset T} (hSA : S ⊆ A) (hRA : R ⊆ A)
    {ψ : SForm (OneOddAlpha D H) T} (hsuppA : SingleSpeciesSupport a A ψ) :
    ∑ i ∈ S, ∑ j ∈ R, pair ψ (sAct (oneOddIsOdd D H) (bank a (swap i j)) ψ) =
      pair ψ (J_op S R a ψ) := by
  unfold J_op
  rw [pair_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [pair_sum]
  refine sum_congr rfl fun j hj => ?_
  unfold pair dot
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : ψ x = 0
  · rw [hx, map_zero, mul_zero, mul_zero]
  · have hi' : oneOddIsOdd D H a (x a i) = true := by simpa using hsuppA x hx i (hSA hi) a
    have hj' : oneOddIsOdd D H a (x a j) = true := by simpa using hsuppA x hx j (hRA hj) a
    simp only [hi', hj', and_self, ite_true]

/-- S (8) omitted-bank inequality on a single species `a`: when bank `a` is all-odd on `A` and
the other two banks are all-even on `A`, omitting an even bank `o != a` gives
`<L_a + J_a> <= (b * H_{other} + b^2 * H_o) * energy ψ <= 2 * b^2 * H_max * energy ψ`. -/
theorem one_species_omitted_bank_bound (a o : Fin 3) (hao : a ≠ o) {A S : Finset T} {H_max : ℕ}
    (hH : ∀ b : Fin 3, b ≠ a → H b ≤ H_max) (hb : 1 ≤ S.card)
    {F : SForm (OneOddAlpha D H) T}
    (hdiag : sDiag (oneOddIsOdd D H) A F) (hSA : S ⊆ A)
    (hsupp : SingleSpeciesSupport a A F)
    (hmax : ∀ j ∈ A \ S, sProject (oneOddIsOdd D H) (insert j S) F = 0) :
    let R := A \ S
    let ψ := sProject (oneOddIsOdd D H) S F
    pair ψ (L_op R a ψ) + pair ψ (J_op S R a ψ) ≤
      2 * (S.card : ℝ) ^ 2 * (H_max : ℝ) * energy ψ := by
  intro R ψ
  have hdis : Disjoint S R := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have hdiagR : sDiag (oneOddIsOdd D H) R ψ := (hdiag.mono _ sdiff_subset).sProject _ hdis
  have hsuppA : SingleSpeciesSupport a A ψ := hsupp.sProject_on hSA
  have hψ_fiber : tailFiber o R R ψ = ψ := by
    funext x
    unfold tailFiber
    by_cases hx : ψ x = 0
    · simp [hx]
    · have hev : evenTail o R x = R := by
        ext j
        simp only [evenTail, mem_filter, and_iff_left_iff_imp]
        intro hjR
        have := hsuppA x hx j (sdiff_subset hjR) o
        simpa [hao.symm] using this
      simp [hev]
  -- Coset sum vanishes at every j ∈ R.
  have hcoset_zero (j : R) :
      ∑ I : Finset (Other o), ∑ s : I → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψ) = 0 := by
    have hjA := (mem_sdiff.mp j.property).1
    have hjnotS := (mem_sdiff.mp j.property).2
    have hcos := sEnergy_two_coset (oneOddIsOdd D H) o hdiag hSA hjA hjnotS
    rw [hmax j.val j.property] at hcos
    simp only [energy, dot, Pi.zero_apply, map_zero, mul_zero, sum_const_zero, Complex.zero_re,
      zero_mul] at hcos
    exact hcos.symm
  have htotal : (∑ j : R, ∑ I : Finset (Other o), ∑ s : I → S,
      pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψ)) = 0 :=
    sum_eq_zero fun j _ => hcoset_zero j
  rw [sum_comm] at htotal
  rw [sum_finset_other_split o (fun I => ∑ j : R, ∑ s : I → S,
    pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks I s j.val)) ψ))] at htotal
  -- Term I = ∅ equals pair ψ (L_op R a ψ) (= |R| * energy ψ).
  have h_empty : (∑ j : R, ∑ s : (∅ : Finset (Other o)) → S,
      pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks ∅ s j.val)) ψ)) =
      pair ψ (L_op R a ψ) := by
    have hid (j : R) (s : (∅ : Finset (Other o)) → S) :
        liftPair3' o (picks ∅ s j.val) = 1 := by
      funext b; by_cases hb' : b ≠ o <;> simp [liftPair3', picks, hb']
    simp_rw [hid, sAct_one]
    have h1 : (∑ _j : R, ∑ _s : (∅ : Finset (Other o)) → S, pair ψ ψ) = (R.card : ℝ) * energy ψ := by
      simp [energy, pair]
    rw [h1]
    unfold energy pair dot
    have hre : (R.card : ℝ) * (∑ x, ψ x * conj (ψ x)).re =
        ((R.card : ℂ) * ∑ x, ψ x * conj (ψ x)).re := by simp [Complex.mul_re]
    rw [hre]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ψ x = 0
    · rw [hx]; simp [L_op]
    · have hflt : (R.filter fun j => oneOddIsOdd D H a (x a j) = true) = R := by
        ext j; simp only [mem_filter, and_iff_left_iff_imp]
        intro hjR; simpa using hsuppA x hx j (sdiff_subset hjR) a
      simp only [L_op, hflt]
      ring
  -- For c : Other o, rewrite single-bank sum as ∑ i ∈ S, ∑ j ∈ R, pair ψ (sAct (bank c.val (swap i j)) ψ).
  have hsingle_rew (c : Other o) :
      (∑ j : R, ∑ s : ({c} : Finset (Other o)) → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks {c} s j.val)) ψ)) =
      ∑ i ∈ S, ∑ j ∈ R, pair ψ (sAct (oneOddIsOdd D H) (bank c.val (swap i j)) ψ) := by
    rw [sum_comm]
    let eS : (({c} : Finset (Other o)) → S) ≃ S :=
      { toFun := fun s => s ⟨c, mem_singleton_self c⟩
        invFun := fun i _ => i
        left_inv := fun s => by funext ⟨x, hx⟩; obtain rfl := mem_singleton.mp hx; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eS.symm, ← Finset.sum_attach S]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach R]
    refine sum_congr rfl fun j _ => ?_
    congr 2
    funext b
    by_cases hbc : b = c.val
    · subst hbc
      simp only [liftPair3', picks, bank, eS, mem_singleton, dite_true, ite_true,
        Equiv.coe_fn_symm_mk, dite_eq_left c.property]
      ext t
      by_cases h1 : t = i.val <;> by_cases h2 : t = j.val <;> simp [swap_apply_def, h1, h2]
    · by_cases hbo : b = o
      · subst hbo; simp [liftPair3', bank, hbc]
      · have hne : (⟨b, hbo⟩ : Other o) ≠ c := fun h => hbc (congrArg Subtype.val h)
        simp [liftPair3', picks, bank, hbo, hbc, hne]
  have hsingle_a :
      (∑ j : R, ∑ s : ({⟨a, hao⟩} : Finset (Other o)) → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks {⟨a, hao⟩} s j.val)) ψ)) =
      pair ψ (J_op S R a ψ) := by
    rw [hsingle_rew ⟨a, hao⟩]
    exact one_species_odd_bank_eq hSA sdiff_subset hsuppA
  have hsingle_other (c : Other o) (hca : c.val ≠ a) :
      -(S.card : ℝ) * (H_max : ℝ) * energy ψ ≤
      ∑ j : R, ∑ s : ({c} : Finset (Other o)) → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks {c} s j.val)) ψ) := by
    rw [hsingle_rew c]
    exact one_species_even_bank_bound hca hSA sdiff_subset hdis (hH c.val hca) hsuppA
  -- Split ∑ c : Other o into ⟨a, hao⟩ and the unique other bank b.
  have hsingle_tot :
      pair ψ (J_op S R a ψ) - (S.card : ℝ) * (H_max : ℝ) * energy ψ ≤
      ∑ c : Other o, ∑ j : R, ∑ s : ({c} : Finset (Other o)) → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks {c} s j.val)) ψ) := by
    rw [← add_sum_erase _ _ (mem_univ (⟨a, hao⟩ : Other o)), hsingle_a]
    have herase_card : ((univ : Finset (Other o)).erase ⟨a, hao⟩).card = 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      simp [Other, Fintype.card_subtype_compl]
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp herase_card
    have hba : b.val ≠ a := by
      have hmem : b ∈ (univ : Finset (Other o)).erase ⟨a, hao⟩ := hb_eq ▸ mem_singleton_self b
      intro h; exact (mem_erase.mp hmem).1 (Subtype.ext h)
    rw [hb_eq, sum_singleton]
    linarith [hsingle_other b hba]
  -- Term I = univ: >= -S.card^2 * H_max * energy ψ via one_odd_paired_swap_bound.
  have h_univ : -(S.card : ℝ) ^ 2 * (H_max : ℝ) * energy ψ ≤
      ∑ j : R, ∑ s : ↥(univ : Finset (Other o)) → S,
        pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks univ s j.val)) ψ) := by
    rw [sum_comm]
    have hcard_fun : Fintype.card (↥(univ : Finset (Other o)) → S) = S.card ^ 2 := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_univ]
      simp [Other, Fintype.card_subtype_compl]
    have hHo : (H o : ℝ) ≤ (H_max : ℝ) := Nat.cast_le.mpr (hH o hao.symm)
    calc
      -(S.card : ℝ) ^ 2 * (H_max : ℝ) * energy ψ
        ≤ -(S.card : ℝ) ^ 2 * (H o : ℝ) * energy ψ := by
          nlinarith [mul_nonneg (sq_nonneg (S.card : ℝ)) (energy_nonneg ψ)]
      _ = ∑ _s : ↥(univ : Finset (Other o)) → S, -(H o : ℝ) * energy ψ := by
          rw [sum_const, card_univ, hcard_fun, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ s : ↥(univ : Finset (Other o)) → S, ∑ j : R,
            pair ψ (sAct (oneOddIsOdd D H) (liftPair3' o (picks univ s j.val)) ψ) := by
          refine sum_le_sum fun s _ => ?_
          have hbd := one_odd_paired_swap_bound o hdis subset_rfl s hdiagR
          simpa only [hψ_fiber] using hbd
  -- Combine all terms: (S.card + S.card^2) <= 2 * S.card^2 since S.card >= 1.
  rw [h_empty] at htotal
  have hbR : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hb
  have hb2 : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  have hE : 0 ≤ energy ψ := energy_nonneg ψ
  have hHm : 0 ≤ (H_max : ℝ) := Nat.cast_nonneg H_max
  have hHmE : 0 ≤ (H_max : ℝ) * energy ψ := mul_nonneg hHm hE
  nlinarith

/-- Species projection fixing the odd bank `σ j : Fin 3` at every slot `j ∈ A` (Section 2 tail). -/
def speciesProj (A : Finset T) (σ : T → Fin 3) (f : SForm (OneOddAlpha D H) T) :
    SForm (OneOddAlpha D H) T :=
  fun x => if ∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = σ j) then f x else 0

/-- Slots of `A` assigned to species `a : Fin 3` under `σ`. -/
def speciesPart (A : Finset T) (σ : T → Fin 3) (a : Fin 3) : Finset T :=
  A.filter fun j => σ j = a

omit [Fintype T] [LinearOrder T] in
theorem speciesPart_subset (A : Finset T) (σ : T → Fin 3) (a : Fin 3) :
    speciesPart A σ a ⊆ A := filter_subset _ _

omit [Fintype T] [LinearOrder T] in
theorem speciesPart_disjoint (A : Finset T) (σ : T → Fin 3) {a b : Fin 3} (hab : a ≠ b) :
    Disjoint (speciesPart A σ a) (speciesPart A σ b) := by
  rw [disjoint_left]
  intro j ha hb
  exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

omit [Fintype T] in
theorem speciesPart_biUnion (A : Finset T) (σ : T → Fin 3) :
    (univ : Finset (Fin 3)).biUnion (speciesPart A σ) = A := by
  ext j
  simp only [mem_biUnion, mem_univ, true_and, speciesPart, mem_filter]
  exact ⟨fun ⟨_, hA, _⟩ => hA, fun hA => ⟨σ j, hA, rfl⟩⟩

omit [Fintype T] in
theorem speciesPart_card_sum (A : Finset T) (σ : T → Fin 3) :
    ∑ a : Fin 3, (speciesPart A σ a).card = A.card := by
  rw [← card_biUnion (fun a _ b _ hab => speciesPart_disjoint A σ hab), speciesPart_biUnion]

/-- Unconditional existence of a nonzero species assignment on any nonzero one-odd vector. -/
theorem exists_nonzero_speciesProj {A : Finset T} {f : SForm (OneOddAlpha D H) T}
    (hsupp : OneOddSupport A f) (hne : f ≠ 0) :
    ∃ σ : T → Fin 3, speciesProj A σ f ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hex : ∀ j ∈ A, ∃ a : Fin 3, oneOddIsOdd D H a (x₀ a j) = true := by
    intro j hj
    have h1 := hsupp x₀ hx₀ j hj
    unfold OneOddAt at h1
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (univ.filter fun b : Fin 3 =>
      oneOddIsOdd D H b (x₀ b j) = true).card)
    exact ⟨a, (mem_filter.mp ha).2⟩
  let σ : T → Fin 3 := fun j => if hj : j ∈ A then Classical.choose (hex j hj) else 0
  refine ⟨σ, fun h0 => hx₀ ?_⟩
  have hval := congrFun h0 x₀
  have hmatch : ∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x₀ b j) = decide (b = σ j) := by
    intro j hj b
    have hσ : oneOddIsOdd D H (σ j) (x₀ (σ j) j) = true := by
      dsimp only [σ]
      rw [dite_eq_left hj]
      exact Classical.choose_spec (hex j hj)
    by_cases hba : b = σ j
    · subst hba; simpa using hσ
    · simp only [hba, decide_false]
      by_contra hne'
      have hbt : oneOddIsOdd D H b (x₀ b j) = true := by
        cases hv : oneOddIsOdd D H b (x₀ b j) <;> simp [hv] at hne' ⊢
      have h1 := hsupp x₀ hx₀ j hj
      unfold OneOddAt at h1
      have hsub : ({b, σ j} : Finset (Fin 3)) ⊆
          univ.filter (fun c : Fin 3 => oneOddIsOdd D H c (x₀ c j) = true) := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_filter.mpr ⟨mem_univ _, hbt⟩
        · rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨mem_univ _, hσ⟩
      have hcard2 : 2 ≤ (univ.filter fun c : Fin 3 => oneOddIsOdd D H c (x₀ c j) = true).card := by
        calc
          2 = ({b, σ j} : Finset (Fin 3)).card := by simp [hba]
          _ ≤ _ := card_le_card hsub
      omega
  unfold speciesProj at hval
  rw [ite_eq_left hmatch] at hval
  exact hval

/-- Inside any single species part `speciesPart A σ a`, every bank has uniform odd/even
designation, so `speciesProj A σ` commutes with every `sProject S` for `S ⊆ speciesPart A σ a`. -/
theorem speciesProj_commute_sProject {A S : Finset T} {σ : T → Fin 3} {a : Fin 3}
    (hS : S ⊆ speciesPart A σ a) (f : SForm (OneOddAlpha D H) T) :
    speciesProj A σ (sProject (oneOddIsOdd D H) S f) =
      sProject (oneOddIsOdd D H) S (speciesProj A σ f) := by
  have hinv (p : rows (Fin 3) S) (x : SWord (OneOddAlpha D H) T) :
      (∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (sMove p.val x b j) = decide (b = σ j)) ↔
      (∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = σ j)) := by
    have hσ_eq : ∀ b : Fin 3, ∀ j ∈ A, p.val b j ∈ A ∧ σ (p.val b j) = σ j := by
      intro b j hjA
      by_cases hjS : j ∈ S
      · have hpS := (p.property b).mem hjS
        have h1 := mem_filter.mp (hS hjS)
        have h2 := mem_filter.mp (hS hpS)
        exact ⟨h2.1, h2.2.trans h1.2.symm⟩
      · rw [p.property b j hjS]; exact ⟨hjA, rfl⟩
    constructor <;> intro h j hjA b
    · have hinv_on : On S (p.val b)⁻¹ :=
        fun k hk => Perm.inv_eq_iff_eq.mpr (p.property b k hk).symm
      have hpinv : (p.val b)⁻¹ j ∈ A ∧ σ ((p.val b)⁻¹ j) = σ j := by
        by_cases hjS : j ∈ S
        · have hpS := hinv_on.mem hjS
          have h1 := mem_filter.mp (hS hjS)
          have h2 := mem_filter.mp (hS hpS)
          exact ⟨h2.1, h2.2.trans h1.2.symm⟩
        · rw [hinv_on j hjS]; exact ⟨hjA, rfl⟩
      have h1 := h ((p.val b)⁻¹ j) hpinv.1 b
      rw [hpinv.2] at h1
      simpa [sMove] using h1
    · obtain ⟨hpA, hpσ⟩ := hσ_eq b j hjA
      have h1 := h (p.val b j) hpA b
      rw [hpσ] at h1
      simpa [sMove] using h1
  funext x
  unfold speciesProj sProject sAct
  by_cases hx : ∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = σ j)
  · rw [ite_eq_left hx]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    dsimp only
    rw [ite_eq_left ((hinv p x).mpr hx)]
  · rw [ite_eq_right hx]
    symm
    rw [div_eq_zero_iff]
    left
    refine sum_eq_zero fun p _ => ?_
    dsimp only
    rw [ite_eq_right (mt (hinv p x).mp hx), mul_zero]

theorem speciesProj_sDiag {A : Finset T} {σ : T → Fin 3} (a : Fin 3)
    {f : SForm (OneOddAlpha D H) T} (hdiag : sDiag (oneOddIsOdd D H) A f) :
    sDiag (oneOddIsOdd D H) (speciesPart A σ a) (speciesProj A σ f) := by
  intro π hπ
  have hinv (x : SWord (OneOddAlpha D H) T) :
      (∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (sMove (fun _ => π) x b j) = decide (b = σ j)) ↔
      (∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = σ j)) := by
    have hσ_eq : ∀ j ∈ A, π j ∈ A ∧ σ (π j) = σ j := by
      intro j hjA
      by_cases hjP : j ∈ speciesPart A σ a
      · have hpP := hπ.mem hjP
        exact ⟨(mem_filter.mp hpP).1, (mem_filter.mp hpP).2.trans (mem_filter.mp hjP).2.symm⟩
      · rw [hπ j hjP]; exact ⟨hjA, rfl⟩
    constructor <;> intro h j hjA b
    · have hinv_on : On (speciesPart A σ a) π⁻¹ :=
        fun k hk => Perm.inv_eq_iff_eq.mpr (hπ k hk).symm
      have hpinv : π⁻¹ j ∈ A ∧ σ (π⁻¹ j) = σ j := by
        by_cases hjP : j ∈ speciesPart A σ a
        · have hpP := hinv_on.mem hjP
          exact ⟨(mem_filter.mp hpP).1, (mem_filter.mp hpP).2.trans (mem_filter.mp hjP).2.symm⟩
        · rw [hinv_on j hjP]; exact ⟨hjA, rfl⟩
      have h1 := h (π⁻¹ j) hpinv.1 b
      rw [hpinv.2] at h1
      simpa [sMove] using h1
    · obtain ⟨hpA, hpσ⟩ := hσ_eq j hjA
      have h1 := h (π j) hpA b
      rw [hpσ] at h1
      simpa [sMove] using h1
  funext x
  unfold speciesProj sAct
  dsimp only
  by_cases hx : ∀ j ∈ A, ∀ b : Fin 3, oneOddIsOdd D H b (x b j) = decide (b = σ j)
  · rw [ite_eq_left ((hinv x).mpr hx), ite_eq_left hx]
    exact congrFun (hdiag.mono _ (speciesPart_subset A σ a) π hπ) x
  · rw [ite_eq_right (mt (hinv x).mp hx), ite_eq_right hx, mul_zero]

theorem speciesProj_singleSpecies {A : Finset T} {σ : T → Fin 3} (a : Fin 3)
    (f : SForm (OneOddAlpha D H) T) :
    SingleSpeciesSupport a (speciesPart A σ a) (speciesProj A σ f) := by
  intro x hx j hj b
  have hcond : ∀ k ∈ A, ∀ c : Fin 3, oneOddIsOdd D H c (x c k) = decide (c = σ k) := by
    by_contra hnot; exact hx (by simp [speciesProj, hnot])
  obtain ⟨hjA, hσj⟩ := mem_filter.mp hj
  simpa [hσj] using hcond j hjA b

/-- Lifting successive witnesses on the three species parts back to `A`. -/
theorem speciesProj_witness_lift {A : Finset T} {σ : T → Fin 3}
    {f : SForm (OneOddAlpha D H) T} {L₀ L₁ L₂ : List (Finset T)}
    (h₀ : Cover (speciesPart A σ 0) L₀)
    (h₁ : Cover (speciesPart A σ 1) L₁)
    (h₂ : Cover (speciesPart A σ 2) L₂)
    (hne : sProjections (oneOddIsOdd D H) (L₀ ++ L₁ ++ L₂) (speciesProj A σ f) ≠ 0) :
    sSurvivesOn (oneOddIsOdd D H) A f (L₀.length + L₁.length + L₂.length) := by
  have h01 : Disjoint (speciesPart A σ 0) (speciesPart A σ 1) :=
    speciesPart_disjoint A σ (by decide)
  have h02 : Disjoint (speciesPart A σ 0) (speciesPart A σ 2) :=
    speciesPart_disjoint A σ (by decide)
  have h12 : Disjoint (speciesPart A σ 1) (speciesPart A σ 2) :=
    speciesPart_disjoint A σ (by decide)
  have hunion : speciesPart A σ 0 ∪ speciesPart A σ 1 ∪ speciesPart A σ 2 = A := by
    conv_rhs => rw [← speciesPart_biUnion A σ]
    ext j
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨a, ha⟩
      fin_cases a
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
  have hcov : Cover A (L₀ ++ L₁ ++ L₂) := by
    rw [← hunion]
    exact cover_append_disjoint (disjoint_union_left.mpr ⟨h02, h12⟩)
      (cover_append_disjoint h01 h₀ h₁) h₂
  have hcomm : ∀ S ∈ L₀ ++ L₁ ++ L₂, ∀ g : SForm (OneOddAlpha D H) T,
      speciesProj A σ (sProject (oneOddIsOdd D H) S g) =
      sProject (oneOddIsOdd D H) S (speciesProj A σ g) := by
    intro S hS g
    rcases List.mem_append.mp hS with h01m | h2m
    · rcases List.mem_append.mp h01m with h0m | h1m
      · exact speciesProj_commute_sProject (cover_subset_of_mem h₀ h0m) g
      · exact speciesProj_commute_sProject (cover_subset_of_mem h₁ h1m) g
    · exact speciesProj_commute_sProject (cover_subset_of_mem h₂ h2m) g
  have hne_f : sProjections (oneOddIsOdd D H) (L₀ ++ L₁ ++ L₂) f ≠ 0 := by
    intro h0
    apply hne
    rw [← sProjections_commute_of_commute _ (speciesProj A σ) _ hcomm f, h0]
    funext x; simp [speciesProj]
  exact ⟨L₀ ++ L₁ ++ L₂, hcov, by simp; omega, hne_f⟩

end OneOddOperators

end SecantAboveThree
