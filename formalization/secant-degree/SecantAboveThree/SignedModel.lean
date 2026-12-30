import SecantDegree.TwoBank
import SecantDegree.Width
import SecantAboveThree.Regions
import Mathlib.Data.Finset.Sort

/-!
# Concrete Signed Three-Bank Model, Omitted-Bank Coset Expansion, and Unitary Star Bound

Unconditional formalization of the signed three-bank tensor Hilbert space used in Sections 1 to 3:
1. Exact cocycle-verified signed bank permutation representation `sAct`.
2. Signed omitted-bank identity `sOmit_bank` and two-bank coset expansion `sCoset_two` / `sEnergy_two_coset`.
3. General unitary `UnitaryStar` lower bound (extending `SecantDegree.StarAction.tail_bound`
   to signed unitary involutions).
4. Entirely-odd singleton bound `E.card <= (Q + U)^3` (Section 3).
5. Commutation of total-count region projections with block projections inside X, Y, Z (Section 3).
-/

noncomputable section
namespace SecantAboveThree
open Finset Equiv SecantDegree
open scoped Classical ComplexConjugate

section OddSign
variable {T β : Type} [Fintype T] [LinearOrder T]

/-- Positions in `T` where `w` carries an odd letter. -/
def oddPos (isO : β → Bool) (w : T → β) : Finset T :=
  univ.filter fun j => isO (w j) = true

omit [LinearOrder T] in
theorem oddPos_comp_card (isO : β → Bool) (w : T → β) (π : Perm T) :
    (oddPos isO (w ∘ π)).card = (oddPos isO w).card := by
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    simpa [oddPos] using hj
  · intro a _ b _ hab
    exact π.injective hab
  · intro j hj
    refine ⟨π⁻¹ j, ?_, Equiv.apply_symm_apply π j⟩
    simpa [oddPos] using hj

private theorem oddPermFun_exists (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) (r : Fin k) :
    ∃ s : Fin k, (oddPos isO w).orderEmbOfFin h1 s =
      π ((oddPos isO (w ∘ π)).orderEmbOfFin h2 r) := by
  have hmem2 : (oddPos isO (w ∘ π)).orderEmbOfFin h2 r ∈ oddPos isO (w ∘ π) :=
    orderEmbOfFin_mem (oddPos isO (w ∘ π)) h2 r
  have hmem1 : π ((oddPos isO (w ∘ π)).orderEmbOfFin h2 r) ∈ oddPos isO w :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem2).2⟩
  have hrange : π ((oddPos isO (w ∘ π)).orderEmbOfFin h2 r) ∈
      Set.range ((oddPos isO w).orderEmbOfFin h1) := by
    rw [range_orderEmbOfFin]
    exact hmem1
  exact hrange

private def oddPermFun (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) (r : Fin k) : Fin k :=
  Classical.choose (oddPermFun_exists isO w π k h1 h2 r)

private theorem oddPermFun_spec (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) (r : Fin k) :
    (oddPos isO w).orderEmbOfFin h1 (oddPermFun isO w π k h1 h2 r) =
      π ((oddPos isO (w ∘ π)).orderEmbOfFin h2 r) :=
  Classical.choose_spec (oddPermFun_exists isO w π k h1 h2 r)

/-- Induced permutation on `Fin k` transporting ordered odd positions of `w ∘ π` to those of `w`. -/
def oddPermAux (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) : Perm (Fin k) :=
  have hinj : Function.Injective (oddPermFun isO w π k h1 h2) := by
    intro r₁ r₂ heq
    apply ((oddPos isO (w ∘ π)).orderEmbOfFin h2).injective
    apply π.injective
    rw [← oddPermFun_spec isO w π k h1 h2 r₁, ← oddPermFun_spec isO w π k h1 h2 r₂, heq]
  Equiv.ofBijective (oddPermFun isO w π k h1 h2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

theorem oddPermAux_spec (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) (r : Fin k) :
    (oddPos isO w).orderEmbOfFin h1 (oddPermAux isO w π k h1 h2 r) =
      π ((oddPos isO (w ∘ π)).orderEmbOfFin h2 r) :=
  oddPermFun_spec isO w π k h1 h2 r

theorem oddPermAux_one (isO : β → Bool) (w : T → β) (k : ℕ) (h1 : (oddPos isO w).card = k) :
    oddPermAux isO w 1 k h1 h1 = 1 := by
  refine Equiv.ext fun r => ?_
  apply ((oddPos isO w).orderEmbOfFin h1).injective
  simpa using oddPermAux_spec isO w 1 k h1 h1 r

theorem oddPermAux_mul (isO : β → Bool) (w : T → β) (π ρ : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k)
    (h2 : (oddPos isO (w ∘ π)).card = k)
    (h3 : (oddPos isO (w ∘ (π * ρ))).card = k) :
    oddPermAux isO w (π * ρ) k h1 h3 =
      oddPermAux isO w π k h1 h2 * oddPermAux isO (w ∘ π) ρ k h2 h3 := by
  refine Equiv.ext fun r => ?_
  apply ((oddPos isO w).orderEmbOfFin h1).injective
  rw [oddPermAux_spec, Perm.mul_apply]
  symm
  rw [Perm.mul_apply, oddPermAux_spec]
  exact congrArg π (oddPermAux_spec isO (w ∘ π) ρ k h2 h3 r)

/-- Sign of the permutation induced on the ordered odd positions of `w` by `π`. -/
def oddSign (isO : β → Bool) (w : T → β) (π : Perm T) : ℂ :=
  parity (oddPermAux isO w π (oddPos isO w).card rfl (oddPos_comp_card isO w π))

theorem oddSign_eq_aux (isO : β → Bool) (w : T → β) (π : Perm T) (k : ℕ)
    (h1 : (oddPos isO w).card = k) (h2 : (oddPos isO (w ∘ π)).card = k) :
    oddSign isO w π = parity (oddPermAux isO w π k h1 h2) := by
  subst h1
  rfl

theorem oddSign_one (isO : β → Bool) (w : T → β) : oddSign isO w 1 = 1 := by
  rw [oddSign_eq_aux isO w 1 _ rfl rfl, oddPermAux_one]
  simp [parity]

theorem oddSign_mul (isO : β → Bool) (w : T → β) (π ρ : Perm T) :
    oddSign isO w (π * ρ) = oddSign isO w π * oddSign isO (w ∘ π) ρ := by
  let k := (oddPos isO w).card
  have h1 : (oddPos isO w).card = k := rfl
  have h2 : (oddPos isO (w ∘ π)).card = k := oddPos_comp_card isO w π
  have h3 : (oddPos isO (w ∘ (π * ρ))).card = k := oddPos_comp_card isO w (π * ρ)
  rw [oddSign_eq_aux isO w (π * ρ) k h1 h3,
    oddSign_eq_aux isO w π k h1 h2,
    oddSign_eq_aux isO (w ∘ π) ρ k h2 h3,
    oddPermAux_mul isO w π ρ k h1 h2 h3, parity_mul]

private theorem parity_sq_eq_one {α : Type} [Fintype α] (σ : Perm α) :
    parity σ * parity σ = 1 := by
  unfold parity
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

private theorem parity_conj {α : Type} [Fintype α] (σ : Perm α) :
    conj (parity σ) = parity σ := by
  unfold parity
  simp

theorem oddSign_mul_self (isO : β → Bool) (w : T → β) (π : Perm T) :
    oddSign isO w π * oddSign isO w π = 1 :=
  parity_sq_eq_one _

theorem oddSign_conj (isO : β → Bool) (w : T → β) (π : Perm T) :
    conj (oddSign isO w π) = oddSign isO w π :=
  parity_conj _

theorem oddSign_inv (isO : β → Bool) (w : T → β) (π : Perm T) :
    oddSign isO (w ∘ π) π⁻¹ = oddSign isO w π := by
  have h := oddSign_mul isO w π π⁻¹
  rw [mul_inv_cancel, oddSign_one] at h
  have h2 := congrArg (oddSign isO w π * ·) h
  rw [mul_one, ← mul_assoc, oddSign_mul_self, one_mul] at h2
  exact h2.symm

private theorem orderEmbOfFin_eq_of_eq {T : Type} [LinearOrder T] {A B : Finset T} {k : ℕ}
    (hAB : A = B) (hA : A.card = k) (hB : B.card = k) (r : Fin k) :
    A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by
  subst hAB
  rfl

theorem oddSign_swap_even_even (isO : β → Bool) (w : T → β) {i j : T}
    (hi : isO (w i) = false) (hj : isO (w j) = false) :
    oddSign isO w (swap i j) = 1 := by
  have hpos : oddPos isO (w ∘ swap i j) = oddPos isO w := by
    ext t
    simp only [oddPos, mem_filter, mem_univ, true_and, Function.comp_apply]
    by_cases hti : t = i
    · subst hti; simp [hi, hj]
    by_cases htj : t = j
    · subst htj; simp [hi, hj]
    simp [swap_apply_of_ne_of_ne hti htj]
  let k := (oddPos isO w).card
  have h1 : (oddPos isO w).card = k := rfl
  have h2 : (oddPos isO (w ∘ swap i j)).card = k := by rw [hpos]
  rw [oddSign_eq_aux isO w (swap i j) k h1 h2]
  have hperm : oddPermAux isO w (swap i j) k h1 h2 = 1 := by
    refine Equiv.ext fun r => ?_
    apply ((oddPos isO w).orderEmbOfFin h1).injective
    rw [oddPermAux_spec, Perm.one_apply, orderEmbOfFin_eq_of_eq hpos h2 h1 r]
    have hmem : (oddPos isO w).orderEmbOfFin h1 r ∈ oddPos isO w := orderEmbOfFin_mem _ h1 r
    have htrue : isO (w ((oddPos isO w).orderEmbOfFin h1 r)) = true := (mem_filter.mp hmem).2
    have hnei : (oddPos isO w).orderEmbOfFin h1 r ≠ i := fun h => by rw [h, hi] at htrue; contradiction
    have hnej : (oddPos isO w).orderEmbOfFin h1 r ≠ j := fun h => by rw [h, hj] at htrue; contradiction
    exact swap_apply_of_ne_of_ne hnei hnej
  rw [hperm]
  simp [parity]

theorem oddSign_swap_odd_odd (isO : β → Bool) (w : T → β) {i j : T} (hij : i ≠ j)
    (hi : isO (w i) = true) (hj : isO (w j) = true) :
    oddSign isO w (swap i j) = -1 := by
  have hpos : oddPos isO (w ∘ swap i j) = oddPos isO w := by
    ext t
    simp only [oddPos, mem_filter, mem_univ, true_and, Function.comp_apply]
    by_cases hti : t = i
    · subst hti; simp [hi, hj]
    by_cases htj : t = j
    · subst htj; simp [hi, hj]
    simp [swap_apply_of_ne_of_ne hti htj]
  let k := (oddPos isO w).card
  have h1 : (oddPos isO w).card = k := rfl
  have h2 : (oddPos isO (w ∘ swap i j)).card = k := by rw [hpos]
  rw [oddSign_eq_aux isO w (swap i j) k h1 h2]
  let emb := (oddPos isO w).orderEmbOfFin h1
  have hi_mem : i ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj_mem : j ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact mem_filter.mpr ⟨mem_univ _, hj⟩
  obtain ⟨ri, hri⟩ := hi_mem
  obtain ⟨rj, hrj⟩ := hj_mem
  have hrij : ri ≠ rj := fun h => hij (hri.symm.trans (congrArg emb h |>.trans hrj))
  have hperm : oddPermAux isO w (swap i j) k h1 h2 = swap ri rj := by
    refine Equiv.ext fun r => ?_
    apply emb.injective
    rw [oddPermAux_spec, orderEmbOfFin_eq_of_eq hpos h2 h1 r]
    by_cases h1r : r = ri
    · subst h1r; rw [hri, swap_apply_left, swap_apply_left, hrj]
    by_cases h2r : r = rj
    · subst h2r; rw [hrj, swap_apply_right, swap_apply_right, hri]
    have hnei : emb r ≠ i := fun h => h1r (emb.injective (h.trans hri.symm))
    have hnej : emb r ≠ j := fun h => h2r (emb.injective (h.trans hrj.symm))
    rw [swap_apply_of_ne_of_ne hnei hnej, swap_apply_of_ne_of_ne h1r h2r]
  rw [hperm]
  convert parity_swap hrij

end OddSign

section SignedThreeBank
variable {T : Type} [Fintype T] [LinearOrder T]
variable {α : Fin 3 → Type} [∀ a, Fintype (α a)] (isOdd : ∀ a, α a → Bool)

abbrev SWord (α : Fin 3 → Type) (T : Type) := (a : Fin 3) → T → α a
abbrev SForm (α : Fin 3 → Type) (T : Type) := SWord α T → ℂ

def sMove (p : Fin 3 → Perm T) (x : SWord α T) : SWord α T := fun a j => x a (p a j)

omit [Fintype T] [LinearOrder T] [∀ a, Fintype (α a)] in
theorem sMove_mul (p q : Fin 3 → Perm T) (x : SWord α T) :
    sMove (p * q) x = sMove q (sMove p x) := rfl

def sShuffle (p : Fin 3 → Perm T) : Perm (SWord α T) where
  toFun := sMove p
  invFun := sMove p⁻¹
  left_inv x := by rw [← sMove_mul, mul_inv_cancel]; rfl
  right_inv x := by rw [← sMove_mul, inv_mul_cancel]; rfl

def sSign (x : SWord α T) (p : Fin 3 → Perm T) : ℂ :=
  ∏ a : Fin 3, oddSign (isOdd a) (x a) (p a)

omit [∀ a, Fintype (α a)] in
theorem sSign_one (x : SWord α T) : sSign isOdd x 1 = 1 := by
  simp [sSign, oddSign_one]

omit [∀ a, Fintype (α a)] in
theorem sSign_mul (x : SWord α T) (p q : Fin 3 → Perm T) :
    sSign isOdd x (p * q) = sSign isOdd x p * sSign isOdd (sMove p x) q := by
  unfold sSign
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  exact oddSign_mul (isOdd a) (x a) (p a) (q a)

omit [∀ a, Fintype (α a)] in
theorem sSign_conj (x : SWord α T) (p : Fin 3 → Perm T) :
    conj (sSign isOdd x p) = sSign isOdd x p := by
  unfold sSign
  rw [map_prod]
  exact prod_congr rfl fun a _ => oddSign_conj (isOdd a) (x a) (p a)

omit [∀ a, Fintype (α a)] in
theorem sSign_inv (x : SWord α T) (p : Fin 3 → Perm T) :
    sSign isOdd (sMove p x) p⁻¹ = sSign isOdd x p := by
  unfold sSign
  exact prod_congr rfl fun a _ => oddSign_inv (isOdd a) (x a) (p a)

/-- Signed three-bank permutation action `(sAct isOdd p f)(x) = sSign isOdd x p * f(sMove p x)`. -/
def sAct (p : Fin 3 → Perm T) (f : SForm α T) (x : SWord α T) : ℂ :=
  sSign isOdd x p * f (sMove p x)

omit [∀ a, Fintype (α a)] in
theorem sAct_one (f : SForm α T) : sAct isOdd 1 f = f := by
  funext x
  unfold sAct
  rw [sSign_one, one_mul]
  rfl

omit [∀ a, Fintype (α a)] in
theorem sAct_mul (p q : Fin 3 → Perm T) (f : SForm α T) :
    sAct isOdd (p * q) f = sAct isOdd p (sAct isOdd q f) := by
  funext x
  simp [sAct, sSign_mul, sMove_mul, mul_assoc]

omit [∀ a, Fintype (α a)] in
theorem sAct_add (p : Fin 3 → Perm T) (f g : SForm α T) :
    sAct isOdd p (f + g) = sAct isOdd p f + sAct isOdd p g := by
  funext x
  simp [sAct, mul_add]

omit [∀ a, Fintype (α a)] in
theorem sAct_zero (p : Fin 3 → Perm T) : sAct isOdd p (0 : SForm α T) = 0 := by
  funext x
  simp [sAct]

omit [∀ a, Fintype (α a)] in
theorem sAct_bank_comm {a b : Fin 3} (hab : a ≠ b) (π ρ : Perm T) (f : SForm α T) :
    sAct isOdd (bank a π) (sAct isOdd (bank b ρ) f) =
      sAct isOdd (bank b ρ) (sAct isOdd (bank a π) f) := by
  rw [← sAct_mul, ← sAct_mul]
  congr 1
  funext k
  by_cases hka : k = a
  · subst hka; simp [bank, hab]
  · simp [bank, hka]

theorem sAct_dot (p : Fin 3 → Perm T) (f g : SForm α T) :
    dot (sAct isOdd p f) g = dot f (sAct isOdd p⁻¹ g) := by
  unfold dot
  refine Fintype.sum_equiv (sShuffle p) _ _ fun x => ?_
  change g x * conj (sSign isOdd x p * f (sMove p x)) =
    sSign isOdd (sMove p x) p⁻¹ * g (sMove p⁻¹ (sMove p x)) * conj (f (sMove p x))
  rw [map_mul, sSign_conj, sSign_inv, ← sMove_mul, mul_inv_cancel]
  have h1 : sMove (1 : Fin 3 → Perm T) x = x := rfl
  rw [h1]
  ring

theorem sAct_pair_selfAdjoint {p : Fin 3 → Perm T} (hp : p⁻¹ = p) (f g : SForm α T) :
    pair (sAct isOdd p f) g = pair f (sAct isOdd p g) := by
  unfold pair
  rw [sAct_dot, hp]

def sSym (S : Finset T) (f : SForm α T) : Prop :=
  ∀ p : Fin 3 → Perm T, (∀ a, On S (p a)) → sAct isOdd p f = f

def sDiag (A : Finset T) (f : SForm α T) : Prop :=
  ∀ π : Perm T, On A π → sAct isOdd (fun _ => π) f = f

omit [∀ a, Fintype (α a)] in
theorem sDiag.mono {A B : Finset T} {f : SForm α T} (h : sDiag isOdd A f) (hBA : B ⊆ A) :
    sDiag isOdd B f :=
  fun π hπ => h π fun j hj => hπ j (mt (@hBA j) hj)

/-- Independent signed Reynolds average over all three banks on `S`. -/
def sProject (S : Finset T) (f : SForm α T) (x : SWord α T) : ℂ :=
  (∑ p : rows (Fin 3) S, sAct isOdd p.val f x) / Fintype.card (rows (Fin 3) S)

private def liftPair3 (o : Fin 3) (q : Other o → Perm T) (a : Fin 3) : Perm T :=
  if h : a ≠ o then q ⟨a, h⟩ else 1

omit [Fintype T] [LinearOrder T] in
private theorem liftPair3_on {o : Fin 3} {S : Finset T} {q : Other o → Perm T}
    (hq : ∀ i, On S (q i)) : ∀ a, On S (liftPair3 o q a) := by
  intro a j hj
  unfold liftPair3
  split
  · exact hq _ j hj
  · rfl

/-- Signed Reynolds average over the two banks other than `o`. -/
def sProjectTwo (o : Fin 3) (S : Finset T) (f : SForm α T) (x : SWord α T) : ℂ :=
  (∑ p : rows (Other o) S, sAct isOdd (liftPair3 o p.val) f x) / Fintype.card (rows (Other o) S)

omit [∀ a, Fintype (α a)] in
theorem sProject_sym (S : Finset T) (f : SForm α T) : sSym isOdd S (sProject isOdd S f) := by
  intro p hp
  funext x
  unfold sProject
  have hact : sAct isOdd p (fun y => (∑ q : rows (Fin 3) S, sAct isOdd q.val f y) /
      Fintype.card (rows (Fin 3) S)) x =
      (∑ q : rows (Fin 3) S, sAct isOdd (p * q.val) f x) / Fintype.card (rows (Fin 3) S) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  rw [hact]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨p, hp⟩ : rows (Fin 3) S)) _ _ fun _ => rfl

omit [∀ a, Fintype (α a)] in
theorem sSym.sProject_eq {S : Finset T} {f : SForm α T} (h : sSym isOdd S f) :
    sProject isOdd S f = f := by
  funext x
  unfold sProject
  rw [sum_congr rfl (g := fun _ => f x) (fun p _ => congrFun (h _ p.property) x)]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem sProject_selfAdjoint (S : Finset T) (f g : SForm α T) :
    dot (sProject isOdd S f) g = dot f (sProject isOdd S g) := by
  simp only [dot, sProject, map_div₀, map_sum, map_natCast, mul_div_assoc', div_mul_eq_mul_div,
    mul_sum, sum_mul, ← sum_div]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (rows (Fin 3) S)) _ _ fun p => ?_
  have hd := sAct_dot isOdd p.val f g
  simpa [dot] using hd

theorem sProject_energy (S : Finset T) (f : SForm α T) :
    pair f (sProject isOdd S f) = energy (sProject isOdd S f) := by
  unfold pair energy
  rw [sProject_selfAdjoint, (sProject_sym isOdd S f).sProject_eq]

omit [∀ a, Fintype (α a)] in
theorem sProject_absorb {S R : Finset T} (hSR : S ⊆ R) (f : SForm α T) :
    sProject isOdd R (sProject isOdd S f) = sProject isOdd R f := by
  funext x
  unfold sProject
  have h1 (p : rows (Fin 3) R) :
      sAct isOdd p.val (fun y => (∑ q : rows (Fin 3) S, sAct isOdd q.val f y) /
        Fintype.card (rows (Fin 3) S)) x =
      (∑ q : rows (Fin 3) S, sAct isOdd (p.val * q.val) f x) / Fintype.card (rows (Fin 3) S) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  simp_rw [h1, ← sum_div]
  rw [sum_comm]
  have e (q : rows (Fin 3) S) :
      ∑ p : rows (Fin 3) R, sAct isOdd (p.val * q.val) f x =
      ∑ p : rows (Fin 3) R, sAct isOdd p.val f x := by
    let a : rows (Fin 3) R := ⟨q.val, fun i j hj => q.property i j (mt (@hSR j) hj)⟩
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  simp_rw [e]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

omit [∀ a, Fintype (α a)] in
private theorem sTwo_absorb (o : Fin 3) {S A : Finset T} (hSA : S ⊆ A) (f : SForm α T) :
    sProjectTwo isOdd o A (sProjectTwo isOdd o S f) = sProjectTwo isOdd o A f := by
  funext x
  unfold sProjectTwo
  have h1 (p : rows (Other o) A) :
      sAct isOdd (liftPair3 o p.val) (fun y => (∑ q : rows (Other o) S,
        sAct isOdd (liftPair3 o q.val) f y) / Fintype.card (rows (Other o) S)) x =
      (∑ q : rows (Other o) S, sAct isOdd (liftPair3 o (p.val * q.val)) f x) /
        Fintype.card (rows (Other o) S) := by
    have hmul (q : rows (Other o) S) :
        liftPair3 o p.val * liftPair3 o q.val = liftPair3 o (p.val * q.val) := by
      funext a; by_cases ha : a ≠ o <;> simp [liftPair3, ha]
    simp only [sAct, mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    have := congrFun (sAct_mul isOdd (liftPair3 o p.val) (liftPair3 o q.val) f) x
    rw [hmul q] at this
    simpa [sAct] using this.symm
  simp_rw [h1, ← sum_div]
  rw [sum_comm]
  have e (q : rows (Other o) S) :
      ∑ p : rows (Other o) A, sAct isOdd (liftPair3 o (p.val * q.val)) f x =
      ∑ p : rows (Other o) A, sAct isOdd (liftPair3 o p.val) f x := by
    let a : rows (Other o) A := ⟨q.val, fun i j hj => q.property i j (mt (@hSA j) hj)⟩
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  simp_rw [e]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

omit [∀ a, Fintype (α a)] in
/-- Signed omitted-bank identity: on a signed diagonal invariant, averaging over all 3 banks
equals averaging over any 2 banks. -/
theorem sOmit_bank (o : Fin 3) {S A : Finset T} {f : SForm α T}
    (ha : sDiag isOdd A f) (hs : S ⊆ A) :
    sProject isOdd S f = sProjectTwo isOdd o S f := by
  have diag := ha.mono isOdd hs
  have sym : sSym isOdd S (sProjectTwo isOdd o S f) := by
    intro q hq
    funext x
    let a : rows (Other o) S := ⟨fun i => q i.val, fun i => hq i.val⟩
    let b : rows (Other o) S := ⟨fun _ => q o, fun _ => hq o⟩
    unfold sProjectTwo
    have hact :
        sAct isOdd q (fun y => (∑ p : rows (Other o) S, sAct isOdd (liftPair3 o p.val) f y) /
          Fintype.card (rows (Other o) S)) x =
        (∑ p : rows (Other o) S, sAct isOdd (q * liftPair3 o p.val) f x) /
          Fintype.card (rows (Other o) S) := by
      simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
    rw [hact]
    congr 1
    refine Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)) _ _ fun p => ?_
    have hd : sAct isOdd (fun _ => (q o)⁻¹) f = f :=
      diag (q o)⁻¹ (fun j hj => Perm.inv_eq_iff_eq.mpr (hq o j hj).symm)
    have hprod : q * liftPair3 o p.val * (fun _ => (q o)⁻¹) =
        liftPair3 o ((a * p * b⁻¹).val) := by
      funext i
      by_cases hi : i = o
      · subst hi; simp [liftPair3]
      · simp [liftPair3, hi, a, b]
    calc
      sAct isOdd (q * liftPair3 o p.val) f x
        = sAct isOdd (q * liftPair3 o p.val) (sAct isOdd (fun _ => (q o)⁻¹) f) x := by rw [hd]
      _ = sAct isOdd (q * liftPair3 o p.val * (fun _ => (q o)⁻¹)) f x := by
          rw [← sAct_mul]
      _ = sAct isOdd (liftPair3 o ((a * p * b⁻¹).val)) f x := by rw [hprod]
  rw [← sym.sProject_eq]
  funext x
  unfold sProject sProjectTwo
  have h1 (p : rows (Fin 3) S) :
      sAct isOdd p.val (fun y => (∑ q : rows (Other o) S, sAct isOdd (liftPair3 o q.val) f y) /
        Fintype.card (rows (Other o) S)) x =
      (∑ q : rows (Other o) S, sAct isOdd (p.val * liftPair3 o q.val) f x) /
        Fintype.card (rows (Other o) S) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  simp_rw [h1, ← sum_div]
  rw [sum_comm]
  have e (q : rows (Other o) S) :
      ∑ p : rows (Fin 3) S, sAct isOdd (p.val * liftPair3 o q.val) f x =
      ∑ p : rows (Fin 3) S, sAct isOdd p.val f x := by
    let c : rows (Fin 3) S := ⟨_, liftPair3_on q.property⟩
    exact Fintype.sum_equiv (Equiv.mulRight c) _ _ fun _ => rfl
  rw [sum_congr rfl (fun q _ => e q)]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

omit [∀ a, Fintype (α a)] in
theorem sProject_two_bank (o : Fin 3) {S A : Finset T} {f : SForm α T}
    (ha : sDiag isOdd A f) (hs : S ⊆ A) {j : T} (hj : j ∈ A) :
    sProject isOdd (insert j S) f = sProjectTwo isOdd o (insert j S) (sProject isOdd S f) := by
  rw [sOmit_bank isOdd o ha (insert_subset hj hs), sOmit_bank isOdd o ha hs,
    sTwo_absorb isOdd o (subset_insert _ _)]

omit [∀ a, Fintype (α a)] in
theorem sDiag.sProject {R S : Finset T} {f : SForm α T} (hf : sDiag isOdd R f)
    (h : Disjoint S R) : sDiag isOdd R (SecantAboveThree.sProject isOdd S f) := by
  intro π hπ
  funext x
  unfold SecantAboveThree.sProject
  have hact :
      sAct isOdd (fun _ => π) (fun y => (∑ p : rows (Fin 3) S, sAct isOdd p.val f y) /
        Fintype.card (rows (Fin 3) S)) x =
      (∑ p : rows (Fin 3) S, sAct isOdd ((fun _ => π) * p.val) f x) /
        Fintype.card (rows (Fin 3) S) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  rw [hact]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have hcomm : (fun _ : Fin 3 => π) * p.val = p.val * (fun _ : Fin 3 => π) := by
    funext a
    ext t
    simp only [Pi.mul_apply, Perm.mul_apply]
    by_cases ht : t ∈ S
    · rw [hπ _ (disjoint_left.mp h ((p.property a).mem ht)), hπ _ (disjoint_left.mp h ht)]
    · have hnotS : π t ∉ S := by
        by_cases htR : t ∈ R
        · exact disjoint_right.mp h (hπ.mem htR)
        · rwa [hπ t htR]
      rw [p.property a t ht, p.property a (π t) hnotS]
  rw [hcomm, sAct_mul, hf π hπ]

private theorem other_card3 (o : Fin 3) : Fintype.card (Other o) = 2 := by
  simp [Other, Fintype.card_subtype_compl]

omit [∀ a, Fintype (α a)] in
/-- Exact two-bank coset expansion in the signed model: for `sSym S f` and `j ∉ S`,
`(S.card + 1)^2 * sProjectTwo o (insert j S) f = sum_{I ⊆ Other o} sum_{s : I → S} sAct (picks) f`. -/
theorem sCoset_two (o : Fin 3) {S : Finset T} {f : SForm α T} (hf : sSym isOdd S f)
    {j : T} (hj : j ∉ S) (x : SWord α T) :
    sProjectTwo isOdd o (insert j S) f x * (S.card + 1 : ℂ) ^ 2 =
      ∑ I : Finset (Other o), ∑ s : I → S,
        sAct isOdd (liftPair3 o (picks I s j)) f x := by
  -- Bijection between (Choice (Other o) S × rows (Other o) S) and rows (Other o) (insert j S).
  let addr (z : Choice (Other o) S) (i : Other o) : ↥(insert j S) :=
    if h : i ∈ z.1 then ⟨(z.2 ⟨i, h⟩).val, mem_insert_of_mem (z.2 ⟨i, h⟩).property⟩
    else ⟨j, mem_insert_self _ _⟩
  let readAddr (a : Other o → ↥(insert j S)) : Choice (Other o) S :=
    let I := univ.filter fun i : Other o => (a i).val ≠ j
    ⟨I, fun i => ⟨(a i.val).val, (mem_insert.mp (a i.val).property).resolve_left (by
      simpa [I] using (mem_filter.mp i.property).2)⟩⟩
  have haddr : Function.LeftInverse readAddr addr ∧ Function.RightInverse readAddr addr := by
    constructor
    · rintro ⟨I, s⟩
      have hI : (univ.filter fun i : Other o => (addr ⟨I, s⟩ i).val ≠ j) = I := by
        ext i
        by_cases hi : i ∈ I
        · simp [addr, hi, show (s ⟨i, hi⟩).val ≠ j from fun h => hj (h ▸ (s ⟨i, hi⟩).property)]
        · simp [addr, hi]
      rcases hread : readAddr (addr ⟨I, s⟩) with ⟨J, t⟩
      have hJI : J = I := by
        have := congrArg Sigma.fst hread
        simpa [readAddr, hI] using this.symm
      subst hJI
      congr 1
      funext i
      apply Subtype.ext
      have hne : (s i).val ≠ j := fun h => hj (h ▸ (s i).property)
      have := congrArg (fun z : Choice (Other o) S =>
        if h : i.val ∈ z.1 then (z.2 ⟨i.val, h⟩).val else j) hread
      simpa [readAddr, addr, i.property, hne] using this.symm
    · intro a
      funext i
      apply Subtype.ext
      by_cases h : (a i).val = j <;> simp [addr, readAddr, h]
  let eAddr : Choice (Other o) S ≃ (Other o → ↥(insert j S)) :=
    ⟨addr, readAddr, haddr.1, haddr.2⟩
  let decomp : ((Other o → ↥(insert j S)) × rows (Other o) S) ≃ rows (Other o) (insert j S) :=
    { toFun := fun z => ⟨fun i => swap (z.1 i).val j * z.2.val i, fun i k hk => by
        rw [Perm.mul_apply, z.2.property i _ (fun h => hk (mem_insert_of_mem h))]
        exact swap_apply_of_ne_of_ne (fun h => hk (h.symm ▸ (z.1 i).property))
          (fun h => hk (h.symm ▸ mem_insert_self _ _))⟩
      invFun := fun p => (fun i => ⟨p.val i j, (p.property i).mem (mem_insert_self _ _)⟩,
        ⟨fun i => swap (p.val i j) j * p.val i, fun i k hk => by
          rw [Perm.mul_apply]
          by_cases h : k = j
          · rw [h, swap_apply_left]
          · have ho : k ∉ insert j S := by simp [h, hk]
            rw [p.property i _ ho]
            exact swap_apply_of_ne_of_ne (fun e => ho (e.symm ▸ (p.property i).mem
              (mem_insert_self _ _))) h⟩)
      left_inv := fun z => by
        apply Prod.ext
        · funext i; apply Subtype.ext; simp [z.2.property i j hj]
        · apply Subtype.ext; funext i; simp [z.2.property i j hj, ← mul_assoc]
      right_inv := fun p => by
        apply Subtype.ext; funext i; simp [← mul_assoc] }
  let e := (Equiv.prodCongr eAddr (Equiv.refl (rows (Other o) S))).trans decomp
  have ec : Fintype.card (rows (Other o) (insert j S)) =
      (S.card + 1) ^ 2 * Fintype.card (rows (Other o) S) := by
    rw [← Fintype.card_congr decomp, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      card_insert_of_notMem hj, other_card3]
  have ep (z : Choice (Other o) S) (p : rows (Other o) S) :
      liftPair3 o (e (z, p)).val = liftPair3 o (picks z.1 z.2 j) * liftPair3 o p.val := by
    funext a
    by_cases ha : a ≠ o
    · simp only [Pi.mul_apply, liftPair3, dite_eq_left ha]
      change swap (addr z ⟨a, ha⟩).val j * p.val ⟨a, ha⟩ = picks z.1 z.2 j ⟨a, ha⟩ * p.val ⟨a, ha⟩
      by_cases h : (⟨a, ha⟩ : Other o) ∈ z.1
      · simp only [addr, picks, dite_eq_left h]
        congr 1
        ext t
        by_cases h1 : t = (z.2 ⟨⟨a, ha⟩, h⟩).val <;> by_cases h2 : t = j <;>
          simp [swap_apply_def, h1, h2]
      · simp only [addr, picks, dite_eq_right h]
        congr 1
        ext t
        by_cases ht : t = j <;> simp [ht]
    · simp [liftPair3, ha]
  unfold sProjectTwo
  rw [← Equiv.sum_comp e (fun p => sAct isOdd (liftPair3 o p.val) f x),
    Fintype.sum_prod_type, ec]
  have hterm (z : Choice (Other o) S) (p : rows (Other o) S) :
      sAct isOdd (liftPair3 o (e (z, p)).val) f x =
        sAct isOdd (liftPair3 o (picks z.1 z.2 j)) f x := by
    rw [ep z p, sAct_mul, hf _ (liftPair3_on p.property)]
  simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.sum_sigma]
  push_cast
  have hn : (Fintype.card (rows (Other o) S) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (S.card : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero S.card
  field_simp

/-- Energy identity for the signed two-bank coset expansion. -/
theorem sEnergy_two_coset (o : Fin 3) {S A : Finset T} {f : SForm α T}
    (ha : sDiag isOdd A f) (hs : S ⊆ A) {j : T} (hj : j ∈ A) (hn : j ∉ S) :
    energy (sProject isOdd (insert j S) f) * (S.card + 1 : ℝ) ^ 2 =
      ∑ I : Finset (Other o), ∑ s : I → S,
        pair (sProject isOdd S f) (sAct isOdd (liftPair3 o (picks I s j)) (sProject isOdd S f)) := by
  let g := sProject isOdd S f
  have eq : energy (sProject isOdd (insert j S) f) = pair g (sProjectTwo isOdd o (insert j S) g) := by
    rw [← sProject_two_bank isOdd o ha hs hj]
    change _ = pair (sProject isOdd S f) _
    rw [← sProject_absorb isOdd (subset_insert j S) f, sProject_energy]
  rw [eq]
  have e : pair g (fun x => sProjectTwo isOdd o (insert j S) g x * (S.card + 1 : ℂ) ^ 2) =
      pair g (sProjectTwo isOdd o (insert j S) g) * (S.card + 1 : ℝ) ^ 2 := by
    let a : ℝ := (S.card + 1 : ℝ) ^ 2
    have he : (S.card + 1 : ℂ) ^ 2 = a := by simp [a]
    simp only [pair, dot, he, mul_right_comm _ (a : ℂ) _, ← sum_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  rw [← e]
  unfold g
  simp_rw [sCoset_two isOdd o (sProject_sym isOdd S f) hn, pair_sum]

omit [∀ a, Fintype (α a)] in
theorem sProject_zero (S : Finset T) :
    sProject isOdd S (0 : SForm α T) = 0 := by
  funext x
  simp [sProject, sAct]

omit [∀ a, Fintype (α a)] in
theorem sProject_empty (f : SForm α T) :
    sProject isOdd ∅ f = f := by
  apply sSym.sProject_eq
  intro p hp
  have hp1 : p = 1 := by
    funext a; ext t; exact hp a t (by simp)
  rw [hp1, sAct_one]

omit [∀ a, Fintype (α a)] in
theorem sProject_singleton (j : T) (f : SForm α T) :
    sProject isOdd {j} f = f := by
  apply sSym.sProject_eq
  intro p hp
  have hp1 : p = 1 := by
    funext a; ext t
    by_cases ht : t = j
    · subst ht; exact mem_singleton.mp ((hp a).mem (mem_singleton_self _))
    · exact hp a t (by simp [ht])
  rw [hp1, sAct_one]

omit [∀ a, Fintype (α a)] in
theorem sProject_commute {S R : Finset T} (hdis : Disjoint S R) (f : SForm α T) :
    sProject isOdd S (sProject isOdd R f) = sProject isOdd R (sProject isOdd S f) := by
  have hcomm (p : rows (Fin 3) S) (q : rows (Fin 3) R) : p.val * q.val = q.val * p.val := by
    funext a; ext t
    simp only [Pi.mul_apply, Perm.mul_apply]
    by_cases htS : t ∈ S
    · rw [q.property a _ (disjoint_left.mp hdis ((p.property a).mem htS)),
        q.property a _ (disjoint_left.mp hdis htS)]
    · by_cases htR : t ∈ R
      · rw [p.property a _ (disjoint_right.mp hdis ((q.property a).mem htR)),
          p.property a _ (disjoint_right.mp hdis htR)]
      · rw [q.property a t htR, p.property a t htS, q.property a t htR]
  funext x
  unfold sProject
  have h1 (p : rows (Fin 3) S) :
      sAct isOdd p.val (fun y => (∑ q : rows (Fin 3) R, sAct isOdd q.val f y) /
        Fintype.card (rows (Fin 3) R)) x =
      (∑ q : rows (Fin 3) R, sAct isOdd (p.val * q.val) f x) / Fintype.card (rows (Fin 3) R) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  have h2 (q : rows (Fin 3) R) :
      sAct isOdd q.val (fun y => (∑ p : rows (Fin 3) S, sAct isOdd p.val f y) /
        Fintype.card (rows (Fin 3) S)) x =
      (∑ p : rows (Fin 3) S, sAct isOdd (q.val * p.val) f x) / Fintype.card (rows (Fin 3) S) := by
    simp only [sAct, mul_div_assoc', mul_sum, sSign_mul, sMove_mul, mul_assoc]
  simp_rw [h1, h2, ← sum_div, div_div, mul_comm (Fintype.card (rows (Fin 3) R) : ℂ)]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [hcomm p q]

omit [∀ a, Fintype (α a)] in
theorem sProject_preserves_outside {S : Finset T} {P : SWord α T → Prop}
    (hP : ∀ x y, (∀ a j, j ∉ S → x a j = y a j) → (P x ↔ P y))
    {f : SForm α T} (hf : ∀ x, f x ≠ 0 → P x) :
    ∀ x, sProject isOdd S f x ≠ 0 → P x := by
  intro x hx
  unfold sProject at hx
  rw [div_ne_zero_iff] at hx
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hx.1
  have hne : f (sMove p.val x) ≠ 0 := right_ne_zero_of_mul hp
  exact (hP x (sMove p.val x) fun a j hj => by simp [sMove, p.property a j hj]).mpr (hf _ hne)

/-- Iterated signed block projections along a list of blocks (matching `SecantDegree.projections`). -/
def sProjections (L : List (Finset T)) (f : SForm α T) : SForm α T :=
  L.foldl (fun g S => sProject isOdd S g) f

omit [∀ a, Fintype (α a)] in
theorem sProjections_nil (f : SForm α T) : sProjections isOdd [] f = f := rfl

omit [∀ a, Fintype (α a)] in
theorem sProjections_cons (S : Finset T) (L : List (Finset T)) (f : SForm α T) :
    sProjections isOdd (S :: L) f = sProjections isOdd L (sProject isOdd S f) := rfl

omit [∀ a, Fintype (α a)] in
theorem sProjections_append (L₁ L₂ : List (Finset T)) (f : SForm α T) :
    sProjections isOdd (L₁ ++ L₂) f = sProjections isOdd L₂ (sProjections isOdd L₁ f) := by
  simp [sProjections, List.foldl_append]

omit [∀ a, Fintype (α a)] in
theorem sProjections_zero (L : List (Finset T)) :
    sProjections isOdd L (0 : SForm α T) = 0 := by
  induction L with
  | nil => rfl
  | cons S L ih => rw [sProjections_cons, sProject_zero, ih]

omit [∀ a, Fintype (α a)] in
theorem sProjections_commute_of_commute (P : SForm α T → SForm α T)
    (L : List (Finset T))
    (hcomm : ∀ S ∈ L, ∀ g : SForm α T, P (sProject isOdd S g) = sProject isOdd S (P g))
    (f : SForm α T) :
    P (sProjections isOdd L f) = sProjections isOdd L (P f) := by
  induction L generalizing f with
  | nil => rfl
  | cons S L ih =>
    rw [sProjections_cons, sProjections_cons,
      ih (fun R hR => hcomm R (List.mem_cons_of_mem S hR)),
      hcomm S List.mem_cons_self]

omit [∀ a, Fintype (α a)] in
theorem sDiag.sProjections {R : Finset T} {L : List (Finset T)} {f : SForm α T}
    (hf : sDiag isOdd R f) (hdis : ∀ S ∈ L, Disjoint S R) :
    sDiag isOdd R (SecantAboveThree.sProjections isOdd L f) := by
  induction L generalizing f with
  | nil => exact hf
  | cons S L ih =>
    rw [sProjections_cons]
    exact ih (hf.sProject isOdd (hdis S List.mem_cons_self))
      (fun U hU => hdis U (List.mem_cons_of_mem S hU))

omit [∀ a, Fintype (α a)] in
theorem sProjections_preserves_outside {R : Finset T} {L : List (Finset T)}
    (hdis : ∀ S ∈ L, Disjoint S R) {P : SWord α T → Prop}
    (hP : ∀ x y, (∀ a j, j ∈ R → x a j = y a j) → (P x ↔ P y))
    {f : SForm α T} (hf : ∀ x, f x ≠ 0 → P x) :
    ∀ x, sProjections isOdd L f x ≠ 0 → P x := by
  induction L generalizing f with
  | nil => exact hf
  | cons S L ih =>
    rw [sProjections_cons]
    refine ih (fun U hU => hdis U (List.mem_cons_of_mem S hU)) ?_
    exact sProject_preserves_outside isOdd
      (fun x y hxy => hP x y fun a j hjR => hxy a j (disjoint_right.mp (hdis S List.mem_cons_self) hjR))
      hf

/-- Concrete signed witness on active subset `A`: a partition `L` of `A` into at most `r` blocks
whose successive signed block projections do not annihilate `f`. -/
def sSurvivesOn (A : Finset T) (f : SForm α T) (r : ℕ) : Prop :=
  ∃ L : List (Finset T), Cover A L ∧ L.length ≤ r ∧ sProjections isOdd L f ≠ 0

/-- Concrete signed witness on all slots `univ`. -/
def sSurvives (f : SForm α T) (r : ℕ) : Prop :=
  sSurvivesOn isOdd univ f r

omit [Fintype T] [LinearOrder T] in
theorem cover_subset_of_mem {A S : Finset T} {L : List (Finset T)}
    (hL : Cover A L) (hS : S ∈ L) : S ⊆ A := by
  induction hL with
  | nil => simp at hS
  | @cons U A L hUA _ ih =>
    rcases List.mem_cons.mp hS with rfl | hmem
    · exact hUA
    · exact (ih hmem).trans sdiff_subset

omit [Fintype T] in
theorem cover_append_disjoint {A B : Finset T} {L₁ L₂ : List (Finset T)}
    (hdis : Disjoint A B) (h₁ : Cover A L₁) (h₂ : Cover B L₂) :
    Cover (A ∪ B) (L₁ ++ L₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons S A L hSA _ ih =>
    rw [List.cons_append]
    have hdisSB : Disjoint S B := hdis.mono_left hSA
    refine Cover.cons (hSA.trans subset_union_left) ?_
    have hdis' : Disjoint (@sdiff (Finset T) (@Finset.instSDiff T (Classical.decEq T)) A S) B := by
      rw [disjoint_left]
      intro j hj
      exact disjoint_left.mp hdis ((@Finset.mem_sdiff T (Classical.decEq T) A S j).mp hj).1
    convert ih hdis' using 1
    ext j
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hjA | hjB, hjS⟩
      · exact Or.inl ⟨hjA, hjS⟩
      · exact Or.inr hjB
    · rintro (⟨hjA, hjS⟩ | hjB)
      · exact ⟨Or.inl hjA, hjS⟩
      · exact ⟨Or.inr hjB, disjoint_right.mp hdisSB hjB⟩

omit [∀ a, Fintype (α a)] in
theorem cover_singletons (E : Finset T) :
    ∃ L : List (Finset T), Cover E L ∧ L.length = E.card ∧
      ∀ f : SForm α T, sProjections isOdd L f = f := by
  induction E using Finset.induction_on with
  | empty => exact ⟨[], Cover.nil, rfl, fun _ => rfl⟩
  | @insert j E hj ih =>
    obtain ⟨L, hL, hlen, hproj⟩ := ih
    refine ⟨{j} :: L, Cover.cons (singleton_subset_iff.mpr (mem_insert_self j E)) ?_,
      by simp [hlen, card_insert_of_notMem hj], fun f => by
        rw [sProjections_cons, sProject_singleton, hproj]⟩
    convert hL using 1
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hk, hne⟩
      · exact (hne rfl).elim
      · exact hk
    · intro hk
      exact ⟨Or.inr hk, fun h => hj (h ▸ hk)⟩

end SignedThreeBank

section UnitaryStarBound
variable {X J K : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype K]

/-- Self-adjoint linear involutions satisfying the star braid relation `U_i (U_j f) = U_j (T_{i,j} f)`. -/
structure UnitaryStar (X J : Type) [Fintype X] [DecidableEq J] where
  U : J → (X → ℂ) → (X → ℂ)
  T : J → J → (X → ℂ) → (X → ℂ)
  add : ∀ j f g, U j (f + g) = U j f + U j g
  zero : ∀ j, U j 0 = 0
  inv : ∀ j f, U j (U j f) = f
  selfAdj : ∀ j f g, pair (U j f) g = pair f (U j g)
  shift : ∀ i j, i ≠ j → ∀ f, U i (U j f) = U j (T i j f)

namespace UnitaryStar
variable (A : UnitaryStar X J)

omit [Fintype J] in
private theorem sum_U (j : J) (s : Finset J) (g : J → X → ℂ) :
    A.U j (fun x => ∑ k ∈ s, g k x) = fun x => ∑ k ∈ s, A.U j (g k) x := by
  induction s using Finset.induction_on with
  | empty =>
    exact A.zero j
  | insert a s ha ih =>
    have hfun : (fun x => ∑ k ∈ insert a s, g k x) = g a + (fun x => ∑ k ∈ s, g k x) := by
      funext x; simp [sum_insert ha]
    rw [hfun, A.add, ih]
    funext x; simp [sum_insert ha]

omit [Fintype J] in
theorem block (f : X → ℂ) (s : Finset J)
    (hf : ∀ i ∈ s, ∀ j ∈ s, A.T i j f = f) :
    0 ≤ energy f + ∑ j ∈ s, pair f (A.U j f) := by
  let v : X → ℂ := fun x => f x + ∑ j ∈ s, A.U j f x
  have hv (i) (hi : i ∈ s) : A.U i v = v := by
    have hvsplit : v = f + (fun x => ∑ j ∈ s, A.U j f x) := rfl
    rw [hvsplit, A.add, A.sum_U]
    funext x
    simp only [Pi.add_apply, ← add_sum_erase _ _ hi, A.inv i f]
    rw [add_left_comm]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    have hmem : j ∈ s := (mem_erase.mp hj).2
    rw [A.shift i j hne, hf i hi j hmem]
  have hpair (g : X → ℂ) : pair v g = pair f g + ∑ j ∈ s, pair (A.U j f) g := by
    simp only [v, pair, dot, map_add, map_sum, mul_add, mul_sum, sum_add_distrib,
      Complex.add_re, Complex.re_sum]
    rw [sum_comm (s := univ) (t := s)]
  have he : energy v = (s.card + 1 : ℝ) * pair v f := by
    change pair v v = _
    have h' : pair v v = pair v f + ∑ j ∈ s, pair v (A.U j f) := by
      change pair v (fun x => f x + ∑ j ∈ s, A.U j f x) = _
      rw [← pair_sum]
      simp only [pair, dot, add_mul, sum_add_distrib, Complex.add_re]
    rw [h', sum_congr rfl (g := fun _ => pair v f) (fun j hj => by
      rw [← A.selfAdj j v f, hv j hj])]
    simp [add_mul, add_comm]
  have hn := energy_nonneg v
  rw [he] at hn
  have hp := nonneg_of_mul_nonneg_right hn (by positivity : (0 : ℝ) < s.card + 1)
  rw [hpair] at hp
  rw [sum_congr rfl (g := fun j => pair f (A.U j f)) (fun j _ => A.selfAdj j f f)] at hp
  exact hp

/-- Unitary tail bound: if a color function `color : X → J → K` commutes with `U_j` and
`T_{i,j}` fixes each fiber `g c` whenever `c i = c j`, then `-(|K|) * energy f <= sum_j pair f (U_j f)`. -/
theorem tail_bound (color : X → J → K) (f : X → ℂ)
    (hcomm : ∀ (c : J → K) (j : J),
      A.U j (fun x => if color x = c then f x else 0) =
        fun x => if color x = c then A.U j f x else 0)
    (hfix : ∀ (c : J → K) (i j : J), c i = c j →
      A.T i j (fun x => if color x = c then f x else 0) =
        fun x => if color x = c then f x else 0) :
    -(Fintype.card K : ℝ) * energy f ≤ ∑ j : J, pair f (A.U j f) := by
  let g (c : J → K) (x : X) := if color x = c then f x else 0
  have hfiber (c : J → K) :
      -(Fintype.card K : ℝ) * energy (g c) ≤
        ∑ j : J, pair (g c) (fun x => if color x = c then A.U j f x else 0) := by
    have hsum := sum_nonneg (s := (univ : Finset K)) (fun k _ =>
      A.block (g c) (univ.filter fun j => c j = k) fun i hi j hj =>
        hfix c i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    rw [sum_add_distrib, sum_fiberwise univ c (fun j => pair (g c) (A.U j (g c))),
      sum_const, card_univ, nsmul_eq_mul] at hsum
    have hrew : ∑ j : J, pair (g c) (A.U j (g c)) =
        ∑ j : J, pair (g c) (fun x => if color x = c then A.U j f x else 0) :=
      sum_congr rfl fun j _ => congrArg (pair (g c)) (hcomm c j)
    linarith
  have splitPair (b : X → ℂ) :
      (∑ c : J → K, pair (g c) (fun x => if color x = c then b x else 0)) = pair f b := by
    simp only [pair, dot, Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have h1 (c : J → K) :
        ((if color x = c then b x else 0) * conj (g c x)).re =
          if color x = c then (b x * conj (f x)).re else 0 := by
      by_cases h : color x = c <;> simp [g, h]
    simp_rw [h1]
    rw [sum_eq_single (color x)]
    · rw [ite_eq_left rfl]
    · intro c _ hc; exact ite_eq_right (Ne.symm hc)
    · intro h; exact (h (mem_univ _)).elim
  have hp := sum_le_sum (s := (univ : Finset (J → K))) fun c _ => hfiber c
  rw [← mul_sum, sum_comm] at hp
  have he : ∑ c : J → K, energy (g c) = energy f := by
    change ∑ c : J → K, pair (g c) (fun x => if color x = c then f x else 0) = pair f f
    exact splitPair f
  rw [he] at hp
  refine hp.trans_eq ?_
  exact sum_congr rfl fun j _ => splitPair (A.U j f)

end UnitaryStar
end UnitaryStarBound

section SectionThreeModel
variable {T : Type} [Fintype T] [LinearOrder T]

/-- Entirely-odd singleton bound (Section 3): if a nonzero vector `f` in the signed model is
diagonally invariant on `E` and supported on words where every slot in `E` carries three odd
letters from `Fin (Q + U)`, then `E.card <= (Q + U)^3`. -/
theorem entirely_odd_singleton_bound {Q U H : ℕ} {E : Finset T}
    {f : SForm (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H) T}
    (hdiag : sDiag (fun _ => Sum.elim (fun _ => true) (fun _ => false)) E f)
    (hsupp : ∀ x, f x ≠ 0 → ∀ j ∈ E, ∀ a : Fin 3, (x a j).isLeft)
    (hne : f ≠ 0) :
    E.card ≤ (Q + U) ^ 3 := by
  let isO : ∀ _ : Fin 3, (Fin (Q + U) ⊕ Fin H) → Bool :=
    fun _ => Sum.elim (fun _ => true) (fun _ => false)
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hall : ∀ j ∈ E, ∀ a : Fin 3, ∃ v : Fin (Q + U), x a j = Sum.inl v := by
    intro j hj a
    have hl := hsupp x hx j hj a
    cases h : x a j with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => simp [h] at hl
  let code : E → Fin (Q + U) × Fin (Q + U) × Fin (Q + U) := fun j =>
    (Classical.choose (hall j.val j.property 0),
     Classical.choose (hall j.val j.property 1),
     Classical.choose (hall j.val j.property 2))
  have hcard : Fintype.card (Fin (Q + U) × Fin (Q + U) × Fin (Q + U)) < Fintype.card E := by
    simpa [pow_succ, mul_assoc] using hlt
  obtain ⟨j, k, hjk, hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  have hjk_val : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
  have hsame : ∀ a : Fin 3, x a j.val = x a k.val := by
    intro a
    fin_cases a
    · change x 0 j.val = x 0 k.val
      rw [Classical.choose_spec (hall j.val j.property 0),
        Classical.choose_spec (hall k.val k.property 0)]
      exact congrArg Sum.inl (congrArg Prod.fst hcode)
    · change x 1 j.val = x 1 k.val
      rw [Classical.choose_spec (hall j.val j.property 1),
        Classical.choose_spec (hall k.val k.property 1)]
      exact congrArg Sum.inl (congrArg (fun u => u.2.1) hcode)
    · change x 2 j.val = x 2 k.val
      rw [Classical.choose_spec (hall j.val j.property 2),
        Classical.choose_spec (hall k.val k.property 2)]
      exact congrArg Sum.inl (congrArg (fun u => u.2.2) hcode)
  have hon : On E (swap j.val k.val) := fun t ht =>
    swap_apply_of_ne_of_ne (fun h => ht (h ▸ j.property)) (fun h => ht (h ▸ k.property))
  have hfix := congrFun (hdiag (swap j.val k.val) hon) x
  have hmove : sMove (fun _ : Fin 3 => swap j.val k.val) x = x := by
    funext a t
    unfold sMove
    by_cases h1 : t = j.val
    · rw [h1, swap_apply_left, hsame a]
    by_cases h2 : t = k.val
    · rw [h2, swap_apply_right, hsame a]
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hsign : sSign isO x (fun _ : Fin 3 => swap j.val k.val) = -1 := by
    unfold sSign
    have hbank (a : Fin 3) : oddSign (isO a) (x a) (swap j.val k.val) = -1 := by
      apply oddSign_swap_odd_odd _ _ hjk_val
      · obtain ⟨v, hv⟩ := hall j.val j.property a; simp [isO, hv]
      · obtain ⟨v, hv⟩ := hall k.val k.property a; simp [isO, hv]
    simp [hbank]
    norm_num
  change sSign isO x (fun _ => swap j.val k.val) * f (sMove (fun _ => swap j.val k.val) x) = f x at hfix
  rw [hsign, hmove] at hfix
  have h2 : (2 : ℂ) * f x = 0 := by linear_combination -hfix
  exact hx ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Three-kind alphabet for Section 3: first odd (`Fin Q`), second odd (`Fin U`), even (`Fin H2`). -/
abbrev ThreeKind (Q U H2 : ℕ) := Fin Q ⊕ Fin U ⊕ Fin H2

def threeKindIsOdd {Q U H2 : ℕ} : ThreeKind Q U H2 → Bool
  | Sum.inl _ => true
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

def threeKindIsFirst {Q U H2 : ℕ} : ThreeKind Q U H2 → Bool
  | Sum.inl _ => true
  | _ => false

def threeKindIsSecond {Q U H2 : ℕ} : ThreeKind Q U H2 → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

/-- Total `(first_odd, second_odd)` counts of a word inside a region `R`. -/
def regionCounts {Q U H2 : ℕ} (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T)
    (R : Finset T) : ℕ × ℕ :=
  (∑ a : Fin 3, (R.filter fun j => threeKindIsFirst (x a j) = true).card,
   ∑ a : Fin 3, (R.filter fun j => threeKindIsSecond (x a j) = true).card)

omit [Fintype T] [LinearOrder T] in
theorem regionCounts_sMove_of_on {Q U H2 : ℕ}
    (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T)
    {S R : Finset T} (hSR : S ⊆ R) {p : Fin 3 → Perm T} (hp : ∀ a, On S (p a)) :
    regionCounts (sMove p x) R = regionCounts x R := by
  have hcard (pred : ThreeKind Q U H2 → Bool) (a : Fin 3) :
      (R.filter fun j => pred (x a (p a j)) = true).card =
      (R.filter fun j => pred (x a j) = true).card := by
    refine Finset.card_bij (fun j _ => p a j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjR, hjP⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨?_, hjP⟩
      by_cases hjS : j ∈ S
      · exact hSR ((hp a).mem hjS)
      · rwa [hp a j hjS]
    · intro j₁ _ j₂ _ heq
      exact (p a).injective heq
    · intro j hj
      obtain ⟨hjR, hjP⟩ := mem_filter.mp hj
      refine ⟨(p a)⁻¹ j, mem_filter.mpr ⟨?_, by simpa using hjP⟩, Equiv.apply_symm_apply (p a) j⟩
      by_cases hjS : j ∈ S
      · have hinv : On S (p a)⁻¹ := fun k hk => Perm.inv_eq_iff_eq.mpr (hp a k hk).symm
        exact hSR (hinv.mem hjS)
      · have hfix : (p a)⁻¹ j = j := Perm.inv_eq_iff_eq.mpr (hp a j hjS).symm
        rwa [hfix]
  unfold regionCounts sMove
  ext <;> dsimp
  · exact sum_congr rfl fun a _ => hcard threeKindIsFirst a
  · exact sum_congr rfl fun a _ => hcard threeKindIsSecond a

omit [Fintype T] [LinearOrder T] in
theorem regionCounts_sMove_of_disjoint {Q U H2 : ℕ}
    (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T)
    {S R : Finset T} (hdis : Disjoint S R) {p : Fin 3 → Perm T} (hp : ∀ a, On S (p a)) :
    regionCounts (sMove p x) R = regionCounts x R := by
  have hfix (a : Fin 3) (j : T) (hj : j ∈ R) : p a j = j :=
    hp a j (disjoint_right.mp hdis hj)
  unfold regionCounts sMove
  ext <;> dsimp <;>
    exact sum_congr rfl fun a _ => congrArg Finset.card (filter_congr fun j hj => by rw [hfix a j hj])

/-- Orthogonal projection onto prescribed total `(first, second)` counts on disjoint regions X, Y, Z. -/
def projectRegionCounts {Q U H2 : ℕ} (X Y Z : Finset T) (cX cY : ℕ × ℕ)
    (f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T) :
    SForm (fun _ : Fin 3 => ThreeKind Q U H2) T :=
  fun x => if regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0 then f x else 0

/-- The total-count projection on X, Y, Z commutes with every block projection supported inside
X, inside Y, or inside Z (Section 3). -/
theorem projectRegionCounts_commute_sProject {Q U H2 : ℕ}
    {X Y Z S : Finset T}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hS : S ⊆ X ∨ S ⊆ Y ∨ S ⊆ Z) (cX cY : ℕ × ℕ)
    (f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T) :
    projectRegionCounts X Y Z cX cY (sProject (fun _ => threeKindIsOdd) S f) =
      sProject (fun _ => threeKindIsOdd) S (projectRegionCounts X Y Z cX cY f) := by
  have hinv : ∀ (p : rows (Fin 3) S) (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T),
      (regionCounts (sMove p.val x) X = cX ∧ regionCounts (sMove p.val x) Y = cY ∧
        (regionCounts (sMove p.val x) Z).1 = 0) ↔
      (regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0) := by
    intro p x
    rcases hS with hSX | hSY | hSZ
    · rw [regionCounts_sMove_of_on x hSX p.property,
        regionCounts_sMove_of_disjoint x (hXY.mono_left hSX) p.property,
        regionCounts_sMove_of_disjoint x (hXZ.mono_left hSX) p.property]
    · rw [regionCounts_sMove_of_disjoint x (hXY.symm.mono_left hSY) p.property,
        regionCounts_sMove_of_on x hSY p.property,
        regionCounts_sMove_of_disjoint x (hYZ.mono_left hSY) p.property]
    · rw [regionCounts_sMove_of_disjoint x (hXZ.symm.mono_left hSZ) p.property,
        regionCounts_sMove_of_disjoint x (hYZ.symm.mono_left hSZ) p.property,
        regionCounts_sMove_of_on x hSZ p.property]
  funext x
  unfold projectRegionCounts sProject sAct
  by_cases hcond : regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0
  · rw [ite_eq_left hcond]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    dsimp only
    rw [ite_eq_left ((hinv p x).mpr hcond)]
  · rw [ite_eq_right hcond]
    symm
    rw [div_eq_zero_iff]
    left
    refine sum_eq_zero fun p _ => ?_
    dsimp only
    rw [ite_eq_right (mt (hinv p x).mp hcond), mul_zero]

/-- Slot kind `(first_odd_count, second_odd_count)` at slot `j` in the three-kind model. -/
def threeKindSlotKind {Q U H2 : ℕ} (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T)
    (j : T) : SlotKind :=
  ((univ.filter fun a : Fin 3 => threeKindIsFirst (x a j) = true).card,
   (univ.filter fun a : Fin 3 => threeKindIsSecond (x a j) = true).card)

omit [Fintype T] [LinearOrder T] in
theorem regionCounts_eq_sum_slotKind {Q U H2 : ℕ}
    (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) (R : Finset T) :
    regionCounts x R =
      (∑ j ∈ R, (threeKindSlotKind x j).1, ∑ j ∈ R, (threeKindSlotKind x j).2) := by
  have hswap (pred : ThreeKind Q U H2 → Bool) :
      ∑ a : Fin 3, (R.filter fun j => pred (x a j) = true).card =
      ∑ j ∈ R, (univ.filter fun a : Fin 3 => pred (x a j) = true).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  unfold regionCounts threeKindSlotKind
  exact Prod.ext (hswap threeKindIsFirst) (hswap threeKindIsSecond)

omit [Fintype T] [LinearOrder T] in
theorem threeKind_odd_count_eq {Q U H2 : ℕ}
    (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) (j : T) :
    (threeKindSlotKind x j).1 + (threeKindSlotKind x j).2 =
      (univ.filter fun a : Fin 3 => threeKindIsOdd (x a j) = true).card := by
  unfold threeKindSlotKind
  dsimp only
  have hdis : Disjoint (univ.filter fun a : Fin 3 => threeKindIsFirst (x a j) = true)
      (univ.filter fun a : Fin 3 => threeKindIsSecond (x a j) = true) := by
    rw [disjoint_left]
    intro a h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    cases hx : x a j with
    | inl _ => simp [threeKindIsSecond, hx] at e2
    | inr v =>
      cases v with
      | inl _ => simp [threeKindIsFirst, hx] at e1
      | inr _ => simp [threeKindIsFirst, hx] at e1
  rw [← card_union_of_disjoint hdis]
  congr 1
  ext a
  simp only [mem_union, mem_filter, mem_univ, true_and]
  cases x a j with
  | inl _ => simp [threeKindIsFirst, threeKindIsSecond, threeKindIsOdd]
  | inr v =>
    cases v with
    | inl _ => simp [threeKindIsFirst, threeKindIsSecond, threeKindIsOdd]
    | inr _ => simp [threeKindIsFirst, threeKindIsSecond, threeKindIsOdd]

/-- Set of entirely-odd slots of a three-kind word `x`. -/
def allOddSlots {Q U H2 : ℕ} (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) : Finset T :=
  univ.filter fun j => ∀ a : Fin 3, threeKindIsOdd (x a j) = true

/-- Conditioning projection keeping all words whose entirely-odd slots contain `E`. -/
def condSupAllOdd {Q U H2 : ℕ} (E : Finset T)
    (f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T) :
    SForm (fun _ : Fin 3 => ThreeKind Q U H2) T :=
  fun x => if E ⊆ allOddSlots x then f x else 0

theorem condSupAllOdd_commute_sProject {Q U H2 : ℕ} {E S : Finset T}
    (hdis : Disjoint S E) (f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T) :
    condSupAllOdd E (sProject (fun _ => threeKindIsOdd) S f) =
      sProject (fun _ => threeKindIsOdd) S (condSupAllOdd E f) := by
  have hinv (p : rows (Fin 3) S) (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :
      E ⊆ allOddSlots (sMove p.val x) ↔ E ⊆ allOddSlots x := by
    constructor <;> intro h j hjE
    · have hm := (mem_filter.mp (h hjE)).2
      refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
      have hfix : p.val a j = j := p.property a j (disjoint_right.mp hdis hjE)
      simpa [sMove, hfix] using hm a
    · have hm := (mem_filter.mp (h hjE)).2
      refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
      have hfix : p.val a j = j := p.property a j (disjoint_right.mp hdis hjE)
      simpa [sMove, hfix] using hm a
  funext x
  unfold condSupAllOdd sProject sAct
  by_cases hx : E ⊆ allOddSlots x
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

theorem condSupAllOdd_sDiag {Q U H2 : ℕ} {E A : Finset T}
    (hA : A = E ∨ Disjoint A E)
    {f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T}
    (hdiag : sDiag (fun _ => threeKindIsOdd) A f) :
    sDiag (fun _ => threeKindIsOdd) A (condSupAllOdd E f) := by
  intro π hπ
  have hinv (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :
      E ⊆ allOddSlots (sMove (fun _ => π) x) ↔ E ⊆ allOddSlots x := by
    rcases hA with hAE | hdis
    · subst hAE
      constructor <;> intro h j hjE
      · have hj' : π⁻¹ j ∈ A :=
          (show On A π⁻¹ from fun k hk => Perm.inv_eq_iff_eq.mpr (hπ k hk).symm).mem hjE
        have hm := (mem_filter.mp (h hj')).2
        exact mem_filter.mpr ⟨mem_univ _, fun a => by simpa [sMove] using hm a⟩
      · have hj' : π j ∈ A := hπ.mem hjE
        have hm := (mem_filter.mp (h hj')).2
        exact mem_filter.mpr ⟨mem_univ _, fun a => by simpa [sMove] using hm a⟩
    · constructor <;> intro h j hjE
      · have hm := (mem_filter.mp (h hjE)).2
        have hfix : π j = j := hπ j (disjoint_right.mp hdis hjE)
        exact mem_filter.mpr ⟨mem_univ _, fun a => by simpa [sMove, hfix] using hm a⟩
      · have hm := (mem_filter.mp (h hjE)).2
        have hfix : π j = j := hπ j (disjoint_right.mp hdis hjE)
        exact mem_filter.mpr ⟨mem_univ _, fun a => by simpa [sMove, hfix] using hm a⟩
  funext x
  unfold condSupAllOdd sAct
  dsimp only
  by_cases hx : E ⊆ allOddSlots x
  · rw [ite_eq_left ((hinv x).mpr hx), ite_eq_left hx]
    exact congrFun (hdiag π hπ) x
  · rw [ite_eq_right (mt (hinv x).mp hx), ite_eq_right hx, mul_zero]

/-- Entirely-odd singleton bound directly on the `ThreeKind Q U H2` alphabet. -/
theorem entirely_odd_singleton_bound_threeKind {Q U H2 : ℕ} {E : Finset T}
    {f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T}
    (hdiag : sDiag (fun _ => threeKindIsOdd) E f)
    (hsupp : ∀ x, f x ≠ 0 → ∀ j ∈ E, ∀ a : Fin 3, threeKindIsOdd (x a j) = true)
    (hne : f ≠ 0) :
    E.card ≤ (Q + U) ^ 3 := by
  let eOdd : Fin Q ⊕ Fin U ≃ Fin (Q + U) := finSumFinEquiv
  let eKind : ThreeKind Q U H2 ≃ Fin (Q + U) ⊕ Fin H2 :=
    (Equiv.sumAssoc (Fin Q) (Fin U) (Fin H2)).symm.trans (Equiv.sumCongr eOdd (Equiv.refl (Fin H2)))
  let liftWord (y : SWord (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) T) :
      SWord (fun _ : Fin 3 => ThreeKind Q U H2) T := fun a j => eKind.symm (y a j)
  let g : SForm (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) T := fun y => f (liftWord y)
  have hisOdd (v : Fin (Q + U) ⊕ Fin H2) :
      threeKindIsOdd (eKind.symm v) = Sum.elim (fun _ => true) (fun _ => false) v := by
    cases v with
    | inl u =>
      rcases eOdd.surjective u with ⟨u', rfl⟩
      cases u' <;> simp [eKind, threeKindIsOdd]
    | inr w => simp [eKind, threeKindIsOdd]
  have hoddPos (y : SWord (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) T) (a : Fin 3) :
      oddPos threeKindIsOdd (liftWord y a) =
        oddPos (Sum.elim (fun _ => true) (fun _ => false)) (y a) := by
    ext j; simp [oddPos, liftWord, hisOdd]
  have hsign (y : SWord (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) T) (π : Perm T) :
      sSign (fun _ => threeKindIsOdd) (liftWord y) (fun _ => π) =
        sSign (fun _ => Sum.elim (fun _ => true) (fun _ => false)) y (fun _ => π) := by
    unfold sSign
    refine prod_congr rfl fun a _ => ?_
    let isO1 := threeKindIsOdd (Q := Q) (U := U) (H2 := H2)
    let isO2 : (Fin (Q + U) ⊕ Fin H2) → Bool := Sum.elim (fun _ => true) (fun _ => false)
    have hp1 : oddPos isO1 (liftWord y a) = oddPos isO2 (y a) := hoddPos y a
    have hp2 : oddPos isO1 (liftWord y a ∘ π) = oddPos isO2 (y a ∘ π) := by
      ext j; simp [oddPos, liftWord, isO1, isO2, hisOdd]
    let k := (oddPos isO2 (y a)).card
    have hc1 : (oddPos isO1 (liftWord y a)).card = k := by rw [hp1]
    have hc2 : (oddPos isO1 (liftWord y a ∘ π)).card = k := by rw [hp2, oddPos_comp_card]
    rw [oddSign_eq_aux isO1 (liftWord y a) π k hc1 hc2,
      oddSign_eq_aux isO2 (y a) π k rfl (oddPos_comp_card isO2 (y a) π)]
    congr 1
    refine Equiv.ext fun r => ?_
    have heq1 : ∀ s : Fin k, (oddPos isO1 (liftWord y a)).orderEmbOfFin hc1 s =
        (oddPos isO2 (y a)).orderEmbOfFin rfl s :=
      fun s => orderEmbOfFin_eq_of_eq hp1 hc1 rfl s
    have heq2 : (oddPos isO1 (liftWord y a ∘ π)).orderEmbOfFin hc2 r =
        (oddPos isO2 (y a ∘ π)).orderEmbOfFin (oddPos_comp_card isO2 (y a) π) r :=
      orderEmbOfFin_eq_of_eq hp2 hc2 (oddPos_comp_card isO2 (y a) π) r
    apply ((oddPos isO2 (y a)).orderEmbOfFin rfl).injective
    rw [← heq1, oddPermAux_spec, heq2, ← oddPermAux_spec]
  refine entirely_odd_singleton_bound (f := g) ?_ ?_ ?_
  · intro π hπ
    funext y
    change sSign (fun _ => Sum.elim (fun _ => true) (fun _ => false)) y (fun _ => π) *
        f (liftWord (sMove (fun _ => π) y)) = f (liftWord y)
    rw [← hsign y π]
    exact congrFun (hdiag π hπ) (liftWord y)
  · intro y hy j hj a
    have h1 := hsupp (liftWord y) hy j hj a
    rw [hisOdd] at h1
    cases hy' : y a j with
    | inl _ => rfl
    | inr _ => simp [hy'] at h1
  · intro hg0
    apply hne
    funext x
    let y : SWord (fun _ : Fin 3 => Fin (Q + U) ⊕ Fin H2) T := fun a j => eKind (x a j)
    have hxy : liftWord y = x := by funext a j; simp [liftWord, y]
    rw [← hxy]
    exact congrFun hg0 y

/-- Unconditional Section 3 Step 1: given any nonzero `sDiag univ` vector `f` in `ThreeKind Q U H2`,
extract a maximal entirely-odd slot set `E` with `E.card <= (Q + U)^3` and conditioned tail
vector `f₁ = condSupAllOdd E f` carrying zero entirely-odd slots on `univ \ E`, such that any
signed witness on `univ \ E` for `f₁` lifts to a signed witness of size `E.card + r` for `f`. -/
theorem exists_maximal_allOdd_decomp {Q U H2 : ℕ}
    {f : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T}
    (hdiag : sDiag (fun _ => threeKindIsOdd) univ f) (hne : f ≠ 0) :
    ∃ E : Finset T,
      E.card ≤ (Q + U) ^ 3 ∧
      let f₁ := condSupAllOdd E f
      f₁ ≠ 0 ∧
      sDiag (fun _ => threeKindIsOdd) (univ \ E) f₁ ∧
      (∀ x, f₁ x ≠ 0 → NoAllOdd (threeKindSlotKind x) (univ \ E)) ∧
      (∀ r, sSurvivesOn (fun _ => threeKindIsOdd) (univ \ E) f₁ r →
        sSurvives (fun _ => threeKindIsOdd) f (E.card + r)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  let suppWords : Finset (SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :=
    univ.filter fun x => f x ≠ 0
  have hnon : suppWords.Nonempty := ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
  obtain ⟨xMax, hxMax, hmax⟩ := exists_max_image suppWords (fun x => (allOddSlots x).card) hnon
  let E := allOddSlots xMax
  let f₁ := condSupAllOdd E f
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0
    have hval := congrFun h0 xMax
    simp only [f₁, condSupAllOdd, E, subset_refl, ite_true, Pi.zero_apply] at hval
    exact (mem_filter.mp hxMax).2 hval
  have hE_diag : sDiag (fun _ => threeKindIsOdd) E f₁ :=
    condSupAllOdd_sDiag (Or.inl rfl) (hdiag.mono _ (subset_univ _))
  have hE_supp : ∀ x, f₁ x ≠ 0 → ∀ j ∈ E, ∀ a : Fin 3, threeKindIsOdd (x a j) = true := by
    intro x hx j hjE a
    have hsub : E ⊆ allOddSlots x := by
      by_contra hnot
      exact hx (by simp [f₁, condSupAllOdd, hnot])
    exact (mem_filter.mp (hsub hjE)).2 a
  have hE_card : E.card ≤ (Q + U) ^ 3 :=
    entirely_odd_singleton_bound_threeKind hE_diag hE_supp hf₁_ne
  have hrem_diag : sDiag (fun _ => threeKindIsOdd) (univ \ E) f₁ :=
    condSupAllOdd_sDiag (Or.inr disjoint_sdiff_self_left) (hdiag.mono _ (subset_univ _))
  have hno_all : ∀ x, f₁ x ≠ 0 → NoAllOdd (threeKindSlotKind x) (univ \ E) := by
    intro x hx j hjrem
    have hfx : f x ≠ 0 := by
      by_contra h0; exact hx (by simp [f₁, condSupAllOdd, h0])
    have hsub : E ⊆ allOddSlots x := by
      by_contra hnot; exact hx (by simp [f₁, condSupAllOdd, hnot])
    have hcard_le : (allOddSlots x).card ≤ E.card :=
      hmax x (mem_filter.mpr ⟨mem_univ _, hfx⟩)
    have heq : allOddSlots x = E := eq_of_subset_of_card_le hsub hcard_le |>.symm
    have hjnotE : j ∉ E := (mem_sdiff.mp hjrem).2
    have hjnotAll : j ∉ allOddSlots x := heq.symm ▸ hjnotE
    rw [threeKind_odd_count_eq]
    have hlt : (univ.filter fun a : Fin 3 => threeKindIsOdd (x a j) = true).card < 3 := by
      have hss : (univ.filter fun a : Fin 3 => threeKindIsOdd (x a j) = true) ⊂ (univ : Finset (Fin 3)) := by
        rw [ssubset_univ_iff]
        intro hall
        apply hjnotAll
        refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
        have hm : a ∈ univ.filter (fun b : Fin 3 => threeKindIsOdd (x b j) = true) :=
          hall.symm ▸ mem_univ a
        exact (mem_filter.mp hm).2
      simpa using card_lt_card hss
    omega
  refine ⟨E, hE_card, hf₁_ne, hrem_diag, hno_all, ?_⟩
  intro r ⟨L, hL, hlen, hLne⟩
  have hcomm : ∀ S ∈ L, ∀ g : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T,
      condSupAllOdd E (sProject (fun _ => threeKindIsOdd) S g) =
      sProject (fun _ => threeKindIsOdd) S (condSupAllOdd E g) := by
    intro S hS g
    have hSsub : S ⊆ univ \ E := cover_subset_of_mem hL hS
    exact condSupAllOdd_commute_sProject (disjoint_sdiff_self_left.mono_left hSsub) g
  have hL_f : sProjections (fun _ => threeKindIsOdd) L f ≠ 0 := by
    intro h0
    apply hLne
    rw [← sProjections_commute_of_commute _ (condSupAllOdd E) L hcomm f, h0]
    funext x; simp [condSupAllOdd]
  obtain ⟨Ls, hLs, hLs_len, hLs_proj⟩ := cover_singletons (fun _ => threeKindIsOdd) E
  have hunion : E ∪ (univ \ E) = univ := union_sdiff_of_subset (subset_univ E)
  refine ⟨Ls ++ L, ?_, by simp [hLs_len]; omega, ?_⟩
  · rw [← hunion]
    exact cover_append_disjoint disjoint_sdiff_self_right hLs hL
  · rw [sProjections_append, hLs_proj]
    exact hL_f

/-- Unconditional Section 3 Step 2: given any nonzero `sDiag S_rem` vector `f₁` in `ThreeKind Q U H2`
with no entirely-odd slots on `S_rem`, split `S_rem` into disjoint regions `X, Y, Z` and project
onto total region counts `f₂ = projectRegionCounts X Y Z cX cY f₁`, proving exact slot supports
on `X` (`(2,0)` or `(1,1)`), `Y` (`(1,0)`), and `Z` (zero first-odd), diagonal symmetry on each
region, and witness lifting from `f₂` to `f₁`. -/
theorem exists_region_XYZ_decomp {Q U H2 : ℕ} {S_rem : Finset T}
    {f₁ : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T}
    (hdiag : sDiag (fun _ => threeKindIsOdd) S_rem f₁) (hne : f₁ ≠ 0)
    (hno : ∀ x, f₁ x ≠ 0 → NoAllOdd (threeKindSlotKind x) S_rem) :
    ∃ (X Y Z : Finset T) (cX cY : ℕ × ℕ),
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = S_rem ∧
      let f₂ := projectRegionCounts X Y Z cX cY f₁
      f₂ ≠ 0 ∧
      sDiag (fun _ => threeKindIsOdd) X f₂ ∧
      sDiag (fun _ => threeKindIsOdd) Y f₂ ∧
      sDiag (fun _ => threeKindIsOdd) Z f₂ ∧
      (∀ x, f₂ x ≠ 0 → ∀ j ∈ X, threeKindSlotKind x j = (2, 0) ∨ threeKindSlotKind x j = (1, 1)) ∧
      (∀ x, f₂ x ≠ 0 → ∀ j ∈ Y, threeKindSlotKind x j = (1, 0)) ∧
      (∀ x, f₂ x ≠ 0 → ∀ j ∈ Z, (threeKindSlotKind x j).1 = 0) ∧
      (∀ L_X L_Y L_Z, Cover X L_X → Cover Y L_Y → Cover Z L_Z →
        sProjections (fun _ => threeKindIsOdd) (L_X ++ L_Y ++ L_Z) f₂ ≠ 0 →
        sSurvivesOn (fun _ => threeKindIsOdd) S_rem f₁ (L_X.length + L_Y.length + L_Z.length)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  let suppWords : Finset (SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :=
    univ.filter fun x => f₁ x ≠ 0
  have hnon : suppWords.Nonempty := ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
  obtain ⟨xStar, hxStar, hmax20⟩ :=
    exists_max_image suppWords (fun x => count20 (threeKindSlotKind x) S_rem) hnon
  let ωstar := threeKindSlotKind xStar
  let X := regionX ωstar S_rem
  let Y := regionY ωstar S_rem
  let Z := regionZ ωstar S_rem
  let cX : ℕ × ℕ := (2 * count20 ωstar S_rem + count11 ωstar S_rem, count11 ωstar S_rem)
  let cY : ℕ × ℕ := (Y.card, 0)
  let f₂ := projectRegionCounts X Y Z cX cY f₁
  have hXY : Disjoint X Y := regionX_disjoint_Y
  have hXZ : Disjoint X Z := regionX_disjoint_Z
  have hYZ : Disjoint Y Z := regionY_disjoint_Z
  have hnoStar : NoAllOdd ωstar S_rem := hno xStar (mem_filter.mp hxStar).2
  have hunion : X ∪ Y ∪ Z = S_rem := region_union_eq hnoStar
  have hmatch_iff (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :
      (regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0) ↔
      RegionCountsMatch ωstar (threeKindSlotKind x) S_rem := by
    rw [regionCounts_eq_sum_slotKind x X, regionCounts_eq_sum_slotKind x Y,
      regionCounts_eq_sum_slotKind x Z]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1,
        congrArg Prod.fst h2, congrArg Prod.snd h2, h3⟩
    · intro hm
      exact ⟨Prod.ext hm.X_first hm.X_second, Prod.ext hm.Y_first hm.Y_second, hm.Z_first⟩
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0
    have hval := congrFun h0 xStar
    have hself := (hmatch_iff xStar).mpr (regionCountsMatch_self (ωstar := ωstar) (S := S_rem))
    simp only [f₂, projectRegionCounts, hself, Pi.zero_apply] at hval
    exact (mem_filter.mp hxStar).2 hval
  have hdiagR : ∀ R, (R = X ∨ R = Y ∨ R = Z) → sDiag (fun _ => threeKindIsOdd) R f₂ := by
    intro R hR π hπ
    have hRsub : R ⊆ S_rem := by
      rcases hR with rfl | rfl | rfl
      · exact regionX_subset
      · exact regionY_subset
      · exact regionZ_subset
    have hπ_pres (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) :
        (regionCounts (sMove (fun _ => π) x) X = cX ∧
         regionCounts (sMove (fun _ => π) x) Y = cY ∧
         (regionCounts (sMove (fun _ => π) x) Z).1 = 0) ↔
        (regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0) := by
      rcases hR with rfl | rfl | rfl
      · rw [regionCounts_sMove_of_on x subset_rfl (fun _ => hπ),
          regionCounts_sMove_of_disjoint x hXY (fun _ => hπ),
          regionCounts_sMove_of_disjoint x hXZ (fun _ => hπ)]
      · rw [regionCounts_sMove_of_disjoint x hXY.symm (fun _ => hπ),
          regionCounts_sMove_of_on x subset_rfl (fun _ => hπ),
          regionCounts_sMove_of_disjoint x hYZ (fun _ => hπ)]
      · rw [regionCounts_sMove_of_disjoint x hXZ.symm (fun _ => hπ),
          regionCounts_sMove_of_disjoint x hYZ.symm (fun _ => hπ),
          regionCounts_sMove_of_on x subset_rfl (fun _ => hπ)]
    funext x
    unfold f₂ projectRegionCounts sAct
    dsimp only
    by_cases hc : regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0
    · rw [ite_eq_left ((hπ_pres x).mpr hc), ite_eq_left hc]
      exact congrFun (hdiag.mono _ hRsub π hπ) x
    · rw [ite_eq_right (mt (hπ_pres x).mp hc), ite_eq_right hc, mul_zero]
  have hsupp_data (x : SWord (fun _ : Fin 3 => ThreeKind Q U H2) T) (hx : f₂ x ≠ 0) :
      NoAllOdd (threeKindSlotKind x) S_rem ∧
      RegionCountsMatch ωstar (threeKindSlotKind x) S_rem ∧
      count20 (threeKindSlotKind x) S_rem ≤ count20 ωstar S_rem := by
    have hfx : f₁ x ≠ 0 := by
      by_contra h0; exact hx (by simp [f₂, projectRegionCounts, h0])
    have hcond : regionCounts x X = cX ∧ regionCounts x Y = cY ∧ (regionCounts x Z).1 = 0 := by
      by_contra hnot; exact hx (by simp [f₂, projectRegionCounts, hnot])
    exact ⟨hno x hfx, (hmatch_iff x).mp hcond, hmax20 x (mem_filter.mpr ⟨mem_univ _, hfx⟩)⟩
  refine ⟨X, Y, Z, cX, cY, hXY, hXZ, hYZ, hunion, hf₂_ne,
    hdiagR X (Or.inl rfl), hdiagR Y (Or.inr (Or.inl rfl)), hdiagR Z (Or.inr (Or.inr rfl)),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hnox, hmx, hmax_x⟩ := hsupp_data x hx
    exact (region_X_exact_support hnox hmx hmax_x).2.2.2
  · intro x hx
    obtain ⟨hnox, hmx, hmax_x⟩ := hsupp_data x hx
    exact region_Y_exact_10 hnox hmx hmax_x
  · intro x hx
    obtain ⟨_, hmx, _⟩ := hsupp_data x hx
    exact region_Z_zero_first hmx
  · intro L_X L_Y L_Z hLX hLY hLZ hne_proj
    have hcov : Cover S_rem (L_X ++ L_Y ++ L_Z) := by
      rw [← hunion]
      exact cover_append_disjoint (disjoint_union_left.mpr ⟨hXZ, hYZ⟩)
        (cover_append_disjoint hXY hLX hLY) hLZ
    have hcomm : ∀ S ∈ L_X ++ L_Y ++ L_Z, ∀ g : SForm (fun _ : Fin 3 => ThreeKind Q U H2) T,
        projectRegionCounts X Y Z cX cY (sProject (fun _ => threeKindIsOdd) S g) =
          sProject (fun _ => threeKindIsOdd) S (projectRegionCounts X Y Z cX cY g) := by
      intro S hS g
      have hsub : S ⊆ X ∨ S ⊆ Y ∨ S ⊆ Z := by
        rcases List.mem_append.mp hS with hXYm | hZm
        · rcases List.mem_append.mp hXYm with hXm | hYm
          · exact Or.inl (cover_subset_of_mem hLX hXm)
          · exact Or.inr (Or.inl (cover_subset_of_mem hLY hYm))
        · exact Or.inr (Or.inr (cover_subset_of_mem hLZ hZm))
      exact projectRegionCounts_commute_sProject hXY hXZ hYZ hsub cX cY g
    have hf₁_proj : sProjections (fun _ => threeKindIsOdd) (L_X ++ L_Y ++ L_Z) f₁ ≠ 0 := by
      intro h0
      apply hne_proj
      rw [← sProjections_commute_of_commute _ (projectRegionCounts X Y Z cX cY) _ hcomm f₁, h0]
      funext x; simp [projectRegionCounts]
    exact ⟨L_X ++ L_Y ++ L_Z, hcov, by simp; omega, hf₁_proj⟩

end SectionThreeModel

end SecantAboveThree
