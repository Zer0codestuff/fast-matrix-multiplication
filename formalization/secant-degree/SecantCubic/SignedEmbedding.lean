import SecantCubic.YoungIdempotents
import SecantCubic.YoungPieri
import SecantCubic.Residual

/-!
# Single-Color and Multi-Color Signed Models and Exact Letter Interaction Identity Eq. (7)

STATUS: WORK IN PROGRESS (draft, not imported by `SecantCubic.lean`, not yet compiled because
it depends on the unfinished `YoungPieri.lean`, and excluded from `lake build` and `AuditCubic.lean`).

Draft formalization of Section 4 ("A signed model" and "Letter interactions
and contents") of the manuscript:
- `preimageSet`, `inducedPerm`, and `mergePerm` with exact cocycle and intertwining laws
- Iterated `2h`-peeling (`h` columns via `peelCol`, `h` rows via `peelRow`) with exact
  residual height/width bound `≤ N / (h + 1)` and exact content-sum shifts
- One-step Frobenius reciprocity isometry `peelStepEmbed` via `YoungPieri.vAlt`/`vTriv`
  and Schur's Lemma (`YoungRep.intertwiner_eq_smul_one`)
- Iterated `2h`-step `S_N`-equivariant isometry `signedColorEmbed` into the signed model
  `SignedSpace` with the conditional type property at every intermediate stage `k ≤ 2h`
- Self-adjoint class interaction operators `classInter l u`, one-sided PSD bounds on the
  entire signed model via `YoungPieri.vertPieri_only_if`/`horizPieri_only_if` and
  `YD.vertStrip_content_le`/`horizStrip_content_ge`, and exact **Eq. (7)**:
  `classInter (some l) u F = (-ε_l * N_u) • F` for every `l < u`.
- Multi-color signed model across `c : κ.Color` with slot-first reordering unitary and
  adjacent slot-swap sign `(-1)^(u * v)`.
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm YoungOrth YoungRep YoungIdem YoungPieri
open scoped Classical ComplexConjugate

namespace SignedModel

/-! ## Section 1: Induced Permutations on Subsets and Disjoint Merging -/

section SubsetPerms

/-- Preimage of a finset `A ⊆ Fin N` under `σ : Perm (Fin N)`: `t ∈ preimageSet σ A ↔ σ t ∈ A`. -/
def preimageSet {N : ℕ} (σ : Perm (Fin N)) (A : Finset (Fin N)) : Finset (Fin N) :=
  A.image σ⁻¹

theorem mem_preimageSet {N : ℕ} (σ : Perm (Fin N)) (A : Finset (Fin N)) (t : Fin N) :
    t ∈ preimageSet σ A ↔ σ t ∈ A := by
  unfold preimageSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨σ t, h, by simp⟩

theorem card_preimageSet {N : ℕ} (σ : Perm (Fin N)) (A : Finset (Fin N)) :
    (preimageSet σ A).card = A.card :=
  Finset.card_image_of_injective A σ⁻¹.injective

theorem preimageSet_one {N : ℕ} (A : Finset (Fin N)) : preimageSet (1 : Perm (Fin N)) A = A := by
  ext t; simp [mem_preimageSet]

theorem preimageSet_mul {N : ℕ} (σ τ : Perm (Fin N)) (A : Finset (Fin N)) :
    preimageSet (σ * τ) A = preimageSet τ (preimageSet σ A) := by
  ext t; simp [mem_preimageSet, Perm.mul_apply]

theorem preimageSet_disjoint {N : ℕ} (σ : Perm (Fin N)) {A B : Finset (Fin N)}
    (h : Disjoint A B) : Disjoint (preimageSet σ A) (preimageSet σ B) := by
  rw [Finset.disjoint_left] at h ⊢
  intro t htA htB
  exact h ((mem_preimageSet σ A t).mp htA) ((mem_preimageSet σ B t).mp htB)

theorem preimageSet_union {N : ℕ} (σ : Perm (Fin N)) (A B : Finset (Fin N)) :
    preimageSet σ (A ∪ B) = preimageSet σ A ∪ preimageSet σ B := by
  ext t; simp [mem_preimageSet]

theorem preimageSet_compl {N : ℕ} (σ : Perm (Fin N)) (A : Finset (Fin N)) :
    preimageSet σ Aᶜ = (preimageSet σ A)ᶜ := by
  ext t; simp [mem_preimageSet]

theorem preimageSet_univ {N : ℕ} (σ : Perm (Fin N)) :
    preimageSet σ (Finset.univ : Finset (Fin N)) = Finset.univ := by
  ext t; simp [mem_preimageSet]

/-- Transport of order-preserving indices under `σ`: maps rank `i` in `preimageSet σ A` to
the rank of `σ (emb' i)` in `A`. Satisfies the exact cocycle law `inducedPerm_mul`! -/
def inducedPerm {N : ℕ} (A : Finset (Fin N)) (σ : Perm (Fin N)) : Perm (Fin A.card) where
  toFun i :=
    (A.orderIsoOfFin rfl).symm
      ⟨σ ((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A) i).1,
        (mem_preimageSet σ A _).mp ((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A) i).2⟩
  invFun j :=
    ((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A)).symm
      ⟨σ⁻¹ ((A.orderIsoOfFin rfl) j).1,
        (mem_preimageSet σ A _).mpr (by simpa using (A.orderIsoOfFin rfl j).2)⟩
  left_inv i := by
    apply ((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A)).injective
    simp [OrderIso.apply_symm_apply]
  right_inv j := by
    apply (A.orderIsoOfFin rfl).injective
    simp [OrderIso.apply_symm_apply]

theorem inducedPerm_apply {N : ℕ} (A : Finset (Fin N)) (σ : Perm (Fin N)) (i : Fin A.card) :
    ((A.orderIsoOfFin rfl) (inducedPerm A σ i)).1 =
      σ (((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A)) i).1 := by
  dsimp only [inducedPerm, Equiv.coe_fn_mk]
  rw [OrderIso.apply_symm_apply]

theorem inducedPerm_one {N : ℕ} (A : Finset (Fin N)) :
    inducedPerm A (1 : Perm (Fin N)) = 1 := by
  ext i
  have h1 := inducedPerm_apply A 1 i
  simp only [Perm.one_apply] at h1
  have h2 : ((preimageSet (1 : Perm (Fin N)) A).orderIsoOfFin (card_preimageSet 1 A) i).1 =
      (A.orderIsoOfFin rfl i).1 := by
    have hpre := preimageSet_one A
    have heq : ∀ (B : Finset (Fin N)) (hB : B = A) (hc : B.card = A.card),
        (B.orderIsoOfFin hc i).1 = (A.orderIsoOfFin rfl i).1 := by
      rintro _ rfl _; rfl
    exact heq _ hpre _
  rw [h2] at h1
  exact congrArg Fin.val ((A.orderIsoOfFin rfl).injective (Subtype.ext h1))

theorem inducedPerm_mul {N : ℕ} (A : Finset (Fin N)) (σ τ : Perm (Fin N)) :
    inducedPerm A (σ * τ) =
      inducedPerm A σ *
        (finCongr (card_preimageSet σ A)).permCongr (inducedPerm (preimageSet σ A) τ) := by
  apply Equiv.ext; intro i
  apply (A.orderIsoOfFin rfl).injective
  apply Subtype.ext
  rw [inducedPerm_apply, Perm.mul_apply, inducedPerm_apply]
  simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply]
  congr 1
  have h1 := inducedPerm_apply (preimageSet σ A) τ (finCongr (card_preimageSet σ A).symm i)
  have hcast : ∀ (B : Finset (Fin N)) (h1 h2 : B.card = A.card) (k : Fin B.card),
      (B.orderIsoOfFin h1 (finCongr h1 k)).1 = (B.orderIsoOfFin rfl k).1 := by
    intro B h1 _ k
    have h3 : B.orderIsoOfFin h1 (finCongr h1 k) = B.orderIsoOfFin rfl k := by
      subst h1; rfl
    exact congrArg Subtype.val h3
  rw [hcast (preimageSet σ A) (card_preimageSet σ A) (card_preimageSet σ A), h1]
  congr 1
  have hpre : preimageSet (σ * τ) A = preimageSet τ (preimageSet σ A) := preimageSet_mul σ τ A
  have hhelp : ∀ (B C : Finset (Fin N)) (hBC : B = C) (hB : B.card = A.card)
      (hC : C.card = (preimageSet σ A).card) (j : Fin A.card),
      (B.orderIsoOfFin hB j).1 = (C.orderIsoOfFin hC (finCongr (card_preimageSet σ A).symm j)).1 := by
    rintro B _ rfl hB hC j
    have hce : (finCongr (card_preimageSet σ A).symm j).val = j.val := rfl
    have heq : B.orderIsoOfFin hB j = B.orderIsoOfFin hC (finCongr (card_preimageSet σ A).symm j) := by
      cases hB; cases hC; congr 1; exact Fin.ext hce.symm
    exact congrArg Subtype.val heq
  exact hhelp _ _ hpre _ _ i

theorem inducedPerm_sign_mul {N : ℕ} (A : Finset (Fin N)) (σ τ : Perm (Fin N)) :
    Perm.sign (inducedPerm A (σ * τ)) =
      Perm.sign (inducedPerm A σ) * Perm.sign (inducedPerm (preimageSet σ A) τ) := by
  rw [inducedPerm_mul, map_mul, Perm.sign_permCongr]

theorem inducedPerm_of_fix {N : ℕ} (A : Finset (Fin N)) (σ : Perm (Fin N))
    (hfix : ∀ t ∈ A, σ t = t) :
    preimageSet σ A = A ∧ inducedPerm A σ = 1 := by
  have hpre : preimageSet σ A = A := by
    ext t
    rw [mem_preimageSet]
    constructor
    · intro h
      have h1 := hfix (σ t) h
      have h2 := σ.injective h1
      rwa [h2] at h
    · intro h; rwa [hfix t h]
  refine ⟨hpre, ?_⟩
  apply Equiv.ext; intro i
  apply (A.orderIsoOfFin rfl).injective
  apply Subtype.ext
  rw [inducedPerm_apply, Perm.one_apply]
  have heq : ((preimageSet σ A).orderIsoOfFin (card_preimageSet σ A) i).1 = (A.orderIsoOfFin rfl i).1 := by
    have hhelp : ∀ (B : Finset (Fin N)) (hB : B = A) (hc : B.card = A.card),
        (B.orderIsoOfFin hc i).1 = (A.orderIsoOfFin rfl i).1 := by rintro _ rfl _; rfl
    exact hhelp _ hpre _
  rw [heq, hfix _ (A.orderIsoOfFin rfl i).2]

theorem inducedPerm_swap_mem {N : ℕ} (A : Finset (Fin N)) {a b : Fin N}
    (ha : a ∈ A) (hb : b ∈ A) :
    preimageSet (Equiv.swap a b) A = A ∧
    inducedPerm A (Equiv.swap a b) =
      Equiv.swap ((A.orderIsoOfFin rfl).symm ⟨a, ha⟩) ((A.orderIsoOfFin rfl).symm ⟨b, hb⟩) := by
  have hpre : preimageSet (Equiv.swap a b) A = A := by
    ext t; rw [mem_preimageSet]
    by_cases h1 : t = a
    · subst h1; simp [ha, hb]
    · by_cases h2 : t = b
      · subst h2; simp [ha, hb]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨hpre, ?_⟩
  apply Equiv.ext; intro i
  apply (A.orderIsoOfFin rfl).injective
  apply Subtype.ext
  rw [inducedPerm_apply]
  have heq : ((preimageSet (Equiv.swap a b) A).orderIsoOfFin (card_preimageSet _ A) i).1 =
      (A.orderIsoOfFin rfl i).1 := by
    have hhelp : ∀ (B : Finset (Fin N)) (hB : B = A) (hc : B.card = A.card),
        (B.orderIsoOfFin hc i).1 = (A.orderIsoOfFin rfl i).1 := by rintro _ rfl _; rfl
    exact hhelp _ hpre _
  rw [heq]
  by_cases h1 : i = (A.orderIsoOfFin rfl).symm ⟨a, ha⟩
  · subst h1; simp [OrderIso.apply_symm_apply]
  · by_cases h2 : i = (A.orderIsoOfFin rfl).symm ⟨b, hb⟩
    · subst h2; simp [OrderIso.apply_symm_apply]
    · have ha' : (A.orderIsoOfFin rfl i).1 ≠ a := fun e =>
        h1 ((A.orderIsoOfFin rfl).injective (by simp [Subtype.ext e]))
      have hb' : (A.orderIsoOfFin rfl i).1 ≠ b := fun e =>
        h2 ((A.orderIsoOfFin rfl).injective (by simp [Subtype.ext e]))
      rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Permutation interleaving the sorted elements of `A` (positions `< A.card`) and the sorted
elements of `B` (positions `≥ A.card`) into the sorted order of `A ∪ B`! -/
def mergePerm {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B) :
    Perm (Fin (A.card + B.card)) := by
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  let eAB := (A ∪ B).orderIsoOfFin hcard
  let fwd : Fin (A.card + B.card) → Fin (A.card + B.card) := fun k =>
    if hk : k.val < A.card then
      eAB.symm ⟨(A.orderIsoOfFin rfl ⟨k.val, hk⟩).1, Finset.mem_union_left B (A.orderIsoOfFin rfl _).2⟩
    else
      eAB.symm ⟨(B.orderIsoOfFin rfl ⟨k.val - A.card, by omega⟩).1,
        Finset.mem_union_right A (B.orderIsoOfFin rfl _).2⟩
  have hinj : Function.Injective fwd := by
    intro x y hxy
    by_cases hx : x.val < A.card <;> by_cases hy : y.val < A.card
    · simp only [fwd, dite_eq_left hx, dite_eq_left hy] at hxy
      have h1 := congrArg Subtype.val (eAB.symm.injective hxy)
      have h2 := congrArg Fin.val ((A.orderIsoOfFin rfl).injective (Subtype.ext h1))
      exact Fin.ext h2
    · simp only [fwd, dite_eq_left hx, dite_eq_right hy] at hxy
      have h1 := congrArg Subtype.val (eAB.symm.injective hxy)
      exact absurd (h1 ▸ (A.orderIsoOfFin rfl _).2)
        (Finset.disjoint_right.mp hAB (B.orderIsoOfFin rfl _).2)
    · simp only [fwd, dite_eq_right hx, dite_eq_left hy] at hxy
      have h1 := congrArg Subtype.val (eAB.symm.injective hxy)
      exact absurd (h1.symm ▸ (A.orderIsoOfFin rfl _).2)
        (Finset.disjoint_right.mp hAB (B.orderIsoOfFin rfl _).2)
    · simp only [fwd, dite_eq_right hx, dite_eq_right hy] at hxy
      have h1 := congrArg Subtype.val (eAB.symm.injective hxy)
      have h2 := congrArg Fin.val ((B.orderIsoOfFin rfl).injective (Subtype.ext h1))
      dsimp only at h2
      exact Fin.ext (by omega)
  exact Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

theorem mergePerm_apply_lt {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (k : Fin (A.card + B.card)) (hk : k.val < A.card) :
    ((A ∪ B).orderIsoOfFin (Finset.card_union_of_disjoint hAB) (mergePerm hAB k)).1 =
      (A.orderIsoOfFin rfl ⟨k.val, hk⟩).1 := by
  dsimp only [mergePerm]
  change ((A ∪ B).orderIsoOfFin _ (if hk' : k.val < A.card then _ else _)).1 = _
  rw [dite_eq_left hk, OrderIso.apply_symm_apply]

theorem mergePerm_apply_ge {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (k : Fin (A.card + B.card)) (hk : ¬ k.val < A.card) :
    ((A ∪ B).orderIsoOfFin (Finset.card_union_of_disjoint hAB) (mergePerm hAB k)).1 =
      (B.orderIsoOfFin rfl ⟨k.val - A.card, by omega⟩).1 := by
  dsimp only [mergePerm]
  change ((A ∪ B).orderIsoOfFin _ (if hk' : k.val < A.card then _ else _)).1 = _
  rw [dite_eq_right hk, OrderIso.apply_symm_apply]

/-- Exact intertwining law of `mergePerm`: conjugating `inducedPerm (A ∪ B) σ` by `mergePerm`
splits it into `embedLeft (inducedPerm A σ) * embedRight (inducedPerm B σ)`! -/
theorem mergePerm_intertwine {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (σ : Perm (Fin N)) :
    (mergePerm hAB)⁻¹ *
      (finCongr (Finset.card_union_of_disjoint hAB)).permCongr (inducedPerm (A ∪ B) σ) *
      (finCongr (by rw [card_preimageSet, card_preimageSet])).permCongr
        (mergePerm (preimageSet_disjoint σ hAB)) =
      embedLeft (Nat.le_add_right A.card B.card) (inducedPerm A σ) *
      embedRight rfl (inducedPerm B σ) := by
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hAB' := preimageSet_disjoint σ hAB
  have hcard' : (preimageSet σ A ∪ preimageSet σ B).card =
      (preimageSet σ A).card + (preimageSet σ B).card := Finset.card_union_of_disjoint hAB'
  have hpreU : preimageSet σ (A ∪ B) = preimageSet σ A ∪ preimageSet σ B := preimageSet_union σ A B
  have heAB_cast : ∀ (k : Fin (A.card + B.card)),
      ((A ∪ B).orderIsoOfFin hcard k).1 = ((A ∪ B).orderIsoOfFin rfl (finCongr hcard.symm k)).1 := by
    intro k; cases hcard; rfl
  apply Equiv.ext; intro k
  apply (mergePerm hAB).injective
  apply ((A ∪ B).orderIsoOfFin hcard).injective
  apply Subtype.ext
  -- Evaluate LHS
  have hLHS : ((A ∪ B).orderIsoOfFin hcard
      ((mergePerm hAB) (((mergePerm hAB)⁻¹ *
        (finCongr hcard).permCongr (inducedPerm (A ∪ B) σ) *
        (finCongr (by rw [card_preimageSet, card_preimageSet])).permCongr (mergePerm hAB')) k))).1 =
      σ (((preimageSet σ A ∪ preimageSet σ B).orderIsoOfFin hcard')
        (mergePerm hAB' (finCongr (by rw [card_preimageSet, card_preimageSet]).symm k))).1 := by
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, Equiv.permCongr_apply, finCongr_apply]
    rw [heAB_cast]
    have hsim : (finCongr hcard.symm (finCongr hcard (inducedPerm (A ∪ B) σ
        (finCongr hcard.symm (finCongr (by rw [card_preimageSet, card_preimageSet])
          (mergePerm hAB' (finCongr (by rw [card_preimageSet, card_preimageSet]).symm k))))))) =
        inducedPerm (A ∪ B) σ (finCongr (by rw [hcard', card_preimageSet, card_preimageSet, hcard])
          (mergePerm hAB' (finCongr (by rw [card_preimageSet, card_preimageSet]).symm k))) := by
      ext; simp
    rw [hsim, inducedPerm_apply]
    congr 1
    have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y) (hX : X.card = (A ∪ B).card)
        (hY : Y.card = (preimageSet σ A).card + (preimageSet σ B).card)
        (j : Fin ((preimageSet σ A).card + (preimageSet σ B).card)),
        (X.orderIsoOfFin hX (finCongr (by rw [hY, card_preimageSet, card_preimageSet, hcard]) j)).1 =
        (Y.orderIsoOfFin hY j).1 := by
      rintro X _ rfl hX hY j
      cases hX; cases hY; rfl
    exact hhelp _ _ hpreU _ hcard' _
  rw [hLHS]
  by_cases hk : k.val < A.card
  · have hk' : (finCongr (by rw [card_preimageSet, card_preimageSet] :
        (preimageSet σ A).card + (preimageSet σ B).card = A.card + B.card).symm k).val < (preimageSet σ A).card := by
      simpa [card_preimageSet] using hk
    rw [mergePerm_apply_lt hAB' _ hk']
    have hR : (embedLeft (Nat.le_add_right A.card B.card) (inducedPerm A σ) *
        embedRight rfl (inducedPerm B σ)) k =
        ⟨(inducedPerm A σ ⟨k.val, hk⟩).val, by have := (inducedPerm A σ ⟨k.val, hk⟩).isLt; omega⟩ := by
      rw [Perm.mul_apply]
      have h1 : embedRight (N := A.card + B.card) (r := A.card) (m := B.card) rfl (inducedPerm B σ) k = k := by
        unfold embedRight; simp [hk]
      rw [h1]; unfold embedLeft; simp [hk]
    rw [hR, mergePerm_apply_lt hAB _ (by simp; exact (inducedPerm A σ ⟨k.val, hk⟩).isLt)]
    have h2 := inducedPerm_apply A σ ⟨k.val, hk⟩
    rw [show (⟨(inducedPerm A σ ⟨k.val, hk⟩).val, (inducedPerm A σ ⟨k.val, hk⟩).isLt⟩ : Fin A.card) =
        inducedPerm A σ ⟨k.val, hk⟩ from Fin.eta _ _, h2]
    congr 1
    have hhelp : ∀ (X : Finset (Fin N)) (hX : X.card = A.card) (j : Fin A.card),
        (X.orderIsoOfFin rfl ⟨j.val, by omega⟩).1 = (X.orderIsoOfFin hX j).1 := by
      intro X hX j; subst hX; rfl
    exact (hhelp (preimageSet σ A) (card_preimageSet σ A) ⟨k.val, hk⟩)
  · have hk' : ¬ (finCongr (by rw [card_preimageSet, card_preimageSet] :
        (preimageSet σ A).card + (preimageSet σ B).card = A.card + B.card).symm k).val < (preimageSet σ A).card := by
      simpa [card_preimageSet] using hk
    rw [mergePerm_apply_ge hAB' _ hk']
    let jB : Fin B.card := ⟨k.val - A.card, by omega⟩
    have hR : (embedLeft (Nat.le_add_right A.card B.card) (inducedPerm A σ) *
        embedRight rfl (inducedPerm B σ)) k =
        ⟨A.card + (inducedPerm B σ jB).val, by have := (inducedPerm B σ jB).isLt; omega⟩ := by
      rw [Perm.mul_apply]
      have h1 : embedRight (N := A.card + B.card) (r := A.card) (m := B.card) rfl (inducedPerm B σ) k =
          ⟨A.card + (inducedPerm B σ jB).val, by have := (inducedPerm B σ jB).isLt; omega⟩ := by
        unfold embedRight; simp [hk, jB]
      rw [h1]; unfold embedLeft; simp [show ¬ A.card + (inducedPerm B σ jB).val < A.card by omega]
    rw [hR, mergePerm_apply_ge hAB _ (by simp)]
    have h2 := inducedPerm_apply B σ jB
    have heqB : (⟨A.card + (inducedPerm B σ jB).val - A.card, by have := (inducedPerm B σ jB).isLt; omega⟩ : Fin B.card) =
        inducedPerm B σ jB := Fin.ext (by dsimp; omega)
    rw [heqB, h2]
    congr 1
    have hhelp : ∀ (X : Finset (Fin N)) (hX : X.card = B.card) (j : Fin B.card),
        (X.orderIsoOfFin rfl ⟨j.val, by omega⟩).1 = (X.orderIsoOfFin hX j).1 := by
      intro X hX j; subst hX; rfl
    have hval : (finCongr (by rw [card_preimageSet, card_preimageSet] :
        (preimageSet σ A).card + (preimageSet σ B).card = A.card + B.card).symm k).val - (preimageSet σ A).card =
        jB.val := by simp [card_preimageSet, jB]
    have heq2 : (⟨(finCongr (by rw [card_preimageSet, card_preimageSet] :
        (preimageSet σ A).card + (preimageSet σ B).card = A.card + B.card).symm k).val - (preimageSet σ A).card, by omega⟩ :
        Fin (preimageSet σ B).card) = ⟨jB.val, by rw [card_preimageSet]; exact jB.isLt⟩ := Fin.ext hval
    rw [heq2]
    exact hhelp (preimageSet σ B) (card_preimageSet σ B) jB

theorem sign_embedLeft {N r : ℕ} (hr : r ≤ N) (σ : Perm (Fin r)) :
    Perm.sign (embedLeft hr σ) = Perm.sign σ := by
  refine perm_induction_adjSwap (P := fun σ => Perm.sign (embedLeft hr σ) = Perm.sign σ) ?_ ?_ σ
  · have h1 : embedLeft hr (1 : Perm (Fin r)) = 1 := by ext k; unfold embedLeft; by_cases h : k.val < r <;> simp [h]
    rw [h1, map_one, map_one]
  · intro i hi ρ ih
    rw [embedLeft_mul, map_mul, map_mul, ih, embedLeft_adjSwap]
    unfold adjSwap
    rw [Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega),
      Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]

theorem sign_embedRight {N r m : ℕ} (hrm : r + m = N) (σ : Perm (Fin m)) :
    Perm.sign (embedRight hrm σ) = Perm.sign σ := by
  refine perm_induction_adjSwap (P := fun σ => Perm.sign (embedRight hrm σ) = Perm.sign σ) ?_ ?_ σ
  · have h1 : embedRight hrm (1 : Perm (Fin m)) = 1 := by
      ext k; unfold embedRight; by_cases h : k.val < r <;> simp [h]; omega
    rw [h1, map_one, map_one]
  · intro i hi ρ ih
    rw [embedRight_mul, map_mul, map_mul, ih, embedRight_adjSwap]
    unfold adjSwap
    rw [Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega),
      Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]

/-- Exact crossing-sign identity for `mergePerm`! -/
theorem mergePerm_sign_mul {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (σ : Perm (Fin N)) :
    Perm.sign (mergePerm hAB) * Perm.sign (inducedPerm (A ∪ B) σ) *
      Perm.sign (mergePerm (preimageSet_disjoint σ hAB)) =
      Perm.sign (inducedPerm A σ) * Perm.sign (inducedPerm B σ) := by
  have h := congrArg Perm.sign (mergePerm_intertwine hAB σ)
  simp only [map_mul, map_inv, Perm.sign_permCongr, sign_embedLeft, sign_embedRight] at h
  have hinv : (Perm.sign (mergePerm hAB))⁻¹ = Perm.sign (mergePerm hAB) := by
    rcases Int.units_eq_one_or (Perm.sign (mergePerm hAB)) with hs | hs <;> simp [hs]
  rwa [hinv] at h

/-- Specialization of `mergePerm` to `(Aᶜ, A)` inside `Fin N`: sends `< r` to `Aᶜ` increasing
and `≥ r` to `A` increasing! -/
def splitPerm {N r m : ℕ} (hrm : r + m = N) (A : Finset (Fin N)) (hA : A.card = m) :
    Perm (Fin N) :=
  have hAc : Aᶜ.card = r := by
    have := Finset.card_compl A; rw [Fintype.card_fin, hA] at this; omega
  (finCongr (by rw [hAc, hA, hrm])).permCongr (mergePerm (disjoint_compl_left : Disjoint Aᶜ A))

theorem splitPerm_intertwine {N r m : ℕ} (hrm : r + m = N) (A : Finset (Fin N)) (hA : A.card = m)
    (σ : Perm (Fin N)) :
    (splitPerm hrm A hA)⁻¹ * σ * splitPerm hrm (preimageSet σ A) ((card_preimageSet σ A).trans hA) =
      embedLeft (by omega : r ≤ N) ((finCongr (by have := Finset.card_compl A; rw [Fintype.card_fin, hA] at this; omega : Aᶜ.card = r)).permCongr (inducedPerm Aᶜ σ)) *
      embedRight hrm ((finCongr hA).permCongr (inducedPerm A σ)) := by
  have hAc : Aᶜ.card = r := by have := Finset.card_compl A; rw [Fintype.card_fin, hA] at this; omega
  have hU : Aᶜ ∪ A = (Finset.univ : Finset (Fin N)) := Finset.compl_union_self A
  have htot : Aᶜ.card + A.card = N := by omega
  have h1 := mergePerm_intertwine (disjoint_compl_left : Disjoint Aᶜ A) σ
  -- Conjugate `h1` by `finCongr htot : Fin (Aᶜ.card + A.card) ≃ Fin N`!
  have hindU : (finCongr (Finset.card_union_of_disjoint (disjoint_compl_left : Disjoint Aᶜ A))).permCongr
      (inducedPerm (Aᶜ ∪ A) σ) = (finCongr htot).symm.permCongr σ := by
    apply Equiv.ext; intro k
    have hcardU : (Aᶜ ∪ A).card = N := by rw [hU, Finset.card_univ, Fintype.card_fin]
    have hord_univ : ∀ (X : Finset (Fin N)) (hX : X = Finset.univ) (hc : X.card = N) (j : Fin N),
        (X.orderIsoOfFin hc j).1 = j := by
      rintro X rfl _ j
      have h1 : ∀ (n : ℕ) (f : Fin n ≃o ↥(Finset.univ : Finset (Fin n))) (i : Fin n), (f i).1 = i := by
        intro n f
        let g : Fin n ≃o Fin n :=
          { toFun := fun i => (f i).1
            invFun := fun i => f.symm ⟨i, Finset.mem_univ i⟩
            left_inv := fun i => by simp
            right_inv := fun i => by simp
            map_rel_iff' := fun {a b} => f.map_rel_iff' }
        intro i; exact congrArg (fun e : Fin n ≃o Fin n => e i) (Subsingleton.elim g (OrderIso.refl _))
      exact h1 N (Finset.univ.orderIsoOfFin (by simp)) j
    have hev := inducedPerm_apply (Aᶜ ∪ A) σ (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k)
    have hpre : preimageSet σ (Aᶜ ∪ A) = Finset.univ := by rw [hU, preimageSet_univ]
    have hL1 : ((Aᶜ ∪ A).orderIsoOfFin rfl (inducedPerm (Aᶜ ∪ A) σ
        (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k))).1 =
        ((finCongr htot) (((finCongr (Finset.card_union_of_disjoint disjoint_compl_left)).permCongr
          (inducedPerm (Aᶜ ∪ A) σ)) k)) := by
      have h2 := hord_univ (Aᶜ ∪ A) hU hcardU
      have h3 : ((Aᶜ ∪ A).orderIsoOfFin rfl (inducedPerm (Aᶜ ∪ A) σ
          (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k))).1 =
          ((Aᶜ ∪ A).orderIsoOfFin hcardU (finCongr hcardU (inducedPerm (Aᶜ ∪ A) σ
            (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k)))).1 := by
        cases hcardU; rfl
      rw [h3, h2]; ext; simp
    have hR1 : ((preimageSet σ (Aᶜ ∪ A)).orderIsoOfFin (card_preimageSet σ (Aᶜ ∪ A))
        (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k)).1 = finCongr htot k := by
      have h2 := hord_univ (preimageSet σ (Aᶜ ∪ A)) hpre (by rw [card_preimageSet, hcardU])
      have h3 : ((preimageSet σ (Aᶜ ∪ A)).orderIsoOfFin (card_preimageSet σ (Aᶜ ∪ A))
          (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k)).1 =
          ((preimageSet σ (Aᶜ ∪ A)).orderIsoOfFin (by rw [card_preimageSet, hcardU]) (finCongr htot k)).1 := by
        have hv : (finCongr (Finset.card_union_of_disjoint disjoint_compl_left).symm k).val = (finCongr htot k).val := rfl
        have hce : (card_preimageSet σ (Aᶜ ∪ A)) = (by rw [card_preimageSet, hcardU] : (preimageSet σ (Aᶜ ∪ A)).card = N) ▸ hcardU.symm := by rfl
        cases hcardU; congr 1; exact Fin.ext hv
      rw [h3, h2]
    rw [hL1, hR1] at hev
    apply (finCongr htot).injective
    simpa [Equiv.permCongr_apply] using hev
  rw [hindU] at h1
  have h2 := congrArg ((finCongr htot).permCongr) h1
  simp only [map_mul, map_inv, Equiv.permCongr_trans] at h2
  -- Identify LHS and RHS of `h2` with our statement!
  have hL : (finCongr htot).permCongr (mergePerm (disjoint_compl_left : Disjoint Aᶜ A))⁻¹ *
      (finCongr htot).permCongr ((finCongr htot).symm.permCongr σ) *
      (finCongr htot).permCongr ((finCongr (by rw [card_preimageSet, card_preimageSet])).permCongr
        (mergePerm (preimageSet_disjoint σ disjoint_compl_left))) =
      (splitPerm hrm A hA)⁻¹ * σ * splitPerm hrm (preimageSet σ A) ((card_preimageSet σ A).trans hA) := by
    congr 1
    · congr 1
      · simp [splitPerm]
      · ext x; simp [Equiv.permCongr_apply]
    · unfold splitPerm
      have hpreC : preimageSet σ Aᶜ = (preimageSet σ A)ᶜ := preimageSet_compl σ A
      have hhelp : ∀ (X : Finset (Fin N)) (hX : X = (preimageSet σ A)ᶜ)
          (hD : Disjoint X (preimageSet σ A)) (hc : X.card + (preimageSet σ A).card = N),
          (finCongr hc).permCongr (mergePerm hD) =
          (finCongr (by rw [Finset.card_compl, Fintype.card_fin, card_preimageSet, hA]; omega)).permCongr
            (mergePerm (disjoint_compl_left : Disjoint (preimageSet σ A)ᶜ (preimageSet σ A))) := by
        rintro _ rfl _ _; rfl
      simpa only [Equiv.permCongr_apply] using
        (by
          ext x
          have := congrArg (fun p : Perm (Fin N) => p x)
            (hhelp (preimageSet σ Aᶜ) hpreC (preimageSet_disjoint σ disjoint_compl_left)
              (by rw [card_preimageSet, card_preimageSet, htot]))
          simpa [Equiv.permCongr_apply] using this)
  have hR : (finCongr htot).permCongr
      (embedLeft (Nat.le_add_right Aᶜ.card A.card) (inducedPerm Aᶜ σ)) *
      (finCongr htot).permCongr (embedRight rfl (inducedPerm A σ)) =
      embedLeft (by omega : r ≤ N) ((finCongr hAc).permCongr (inducedPerm Aᶜ σ)) *
      embedRight hrm ((finCongr hA).permCongr (inducedPerm A σ)) := by
    congr 1
    · ext x
      simp only [Equiv.permCongr_apply, embedLeft, finCongr_apply, Fin.val_cast]
      by_cases hx : x.val < Aᶜ.card
      · have hx' : x.val < r := by omega
        simp [hx, hx']
      · have hx' : ¬ x.val < r := by omega
        simp [hx, hx']
    · ext x
      simp only [Equiv.permCongr_apply, embedRight, finCongr_apply, Fin.val_cast]
      by_cases hx : x.val < Aᶜ.card
      · have hx' : x.val < r := by omega
        simp [hx, hx']
      · have hx' : ¬ x.val < r := by omega
        simp [hx, hx', hAc]
  rw [← hL, ← hR]
  simpa only [map_mul, map_inv] using h2

end SubsetPerms

/-! ## Section 2: Iterated `2h`-Peeling of a Young Diagram -/

section Peeling

/-- Iteratively peel `k` first columns from `μ`. -/
def peelColIter (μ : YoungDiagram) : ℕ → YoungDiagram
  | 0 => μ
  | k + 1 => peelCol (peelColIter μ k)

/-- Iteratively peel `k` first rows from `μ`. -/
def peelRowIter (μ : YoungDiagram) : ℕ → YoungDiagram
  | 0 => μ
  | k + 1 => peelRow (peelRowIter μ k)

theorem peelColIter_colLen (μ : YoungDiagram) (k j : ℕ) :
    (peelColIter μ k).colLen j = μ.colLen (j + k) := by
  induction k generalizing j with
  | zero => simp [peelColIter]
  | succ k ih =>
    simp only [peelColIter, peelCol_colLen, ih]
    congr 1; omega

theorem peelColIter_rowLen (μ : YoungDiagram) (k i : ℕ) :
    (peelColIter μ k).rowLen i = μ.rowLen i - k := by
  induction k with
  | zero => simp [peelColIter]
  | succ k ih =>
    simp only [peelColIter, peelCol_rowLen, ih]
    omega

theorem peelRowIter_rowLen (μ : YoungDiagram) (k i : ℕ) :
    (peelRowIter μ k).rowLen i = μ.rowLen (i + k) := by
  induction k generalizing i with
  | zero => simp [peelRowIter]
  | succ k ih =>
    simp only [peelRowIter, peelRow_rowLen, ih]
    congr 1; omega

theorem peelRowIter_colLen (μ : YoungDiagram) (k j : ℕ) :
    (peelRowIter μ k).colLen j = μ.colLen j - k := by
  induction k with
  | zero => simp [peelRowIter]
  | succ k ih =>
    simp only [peelRowIter, peelRow_colLen, ih]
    omega

/-- Intermediate diagram at step `k ≤ 2 * h` of the `2h`-peeling:
first `h` columns (`k ≤ h`), then `h` rows (`h < k ≤ 2 * h`). -/
def peelDiag (μ : YoungDiagram) (h k : ℕ) : YoungDiagram :=
  if k ≤ h then peelColIter μ k else peelRowIter (peelColIter μ h) (k - h)

theorem peelDiag_zero (μ : YoungDiagram) (h : ℕ) : peelDiag μ h 0 = μ := by
  simp [peelDiag, peelColIter]

theorem peelDiag_succ_odd (μ : YoungDiagram) {h k : ℕ} (hk : k < h) :
    peelDiag μ h (k + 1) = peelCol (peelDiag μ h k) := by
  simp [peelDiag, show k + 1 ≤ h by omega, show k ≤ h by omega, peelColIter]

theorem peelDiag_succ_even (μ : YoungDiagram) {h k : ℕ} (hk : h ≤ k) :
    peelDiag μ h (k + 1) = peelRow (peelDiag μ h k) := by
  by_cases heq : k = h
  · subst heq
    simp [peelDiag, peelRowIter]
  · have h1 : ¬ k ≤ h := by omega
    have h2 : ¬ k + 1 ≤ h := by omega
    have hsub : k + 1 - h = (k - h) + 1 := by omega
    simp [peelDiag, h1, h2, hsub, peelRowIter]

theorem peelDiag_step_le (μ : YoungDiagram) (h k : ℕ) :
    peelDiag μ h (k + 1) ≤ peelDiag μ h k := by
  by_cases hk : k < h
  · rw [peelDiag_succ_odd μ hk]; exact peelCol_le _
  · rw [peelDiag_succ_even μ (not_lt.mp hk)]; exact peelRow_le _

theorem peelDiag_step_vert (μ : YoungDiagram) {h k : ℕ} (hk : k < h) :
    IsVertStrip (peelDiag μ h (k + 1)) (peelDiag μ h k) := by
  rw [peelDiag_succ_odd μ hk]; exact peelCol_isVertStrip _

theorem peelDiag_step_horiz (μ : YoungDiagram) {h k : ℕ} (hk : h ≤ k) :
    IsHorizStrip (peelDiag μ h (k + 1)) (peelDiag μ h k) := by
  rw [peelDiag_succ_even μ hk]; exact peelRow_isHorizStrip _

/-- Population removed at step `l : Fin (2 * h)`. -/
def peelPop (μ : YoungDiagram) (h : ℕ) (l : Fin (2 * h)) : ℕ :=
  if l.val < h then height (peelDiag μ h l.val) else width (peelDiag μ h l.val)

theorem peelPop_odd (μ : YoungDiagram) (h : ℕ) (l : Fin (2 * h)) (hl : l.val < h) :
    peelPop μ h l = μ.colLen l.val := by
  simp [peelPop, hl, peelDiag, show l.val ≤ h by omega, height, peelColIter_colLen]

theorem peelPop_even (μ : YoungDiagram) (h : ℕ) (l : Fin (2 * h)) (hl : h ≤ l.val) :
    peelPop μ h l = μ.rowLen (l.val - h) - h := by
  have hnot : ¬ l.val < h := not_lt.mpr hl
  simp only [peelPop, ite_eq_right hnot, width]
  by_cases heq : l.val = h
  · simp [peelDiag, heq, peelColIter_rowLen]
  · simp [peelDiag, show ¬ l.val ≤ h by omega, peelRowIter_rowLen, peelColIter_rowLen]

theorem peelDiag_step_card (μ : YoungDiagram) (h : ℕ) (l : Fin (2 * h)) :
    (peelDiag μ h (l.val + 1)).cells.card + peelPop μ h l = (peelDiag μ h l.val).cells.card := by
  by_cases hl : l.val < h
  · rw [peelDiag_succ_odd μ hl, peelPop, ite_eq_left hl]
    exact peelCol_card _
  · rw [peelDiag_succ_even μ (not_lt.mp hl), peelPop, ite_eq_right hl]
    exact peelRow_card _

/-- Exact step-wise content-sum shift from `peelCol_contentSum` and `peelRow_contentSum`. -/
theorem peelDiag_step_contentSum (μ : YoungDiagram) (h : ℕ) (l : Fin (2 * h)) :
    contentSum (peelDiag μ h l.val) - contentSum (peelDiag μ h (l.val + 1)) =
      if l.val < h then
        ((peelDiag μ h (l.val + 1)).cells.card : ℤ) - ((peelPop μ h l).choose 2 : ℤ)
      else
        ((peelPop μ h l).choose 2 : ℤ) - ((peelDiag μ h (l.val + 1)).cells.card : ℤ) := by
  by_cases hl : l.val < h
  · rw [ite_eq_left hl, peelDiag_succ_odd μ hl, peelPop, ite_eq_left hl, peelCol_contentSum]
    ring
  · rw [ite_eq_right hl, peelDiag_succ_even μ (not_lt.mp hl), peelPop, ite_eq_right hl, peelRow_contentSum]
    ring

theorem peelDiag_card_add_sum (μ : YoungDiagram) (h : ℕ) (k : ℕ) (hk : k ≤ 2 * h) :
    (peelDiag μ h k).cells.card + ∑ l : Fin k, peelPop μ h ⟨l.val, by omega⟩ = μ.cells.card := by
  induction k with
  | zero => simp [peelDiag_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc, add_comm (peelDiag μ h (k + 1)).cells.card,
      add_assoc]
    have hstep := peelDiag_step_card μ h ⟨k, by omega⟩
    dsimp only at hstep
    rw [add_comm (peelPop μ h ⟨k, by omega⟩), hstep]
    exact ih (by omega)

/-- Residual height bound: `height (peelDiag μ h (2*h)) ≤ μ.cells.card / (h + 1)`. -/
theorem peelRes_height_le (μ : YoungDiagram) (h : ℕ) :
    height (peelDiag μ h (2 * h)) ≤ μ.cells.card / (h + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos h)]
  have h1 : height (peelDiag μ h (2 * h)) ≤ μ.colLen h := by
    by_cases h0 : h = 0
    · subst h0; simp [peelDiag_zero, height]
    · simp only [peelDiag, show ¬ 2 * h ≤ h by omega, ite_false, height, peelRowIter_colLen,
        peelColIter_colLen, zero_add]
      omega
  have h2 : (h + 1) * μ.colLen h ≤ μ.cells.card := by
    have hsum := cells_card_eq_sum_colLen μ (M := max (width μ) (h + 1)) (le_max_left _ _)
    rw [hsum]
    calc
      (h + 1) * μ.colLen h = ∑ _j ∈ Finset.range (h + 1), μ.colLen h := by simp
      _ ≤ ∑ j ∈ Finset.range (h + 1), μ.colLen j :=
        Finset.sum_le_sum fun j hj => μ.colLen_anti (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ ≤ ∑ j ∈ Finset.range (max (width μ) (h + 1)), μ.colLen j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _)) (fun _ _ _ => Nat.zero_le _)
  calc
    height (peelDiag μ h (2 * h)) * (h + 1) = (h + 1) * height (peelDiag μ h (2 * h)) := mul_comm _ _
    _ ≤ (h + 1) * μ.colLen h := Nat.mul_le_mul_left _ h1
    _ ≤ μ.cells.card := h2

/-- Residual width bound: `width (peelDiag μ h (2*h)) ≤ μ.cells.card / (h + 1)`. -/
theorem peelRes_width_le (μ : YoungDiagram) (h : ℕ) :
    width (peelDiag μ h (2 * h)) ≤ μ.cells.card / (h + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos h)]
  have h1 : width (peelDiag μ h (2 * h)) ≤ μ.rowLen h := by
    by_cases h0 : h = 0
    · subst h0; simp [peelDiag_zero, width]
    · simp only [peelDiag, show ¬ 2 * h ≤ h by omega, ite_false, width, peelRowIter_rowLen,
        peelColIter_rowLen, zero_add, show 2 * h - h = h by omega]
      omega
  have h2 : (h + 1) * μ.rowLen h ≤ μ.cells.card := by
    have hsum := cells_card_eq_sum_rowLen μ (M := max (height μ) (h + 1)) (le_max_left _ _)
    rw [hsum]
    calc
      (h + 1) * μ.rowLen h = ∑ _i ∈ Finset.range (h + 1), μ.rowLen h := by simp
      _ ≤ ∑ i ∈ Finset.range (h + 1), μ.rowLen i :=
        Finset.sum_le_sum fun i hi => μ.rowLen_anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ ≤ ∑ i ∈ Finset.range (max (height μ) (h + 1)), μ.rowLen i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _)) (fun _ _ _ => Nat.zero_le _)
  calc
    width (peelDiag μ h (2 * h)) * (h + 1) = (h + 1) * width (peelDiag μ h (2 * h)) := mul_comm _ _
    _ ≤ (h + 1) * μ.rowLen h := Nat.mul_le_mul_left _ h1
    _ ≤ μ.cells.card := h2

end Peeling

/-! ## Section 3: One-Step Frobenius Reciprocity Isometry -/

section OneStepPeel

/-- For a vertical (`isOdd = true`) or horizontal (`isOdd = false`) strip `ν ≤ μ`,
the explicit nonzero Pieri vector `vAlt` / `vTriv` on `SkewSYT ν μ` transforms under every
`embedRight hrm π` by `(if isOdd then Perm.sign π else 1)`! -/
theorem yMatN_embedRight_pieri {N r m : ℕ} (hrm : r + m = N) {ν : YDiag r} {μ : YDiag N}
    (hνμ : ν.1 ≤ μ.1) (isOdd : Bool)
    (hstrip : if isOdd then IsVertStrip ν.1 μ.1 else IsHorizStrip ν.1 μ.1) :
    ∃ v : SkewSYT ν.1 μ.1 → ℂ,
      (∑ S : SkewSYT ν.1 μ.1, Complex.normSq (v S) = 1) ∧
      ∀ (π : Perm (Fin m)) (T₀ : SYT ν.1) (S : SkewSYT ν.1 μ.1),
        ∑ S' : SkewSYT ν.1 μ.1,
          yMatN μ (embedRight hrm π) (glue hνμ T₀ S) (glue hνμ T₀ S') * v S' =
          (if isOdd then ((Perm.sign π : ℤ) : ℂ) else 1) * v S := by
  let vRaw : SkewSYT ν.1 μ.1 → ℂ := if isOdd then vAlt else vTriv
  have hne : ∃ S : SkewSYT ν.1 μ.1, vRaw S ≠ 0 := by
    refine ⟨SkewSYT.rowMajor ν.1 μ.1, ?_⟩
    cases isOdd
    · exact vTriv_ne_zero _
    · exact vAlt_ne_zero _
  have hnorm_pos : 0 < ∑ S : SkewSYT ν.1 μ.1, Complex.normSq (vRaw S) := by
    obtain ⟨S₀, hS₀⟩ := hne
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hS₀)
      (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ S₀))
  let c : ℝ := (Real.sqrt (∑ S : SkewSYT ν.1 μ.1, Complex.normSq (vRaw S)))⁻¹
  let v : SkewSYT ν.1 μ.1 → ℂ := fun S => (c : ℂ) * vRaw S
  have hv_norm : ∑ S : SkewSYT ν.1 μ.1, Complex.normSq (v S) = 1 := by
    simp only [v, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, c]
    have hsq : (Real.sqrt (∑ S, Complex.normSq (vRaw S)))⁻¹ *
        (Real.sqrt (∑ S, Complex.normSq (vRaw S)))⁻¹ =
        (∑ S, Complex.normSq (vRaw S))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hnorm_pos.le]
    rw [hsq, inv_mul_cancel₀ hnorm_pos.ne']
  have hskew_diff : (μ.1.cells \ ν.1.cells).card = m := by
    have hsub : ν.1.cells ⊆ μ.1.cells := fun x hx =>
      (YoungDiagram.mem_cells _).mpr (hνμ ((YoungDiagram.mem_cells _).mp hx))
    rw [Finset.card_sdiff_of_subset hsub, μ.2, ν.2]; omega
  -- First prove the action on `adjSwap i hi` using `yMatN_embedRight_adjSwap_glue` + `skewAdjMat_vAlt`/`vTriv`!
  have hadj : ∀ (i : ℕ) (hi : i + 1 < m) (T₀ : SYT ν.1) (S : SkewSYT ν.1 μ.1),
      ∑ S' : SkewSYT ν.1 μ.1,
        yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S') * v S' =
        (if isOdd then (-1 : ℂ) else 1) * v S := by
    intro i hi T₀ S
    have hi' : i + 1 < (μ.1.cells \ ν.1.cells).card := by omega
    have hpt : ∀ S' : SkewSYT ν.1 μ.1,
        yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S') =
        skewAdjMat i hi' S S' := fun S' =>
      yMatN_embedRight_adjSwap_glue hrm μ ν hνμ i hi T₀ S S'
    simp_rw [hpt, v, ← mul_assoc]
    have hpull : ∑ S' : SkewSYT ν.1 μ.1, skewAdjMat i hi' S S' * (c : ℂ) * vRaw S' =
        (c : ℂ) * (skewAdjMat i hi' *ᵥ vRaw) S := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S' _ => by ring
    rw [hpull]
    cases isOdd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstrip ⊢
      have heig : skewAdjMat i hi' *ᵥ vRaw = vRaw := skewAdjMat_vTriv hstrip i hi'
      rw [heig]; ring
    · simp only [↓reduceIte] at hstrip ⊢
      have heig : skewAdjMat i hi' *ᵥ vRaw = -vRaw := skewAdjMat_vAlt hstrip i hi'
      rw [heig, Pi.neg_apply]; ring
  -- Also note `yMatN μ (embedRight hrm π)` preserves the `T₀` block (zero between distinct `T₀ ≠ T₀'`)!
  have hblock_zero : ∀ (π : Perm (Fin m)) (T₀ T₁ : SYT ν.1) (S S' : SkewSYT ν.1 μ.1),
      T₀ ≠ T₁ → yMatN μ (embedRight hrm π) (glue hνμ T₀ S) (glue hνμ T₁ S') = 0 := by
    intro π
    refine perm_induction_adjSwap
      (P := fun π => ∀ (T₀ T₁ : SYT ν.1) (S S' : SkewSYT ν.1 μ.1),
        T₀ ≠ T₁ → yMatN μ (embedRight hrm π) (glue hνμ T₀ S) (glue hνμ T₁ S') = 0) ?_ ?_ π
    · intro T₀ T₁ S S' hne
      have h1 : embedRight hrm (1 : Perm (Fin m)) = 1 := by
        ext k; unfold embedRight; by_cases h : k.val < r <;> simp [h]; omega
      rw [h1, yMatN_one, Matrix.one_apply_ne]
      intro heq
      apply hne
      apply SYT.ext; apply Equiv.ext; intro k
      have hk := k.isLt; rw [ν.2] at hk
      have hpos := congrArg (fun T : SYT μ.1 => T.pos ⟨k.val, by rw [μ.2]; omega⟩) heq
      rw [glue_pos_lt hνμ T₀ S _ (by rw [ν.2]; exact hk),
        glue_pos_lt hνμ T₁ S' _ (by rw [ν.2]; exact hk)] at hpos
      exact Subtype.ext (by simpa [SYT.pos] using hpos)
    · intro i hi ρ ih T₀ T₁ S S' hne
      rw [embedRight_mul, yMatN_mul, Matrix.mul_apply]
      -- Reindex sum over `U : SYT μ.1` via `branchEquiv (by omega : r ≤ N) μ`!
      refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ)
        (fun U => yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) U *
          yMatN μ (embedRight hrm ρ) U (glue hνμ T₁ S'))
        (fun p => yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue p.1.2 p.2.1 p.2.2) *
          yMatN μ (embedRight hrm ρ) (glue p.1.2 p.2.1 p.2.2) (glue hνμ T₁ S'))
        fun U => by simp [branchEquiv]).trans ?_
      refine Finset.sum_eq_zero fun ⟨⟨ν', hν'⟩, U₀, S''⟩ _ => ?_
      by_cases hνeq : ν' = ν
      · subst hνeq
        by_cases hU : U₀ = T₀
        · subst hU; rw [ih T₀ T₁ S'' S' hne, mul_zero]
        · -- `yMatN μ (embedRight hrm (adjSwap i hi))` only swaps indices `r + i, r + i + 1 ≥ r`,
          -- so it NEVER changes the first `r` positions (`T₀ ≠ U₀` gives 0)!
          have hiμ : r + i + 1 < μ.1.cells.card := by rw [μ.2]; omega
          have hmat : yMatN μ (embedRight hrm (adjSwap i hi)) = adjMat μ.1 (r + i) hiμ := by
            rw [embedRight_adjSwap]; unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 (r + i) hiμ
          rw [hmat]
          have hne_glue : glue hνμ T₀ S ≠ glue hν' U₀ S'' := by
            intro heq; apply hU
            apply SYT.ext; apply Equiv.ext; intro k
            have hk := k.isLt; rw [ν.2] at hk
            have hpos := congrArg (fun T : SYT μ.1 => T.pos ⟨k.val, by rw [μ.2]; omega⟩) heq
            rw [glue_pos_lt hνμ T₀ S _ (by rw [ν.2]; exact hk),
              glue_pos_lt hν' U₀ S'' _ (by rw [ν.2]; exact hk)] at hpos
            exact Subtype.ext (by simpa [SYT.pos] using hpos.symm)
          have hnot_sw : (glue hν' U₀ S'').toEquiv ≠ (adjSwap (r + i) hiμ).trans (glue hνμ T₀ S).toEquiv := by
            intro heq; apply hU
            apply SYT.ext; apply Equiv.ext; intro k
            have hk := k.isLt; rw [ν.2] at hk
            have hlt : k.val < μ.1.cells.card := by rw [μ.2]; omega
            have h1 := congrArg (fun e : Fin μ.1.cells.card ≃ ↥μ.1.cells => (e ⟨k.val, hlt⟩).1) heq
            have hfix_sw : adjSwap (r + i) hiμ ⟨k.val, hlt⟩ = ⟨k.val, hlt⟩ := by
              unfold adjSwap
              exact Equiv.swap_apply_of_ne_of_ne
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
            simp only [Equiv.trans_apply, hfix_sw] at h1
            change (glue hν' U₀ S'').pos ⟨k.val, hlt⟩ = (glue hνμ T₀ S).pos ⟨k.val, hlt⟩ at h1
            rw [glue_pos_lt hν' U₀ S'' _ (by rw [ν.2]; exact hk),
              glue_pos_lt hνμ T₀ S _ (by rw [ν.2]; exact hk)] at h1
            exact Subtype.ext (by simpa [SYT.pos] using h1)
          rw [adjMat_apply_other _ _ _ _ _ hne_glue.symm hnot_sw, zero_mul]
      · -- Different inner shape `ν' ≠ ν` also differs on the first `r` positions, so `adjMat (r+i)` is 0!
        have hiμ : r + i + 1 < μ.1.cells.card := by rw [μ.2]; omega
        have hmat : yMatN μ (embedRight hrm (adjSwap i hi)) = adjMat μ.1 (r + i) hiμ := by
          rw [embedRight_adjSwap]; unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 (r + i) hiμ
        rw [hmat]
        have hne_glue : glue hνμ T₀ S ≠ glue hν' U₀ S'' := by
          intro heq; apply hνeq; apply Subtype.ext; apply YoungDiagram.ext; ext x
          have hmem : ∀ (γ : YDiag r) (hγ : γ.1 ≤ μ.1) (U : SYT γ.1) (Z : SkewSYT γ.1 μ.1),
              x ∈ γ.1 ↔ ∃ k : Fin r, (glue hγ U Z).pos ⟨k.val, by rw [μ.2]; omega⟩ = x := by
            intro γ hγ U Z; constructor
            · intro hx
              let k := U.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩
              refine ⟨⟨k.val, by rw [← γ.2]; exact k.isLt⟩, ?_⟩
              rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact (by rw [← γ.2]; exact k.isLt))]
              dsimp only [SYT.pos, k]; simp
            · rintro ⟨k, rfl⟩
              rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact k.isLt)]
              exact U.pos_mem _
          rw [hmem ν' hν' U₀ S'', hmem ν hνμ T₀ S, heq]
        have hnot_sw : (glue hν' U₀ S'').toEquiv ≠ (adjSwap (r + i) hiμ).trans (glue hνμ T₀ S).toEquiv := by
          intro heq; apply hνeq; apply Subtype.ext; apply YoungDiagram.ext; ext x
          have hmem : ∀ (γ : YDiag r) (hγ : γ.1 ≤ μ.1) (U : SYT γ.1) (Z : SkewSYT γ.1 μ.1),
              x ∈ γ.1 ↔ ∃ k : Fin r, (glue hγ U Z).pos ⟨k.val, by rw [μ.2]; omega⟩ = x := by
            intro γ hγ U Z; constructor
            · intro hx
              let k := U.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩
              refine ⟨⟨k.val, by rw [← γ.2]; exact k.isLt⟩, ?_⟩
              rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact (by rw [← γ.2]; exact k.isLt))]
              dsimp only [SYT.pos, k]; simp
            · rintro ⟨k, rfl⟩
              rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact k.isLt)]
              exact U.pos_mem _
          rw [hmem ν' hν' U₀ S'', hmem ν hνμ T₀ S]
          refine exists_congr fun k => ?_
          have hlt : k.val < μ.1.cells.card := by rw [μ.2]; omega
          have h1 := congrArg (fun e : Fin μ.1.cells.card ≃ ↥μ.1.cells => (e ⟨k.val, hlt⟩).1) heq
          have hfix_sw : adjSwap (r + i) hiμ ⟨k.val, hlt⟩ = ⟨k.val, hlt⟩ := by
            unfold adjSwap
            exact Equiv.swap_apply_of_ne_of_ne
              (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
              (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
          simp only [Equiv.trans_apply, hfix_sw] at h1
          exact eq_iff_eq_cancel_right.mpr (by rw [SYT.pos, SYT.pos, h1])
        rw [adjMat_apply_other _ _ _ _ _ hne_glue.symm hnot_sw, zero_mul]
  -- Also note `yMatN μ (embedRight hrm (adjSwap i hi))` is zero between different inner shapes `ν' ≠ ν`!
  -- Now prove full `π : Perm (Fin m)` by `perm_induction_adjSwap`!
  refine ⟨v, hv_norm, fun π => ?_⟩
  refine perm_induction_adjSwap
    (P := fun π => ∀ (T₀ : SYT ν.1) (S : SkewSYT ν.1 μ.1),
      ∑ S' : SkewSYT ν.1 μ.1,
        yMatN μ (embedRight hrm π) (glue hνμ T₀ S) (glue hνμ T₀ S') * v S' =
        (if isOdd then ((Perm.sign π : ℤ) : ℂ) else 1) * v S) ?_ ?_ π
  · intro T₀ S
    have h1 : embedRight hrm (1 : Perm (Fin m)) = 1 := by
      ext k; unfold embedRight; by_cases h : k.val < r <;> simp [h]; omega
    rw [h1, yMatN_one, map_one]
    rw [Finset.sum_eq_single S]
    · simp [Matrix.one_apply]
    · intro S' _ hne
      rw [Matrix.one_apply_ne]
      · simp
      · intro heq; apply hne
        have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
        exact eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · intro i hi ρ ih T₀ S
    rw [embedRight_mul, yMatN_mul]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    -- Reindex the `U : SYT μ.1` sum via `branchEquiv`!
    refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ)
      (fun U => ∑ S', yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) U *
        yMatN μ (embedRight hrm ρ) U (glue hνμ T₀ S') * v S')
      (fun p => ∑ S', yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue p.1.2 p.2.1 p.2.2) *
        yMatN μ (embedRight hrm ρ) (glue p.1.2 p.2.1 p.2.2) (glue hνμ T₀ S') * v S')
      fun U => by simp [branchEquiv]).trans ?_
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (⟨ν, hνμ⟩ : { γ : YDiag r // γ.1 ≤ μ.1 })]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single T₀]
      · have hinner : ∀ S'' : SkewSYT ν.1 μ.1,
            ∑ S' : SkewSYT ν.1 μ.1,
              yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S'') *
              yMatN μ (embedRight hrm ρ) (glue hνμ T₀ S'') (glue hνμ T₀ S') * v S' =
            yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S'') *
              ((if isOdd then ((Perm.sign ρ : ℤ) : ℂ) else 1) * v S'') := fun S'' => by
          simp_rw [mul_assoc, ← Finset.mul_sum, ih T₀ S'']
        simp_rw [hinner]
        have hpull : ∑ S'' : SkewSYT ν.1 μ.1,
            yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S'') *
              ((if isOdd then ((Perm.sign ρ : ℤ) : ℂ) else 1) * v S'') =
            (if isOdd then ((Perm.sign ρ : ℤ) : ℂ) else 1) *
              ∑ S'' : SkewSYT ν.1 μ.1,
                yMatN μ (embedRight hrm (adjSwap i hi)) (glue hνμ T₀ S) (glue hνμ T₀ S'') * v S'' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, hadj i hi T₀ S, map_mul]
        have hsgn : Perm.sign (adjSwap i hi) = -1 := by
          unfold adjSwap
          exact Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        cases isOdd <;> simp [hsgn]; ring
      · intro U₀ _ hUne
        refine Finset.sum_eq_zero fun S'' _ => Finset.sum_eq_zero fun S' _ => ?_
        rw [hblock_zero ρ U₀ T₀ S'' S' hUne, mul_zero, zero_mul]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    · rintro ⟨ν', hν'⟩ _ hne
      refine Finset.sum_eq_zero fun ⟨U₀, S''⟩ _ => Finset.sum_eq_zero fun S' _ => ?_
      have hνne : ν' ≠ ν := fun e => hne (Subtype.ext e)
      have hiμ : r + i + 1 < μ.1.cells.card := by rw [μ.2]; omega
      have hmat : yMatN μ (embedRight hrm (adjSwap i hi)) = adjMat μ.1 (r + i) hiμ := by
        rw [embedRight_adjSwap]; unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 (r + i) hiμ
      rw [hmat]
      have hne_glue : glue hνμ T₀ S ≠ glue hν' U₀ S'' := by
        intro heq; apply hνne; apply Subtype.ext; apply YoungDiagram.ext; ext x
        have hmem : ∀ (γ : YDiag r) (hγ : γ.1 ≤ μ.1) (U : SYT γ.1) (Z : SkewSYT γ.1 μ.1),
            x ∈ γ.1 ↔ ∃ k : Fin r, (glue hγ U Z).pos ⟨k.val, by rw [μ.2]; omega⟩ = x := by
          intro γ hγ U Z; constructor
          · intro hx
            let k := U.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩
            refine ⟨⟨k.val, by rw [← γ.2]; exact k.isLt⟩, ?_⟩
            rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact (by rw [← γ.2]; exact k.isLt))]
            dsimp only [SYT.pos, k]; simp
          · rintro ⟨k, rfl⟩
            rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact k.isLt)]
            exact U.pos_mem _
        rw [hmem ν' hν' U₀ S'', hmem ν hνμ T₀ S, heq]
      have hnot_sw : (glue hν' U₀ S'').toEquiv ≠ (adjSwap (r + i) hiμ).trans (glue hνμ T₀ S).toEquiv := by
        intro heq; apply hνne; apply Subtype.ext; apply YoungDiagram.ext; ext x
        have hmem : ∀ (γ : YDiag r) (hγ : γ.1 ≤ μ.1) (U : SYT γ.1) (Z : SkewSYT γ.1 μ.1),
            x ∈ γ.1 ↔ ∃ k : Fin r, (glue hγ U Z).pos ⟨k.val, by rw [μ.2]; omega⟩ = x := by
          intro γ hγ U Z; constructor
          · intro hx
            let k := U.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩
            refine ⟨⟨k.val, by rw [← γ.2]; exact k.isLt⟩, ?_⟩
            rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact (by rw [← γ.2]; exact k.isLt))]
            dsimp only [SYT.pos, k]; simp
          · rintro ⟨k, rfl⟩
            rw [glue_pos_lt hγ U Z _ (by rw [γ.2]; exact k.isLt)]
            exact U.pos_mem _
        rw [hmem ν' hν' U₀ S'', hmem ν hνμ T₀ S]
        refine exists_congr fun k => ?_
        have hlt : k.val < μ.1.cells.card := by rw [μ.2]; omega
        have h1 := congrArg (fun e : Fin μ.1.cells.card ≃ ↥μ.1.cells => (e ⟨k.val, hlt⟩).1) heq
        have hfix_sw : adjSwap (r + i) hiμ ⟨k.val, hlt⟩ = ⟨k.val, hlt⟩ := by
          unfold adjSwap
          exact Equiv.swap_apply_of_ne_of_ne
            (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
            (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        simp only [Equiv.trans_apply, hfix_sw] at h1
        exact eq_iff_eq_cancel_right.mpr (by rw [SYT.pos, SYT.pos, h1])
      rw [adjMat_apply_other _ _ _ _ _ hne_glue.symm hnot_sw, zero_mul, zero_mul]
    · intro hn; exact (hn (Finset.mem_univ _)).elim

/-- Exact `S_N`-equivariant one-step Frobenius reciprocity isometry from `SYT μ` into the
induced space `{A : Finset (Fin N) // A.card = m} × SYT ν`! -/
theorem exists_peelStepEmbed {N r m : ℕ} (hrm : r + m = N) {ν : YDiag r} {μ : YDiag N}
    (hνμ : ν.1 ≤ μ.1) (isOdd : Bool)
    (hstrip : if isOdd then IsVertStrip ν.1 μ.1 else IsHorizStrip ν.1 μ.1) :
    ∃ Φ : (SYT μ.1 → ℂ) →ₗ[ℂ] (({A : Finset (Fin N) // A.card = m} × SYT ν.1) → ℂ),
      (∀ u v : SYT μ.1 → ℂ,
        ∑ p : {A : Finset (Fin N) // A.card = m} × SYT ν.1, conj (Φ u p) * Φ v p =
        ∑ T : SYT μ.1, conj (u T) * v T) ∧
      ∀ (σ : Perm (Fin N)) (v : SYT μ.1 → ℂ) (A : {A : Finset (Fin N) // A.card = m}) (T₀ : SYT ν.1),
        Φ (yMatN μ σ *ᵥ v) (A, T₀) =
          (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
            ∑ U₀ : SYT ν.1,
              yMatN ν ((finCongr (by have := Finset.card_compl A.1; rw [Fintype.card_fin, A.2] at this; omega : A.1ᶜ.card = r)).permCongr (inducedPerm A.1ᶜ σ)) T₀ U₀ *
              Φ v (⟨preimageSet σ A.1, (card_preimageSet σ A.1).trans A.2⟩, U₀) := by
  obtain ⟨vP, hvP_norm, hvP_act⟩ := yMatN_embedRight_pieri hrm hνμ isOdd hstrip
  -- Raw Frobenius map: `Ψ v (A, T₀) = ∑ S, conj (vP S) * (yMatN μ (splitPerm hrm A.1 A.2)⁻¹ *ᵥ v) (glue hνμ T₀ S)`.
  let Ψ : (SYT μ.1 → ℂ) →ₗ[ℂ] (({A : Finset (Fin N) // A.card = m} × SYT ν.1) → ℂ) :=
    { toFun := fun v p =>
        ∑ S : SkewSYT ν.1 μ.1,
          conj (vP S) * (yMatN μ (splitPerm hrm p.1.1 p.1.2)⁻¹ *ᵥ v) (glue hνμ p.2 S)
      map_add' := fun u v => by
        funext p; simp only [Pi.add_apply, Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext p; simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  -- Step 1: Exact `S_N`-equivariance of `Ψ` using `splitPerm_intertwine`!
  have hΨ_equiv : ∀ (σ : Perm (Fin N)) (v : SYT μ.1 → ℂ) (A : {A : Finset (Fin N) // A.card = m}) (T₀ : SYT ν.1),
      Ψ (yMatN μ σ *ᵥ v) (A, T₀) =
        (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
          ∑ U₀ : SYT ν.1,
            yMatN ν ((finCongr (by have := Finset.card_compl A.1; rw [Fintype.card_fin, A.2] at this; omega : A.1ᶜ.card = r)).permCongr (inducedPerm A.1ᶜ σ)) T₀ U₀ *
            Ψ v (⟨preimageSet σ A.1, (card_preimageSet σ A.1).trans A.2⟩, U₀) := by
    intro σ v A T₀
    have hAc : A.1ᶜ.card = r := by have := Finset.card_compl A.1; rw [Fintype.card_fin, A.2] at this; omega
    let A' : {A : Finset (Fin N) // A.card = m} := ⟨preimageSet σ A.1, (card_preimageSet σ A.1).trans A.2⟩
    let πL : Perm (Fin r) := (finCongr hAc).permCongr (inducedPerm A.1ᶜ σ)
    let πR : Perm (Fin m) := (finCongr A.2).permCongr (inducedPerm A.1 σ)
    have hperm : (splitPerm hrm A.1 A.2)⁻¹ * σ =
        embedLeft (by omega : r ≤ N) πL * embedRight hrm πR * (splitPerm hrm A'.1 A'.2)⁻¹ := by
      have h := splitPerm_intertwine hrm A.1 A.2 σ
      calc
        (splitPerm hrm A.1 A.2)⁻¹ * σ =
            ((splitPerm hrm A.1 A.2)⁻¹ * σ * splitPerm hrm A'.1 A'.2) * (splitPerm hrm A'.1 A'.2)⁻¹ := by group
        _ = embedLeft (by omega : r ≤ N) πL * embedRight hrm πR * (splitPerm hrm A'.1 A'.2)⁻¹ := by rw [h]
    let w : SYT μ.1 → ℂ := yMatN μ (splitPerm hrm A'.1 A'.2)⁻¹ *ᵥ v
    have hvec : yMatN μ (splitPerm hrm A.1 A.2)⁻¹ *ᵥ (yMatN μ σ *ᵥ v) =
        yMatN μ (embedLeft (by omega : r ≤ N) πL) *ᵥ (yMatN μ (embedRight hrm πR) *ᵥ w) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, ← yMatN_mul, hperm, yMatN_mul, yMatN_mul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change ∑ S : SkewSYT ν.1 μ.1, conj (vP S) *
        (yMatN μ (splitPerm hrm A.1 A.2)⁻¹ *ᵥ (yMatN μ σ *ᵥ v)) (glue hνμ T₀ S) = _
    rw [hvec]
    -- Expand `yMatN μ (embedLeft πL)` via `yMatN_embedLeft_glue`!
    have hL : ∀ S : SkewSYT ν.1 μ.1,
        (yMatN μ (embedLeft (by omega : r ≤ N) πL) *ᵥ (yMatN μ (embedRight hrm πR) *ᵥ w)) (glue hνμ T₀ S) =
        ∑ U₀ : SYT ν.1, yMatN ν πL T₀ U₀ * (yMatN μ (embedRight hrm πR) *ᵥ w) (glue hνμ U₀ S) := by
      intro S
      rw [Matrix.mulVec, dotProduct]
      refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ)
        (fun U => yMatN μ (embedLeft (by omega : r ≤ N) πL) (glue hνμ T₀ S) U *
          (yMatN μ (embedRight hrm πR) *ᵥ w) U)
        (fun p => yMatN μ (embedLeft (by omega : r ≤ N) πL) (glue hνμ T₀ S) (glue p.1.2 p.2.1 p.2.2) *
          (yMatN μ (embedRight hrm πR) *ᵥ w) (glue p.1.2 p.2.1 p.2.2))
        fun U => by simp [branchEquiv]).trans ?_
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (⟨ν, hνμ⟩ : { γ : YDiag r // γ.1 ≤ μ.1 })]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun U₀ _ => ?_
        rw [Finset.sum_eq_single S]
        · rw [yMatN_embedLeft_glue (by omega : r ≤ N) μ πL ν ν hνμ hνμ T₀ U₀ S S]
          simp
        · intro S' _ hne
          rw [yMatN_embedLeft_glue (by omega : r ≤ N) μ πL ν ν hνμ hνμ T₀ U₀ S S']
          simp [Ne.symm hne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · rintro ⟨ν', hν'⟩ _ hne
        refine Finset.sum_eq_zero fun ⟨U₀, S'⟩ _ => ?_
        have hνne : ν ≠ ν' := fun e => hne (Subtype.ext e.symm)
        rw [yMatN_embedLeft_glue (by omega : r ≤ N) μ πL ν ν' hνμ hν' T₀ U₀ S S']
        simp [hνne]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    simp_rw [hL, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Now use unitarity of `yMatN μ (embedRight hrm πR)` + `hvP_act πR⁻¹` on each `U₀`!
    have hR : ∀ U₀ : SYT ν.1,
        ∑ S : SkewSYT ν.1 μ.1, conj (vP S) * (yMatN ν πL T₀ U₀ *
          (yMatN μ (embedRight hrm πR) *ᵥ w) (glue hνμ U₀ S)) =
        (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
          (yMatN ν πL T₀ U₀ * ∑ S' : SkewSYT ν.1 μ.1, conj (vP S') * w (glue hνμ U₀ S')) := by
      intro U₀
      -- Move `yMatN ν πL T₀ U₀` outside and swap `yMatN μ (embedRight hrm πR)` to `conj (vP S)`!
      have hact : ∑ S : SkewSYT ν.1 μ.1, conj (vP S) * (yMatN μ (embedRight hrm πR) *ᵥ w) (glue hνμ U₀ S) =
          (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
            ∑ S' : SkewSYT ν.1 μ.1, conj (vP S') * w (glue hνμ U₀ S') := by
        -- Write `(yMatN μ (embedRight hrm πR) *ᵥ w) (glue U₀ S) = ∑ U, yMatN μ (embedRight πR) (glue U₀ S) U * w U`.
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        -- For `U` not of the form `glue hνμ U₀ S'`, we use `yMatN_inv` + `hvP_act πR⁻¹`!
        have hstep : ∀ U : SYT μ.1,
            ∑ S : SkewSYT ν.1 μ.1, conj (vP S) * (yMatN μ (embedRight hrm πR) (glue hνμ U₀ S) U * w U) =
            conj (∑ S : SkewSYT ν.1 μ.1, yMatN μ (embedRight hrm πR⁻¹) U (glue hνμ U₀ S) * vP S) * w U := by
          intro U
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hinvR : embedRight hrm πR⁻¹ = (embedRight hrm πR)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← embedRight_mul, inv_mul_cancel]
            ext k; unfold embedRight; by_cases h : k.val < r <;> simp [h]; omega
          rw [hinvR, yMatN_inv, Matrix.conjTranspose_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]
          ring
        simp_rw [hstep]
        -- Now reindex `U` via `branchEquiv` and note `U` outside `(ν, U₀)` gives 0 by `yMatN_unitary` + `hvP_act`!
        have hzero_out : ∀ (U : SYT μ.1), (∀ S' : SkewSYT ν.1 μ.1, U ≠ glue hνμ U₀ S') →
            ∑ S : SkewSYT ν.1 μ.1, yMatN μ (embedRight hrm πR⁻¹) U (glue hνμ U₀ S) * vP S = 0 := by
          intro U hU
          -- Compute norm squared of `z := yMatN μ (embedRight hrm πR⁻¹) *ᵥ (glue-embedded vP)`!
          let vFull : SYT μ.1 → ℂ := fun X =>
            if h : ∃ S, X = glue hνμ U₀ S then vP h.choose else 0
          have hvFull_norm : ∑ X : SYT μ.1, Complex.normSq (vFull X) = 1 := by
            refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ)
              (fun X => Complex.normSq (vFull X))
              (fun p => Complex.normSq (vFull (glue p.1.2 p.2.1 p.2.2)))
              fun X => by simp [branchEquiv]).trans ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨ν, hνμ⟩ : { γ : YDiag r // γ.1 ≤ μ.1 })]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single U₀]
              · rw [← hvP_norm]
                refine Finset.sum_congr rfl fun S _ => ?_
                have hex : ∃ S', glue hνμ U₀ S = glue hνμ U₀ S' := ⟨S, rfl⟩
                have hch : hex.choose = S := by
                  have h1 := hex.choose_spec
                  have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective h1
                  exact (eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2).symm
                simp [vFull, hex, hch]
              · intro U₁ _ hUne
                refine Finset.sum_eq_zero fun S _ => ?_
                have hno : ¬ ∃ S', glue hνμ U₁ S = glue hνμ U₀ S' := by
                  rintro ⟨S', heq⟩
                  have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
                  exact hUne (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1
                simp [vFull, hno]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            · rintro ⟨ν', hν'⟩ _ hne
              refine Finset.sum_eq_zero fun ⟨U₁, S⟩ _ => ?_
              have hno : ¬ ∃ S', glue hν' U₁ S = glue hνμ U₀ S' := by
                rintro ⟨S', heq⟩
                have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
                exact hne (Sigma.mk.inj hinj).1
              simp [vFull, hno]
            · intro hn; exact (hn (Finset.mem_univ _)).elim
          have hmv_eq : ∀ X : SYT μ.1, (yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X =
              ∑ S : SkewSYT ν.1 μ.1, yMatN μ (embedRight hrm πR⁻¹) X (glue hνμ U₀ S) * vP S := by
            intro X
            rw [Matrix.mulVec, dotProduct]
            refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ) _
              (fun p => yMatN μ (embedRight hrm πR⁻¹) X (glue p.1.2 p.2.1 p.2.2) *
                vFull (glue p.1.2 p.2.1 p.2.2))
              fun Y => by simp [branchEquiv]).trans ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨ν, hνμ⟩ : { γ : YDiag r // γ.1 ≤ μ.1 })]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single U₀]
              · refine Finset.sum_congr rfl fun S _ => ?_
                have hex : ∃ S', glue hνμ U₀ S = glue hνμ U₀ S' := ⟨S, rfl⟩
                have hch : hex.choose = S := by
                  have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective hex.choose_spec
                  exact (eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2).symm
                simp [vFull, hex, hch]
              · intro U₁ _ hUne
                refine Finset.sum_eq_zero fun S _ => ?_
                have hno : ¬ ∃ S', glue hνμ U₁ S = glue hνμ U₀ S' := by
                  rintro ⟨S', heq⟩
                  have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
                  exact hUne (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1
                simp [vFull, hno]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            · rintro ⟨ν', hν'⟩ _ hne
              refine Finset.sum_eq_zero fun ⟨U₁, S⟩ _ => ?_
              have hno : ¬ ∃ S', glue hν' U₁ S = glue hνμ U₀ S' := by
                rintro ⟨S', heq⟩
                have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
                exact hne (Sigma.mk.inj hinj).1
              simp [vFull, hno]
            · intro hn; exact (hn (Finset.mem_univ _)).elim
          -- By unitarity of `yMatN μ (embedRight hrm πR⁻¹)`, `∑_X |mv X|² = ∑_X |vFull X|² = 1`,
          -- while the `(ν, U₀)` block ALREADY has squared norm `∑_S |± vP S|² = 1`!
          have htot_norm : ∑ X : SYT μ.1, Complex.normSq ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X) = 1 := by
            have hc : ∑ X, conj ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X) *
                (yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X =
                ∑ X, conj (vFull X) * vFull X := by
              have hL : ∑ X, conj ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X) *
                  (yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X =
                  dotProduct (star vFull) (((yMatN μ (embedRight hrm πR⁻¹))ᴴ *
                    yMatN μ (embedRight hrm πR⁻¹)) *ᵥ vFull) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Pi.star_apply, RCLike.star_def]
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
                  Finset.sum_congr rfl fun X _ => by ring
              rw [hL, yMatN_unitary_left, Matrix.one_mulVec]
              simp [dotProduct, Pi.star_apply, RCLike.star_def]
            have hre := congrArg Complex.re hc
            rw [← hvFull_norm]
            simpa [Complex.re_sum, mul_comm, Complex.mul_conj] using hre
          let inSet : Finset (SYT μ.1) := Finset.univ.image (fun S : SkewSYT ν.1 μ.1 => glue hνμ U₀ S)
          have hU_not : U ∉ inSet := by
            intro hm; obtain ⟨S', _, hS'⟩ := Finset.mem_image.mp hm; exact hU S' hS'.symm
          have hin_norm : ∑ X ∈ inSet, Complex.normSq ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) X) = 1 := by
            rw [Finset.sum_image (fun S₁ _ S₂ _ heq => by
              have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
              exact eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2)]
            rw [← hvP_norm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hmv_eq, hvP_act πR⁻¹ U₀ S, Complex.normSq_mul]
            cases isOdd
            · simp
            · rcases Int.units_eq_one_or (Perm.sign πR⁻¹) with hs | hs <;> simp [hs]
          have hle : Complex.normSq ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) U) + 1 ≤ 1 := by
            rw [← hin_norm, ← htot_norm]
            have hsub : insert U inSet ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
            rwa [Finset.sum_insert hU_not] at this
          have hns0 : Complex.normSq ((yMatN μ (embedRight hrm πR⁻¹) *ᵥ vFull) U) = 0 :=
            le_antisymm (by linarith) (Complex.normSq_nonneg _)
          rw [← hmv_eq U]
          exact Complex.normSq_eq_zero.mp hns0
        refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ N) μ)
          (fun U => conj (∑ S, yMatN μ (embedRight hrm πR⁻¹) U (glue hνμ U₀ S) * vP S) * w U)
          (fun p => conj (∑ S, yMatN μ (embedRight hrm πR⁻¹) (glue p.1.2 p.2.1 p.2.2) (glue hνμ U₀ S) * vP S) *
            w (glue p.1.2 p.2.1 p.2.2))
          fun U => by simp [branchEquiv]).trans ?_
        rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨ν, hνμ⟩ : { γ : YDiag r // γ.1 ≤ μ.1 })]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single U₀]
          · simp_rw [hvP_act πR⁻¹ U₀, map_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S' _ => ?_
            have hsgn : conj (if isOdd then ((Perm.sign πR⁻¹ : ℤ) : ℂ) else 1) =
                if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1 := by
              cases isOdd
              · simp
              · simp only [↓reduceIte, Complex.conj_intCast, map_inv, πR, Perm.sign_permCongr]
                rcases Int.units_eq_one_or (Perm.sign (inducedPerm A.1 σ)) with hs | hs <;> simp [hs]
            rw [hsgn]; ring
          · intro U₁ _ hUne
            refine Finset.sum_eq_zero fun S' _ => ?_
            rw [hzero_out _ (fun S heq => by
              have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
              exact hUne (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1), map_zero, zero_mul]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        · rintro ⟨ν', hν'⟩ _ hne
          refine Finset.sum_eq_zero fun ⟨U₁, S'⟩ _ => ?_
          rw [hzero_out _ (fun S heq => by
            have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective heq
            exact hne (Sigma.mk.inj hinj).1), map_zero, zero_mul]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      calc
        ∑ S, conj (vP S) * (yMatN ν πL T₀ U₀ * (yMatN μ (embedRight hrm πR) *ᵥ w) (glue hνμ U₀ S))
            = yMatN ν πL T₀ U₀ * ∑ S, conj (vP S) * (yMatN μ (embedRight hrm πR) *ᵥ w) (glue hνμ U₀ S) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = yMatN ν πL T₀ U₀ * ((if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
              ∑ S', conj (vP S') * w (glue hνμ U₀ S')) := by rw [hact]
        _ = (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
              (yMatN ν πL T₀ U₀ * ∑ S', conj (vP S') * w (glue hνμ U₀ S')) := by ring
    simp_rw [hR, ← Finset.mul_sum]
    rfl
  -- Step 2: Schur's Lemma on the Gram matrix `G T U = ⟨Ψ e_T, Ψ e_U⟩` gives `G = c • 1` with `c > 0`!
  let eBasis : SYT μ.1 → (SYT μ.1 → ℂ) := fun T U => if U = T then 1 else 0
  let G : Matrix (SYT μ.1) (SYT μ.1) ℂ := fun T U =>
    ∑ p : {A : Finset (Fin N) // A.card = m} × SYT ν.1, conj (Ψ (eBasis T) p) * Ψ (eBasis U) p
  have hΨ_expand : ∀ (v : SYT μ.1 → ℂ) (p), Ψ v p = ∑ T : SYT μ.1, v T * Ψ (eBasis T) p := by
    intro v p
    have hv : v = ∑ T : SYT μ.1, v T • eBasis T := by funext U; simp [eBasis]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hΨ_unit : ∀ (σ : Perm (Fin N)) (u v : SYT μ.1 → ℂ),
      ∑ p : {A : Finset (Fin N) // A.card = m} × SYT ν.1,
        conj (Ψ (yMatN μ σ *ᵥ u) p) * Ψ (yMatN μ σ *ᵥ v) p =
      ∑ p : {A : Finset (Fin N) // A.card = m} × SYT ν.1,
        conj (Ψ u p) * Ψ v p := by
    intro σ u v
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    let eSet : {A : Finset (Fin N) // A.card = m} ≃ {A : Finset (Fin N) // A.card = m} :=
      { toFun := fun A => ⟨preimageSet σ A.1, (card_preimageSet σ A.1).trans A.2⟩
        invFun := fun A => ⟨preimageSet σ⁻¹ A.1, (card_preimageSet σ⁻¹ A.1).trans A.2⟩
        left_inv := fun A => Subtype.ext (by rw [← preimageSet_mul, mul_inv_cancel, preimageSet_one])
        right_inv := fun A => Subtype.ext (by rw [← preimageSet_mul, inv_mul_cancel, preimageSet_one]) }
    refine Fintype.sum_equiv eSet _ _ fun A => ?_
    have hAc : A.1ᶜ.card = r := by have := Finset.card_compl A.1; rw [Fintype.card_fin, A.2] at this; omega
    let πL : Perm (Fin r) := (finCongr hAc).permCongr (inducedPerm A.1ᶜ σ)
    have hsign_sq : conj (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
        (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) = 1 := by
      cases isOdd
      · simp
      · rcases Int.units_eq_one_or (Perm.sign (inducedPerm A.1 σ)) with hs | hs <;> simp [hs]
    have hpt : ∀ T₀ : SYT ν.1,
        conj (Ψ (yMatN μ σ *ᵥ u) (A, T₀)) * Ψ (yMatN μ σ *ᵥ v) (A, T₀) =
        conj ((yMatN ν πL *ᵥ fun U₀ => Ψ u (eSet A, U₀)) T₀) *
          (yMatN ν πL *ᵥ fun U₀ => Ψ v (eSet A, U₀)) T₀ := by
      intro T₀
      rw [hΨ_equiv σ u A T₀, hΨ_equiv σ v A T₀, map_mul]
      calc
        conj (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
            conj (∑ U₀, yMatN ν πL T₀ U₀ * Ψ u (eSet A, U₀)) *
            ((if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
              ∑ U₀, yMatN ν πL T₀ U₀ * Ψ v (eSet A, U₀))
            = (conj (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1) *
                (if isOdd then ((Perm.sign (inducedPerm A.1 σ) : ℤ) : ℂ) else 1)) *
              (conj (∑ U₀, yMatN ν πL T₀ U₀ * Ψ u (eSet A, U₀)) *
                ∑ U₀, yMatN ν πL T₀ U₀ * Ψ v (eSet A, U₀)) := by ring
        _ = _ := by rw [hsign_sq, one_mul]; rfl
    simp_rw [hpt]
    have hunit : ∀ (U : Matrix (SYT ν.1) (SYT ν.1) ℂ) (x y : SYT ν.1 → ℂ),
        Uᴴ * U = 1 → ∑ T₀, conj ((U *ᵥ x) T₀) * (U *ᵥ y) T₀ = ∑ T₀, conj (x T₀) * y T₀ := by
      intro U x y hU
      have hL : ∑ T₀, conj ((U *ᵥ x) T₀) * (U *ᵥ y) T₀ = dotProduct (star x) ((Uᴴ * U) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Pi.star_apply, RCLike.star_def]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
          Finset.sum_congr rfl fun T₀ _ => by ring
      rw [hL, hU, Matrix.one_mulVec]
      simp [dotProduct, Pi.star_apply, RCLike.star_def]
    exact hunit (yMatN ν πL) _ _ (yMatN_unitary_left ν πL)
  have hG_int : ∀ τ : Perm (Fin N), yMatN μ τ * G = G * yMatN μ τ := by
    intro τ
    have hconj : (yMatN μ τ)ᴴ * G * yMatN μ τ = G := by
      ext T U
      have hL := hΨ_unit τ (eBasis T) (eBasis U)
      simp_rw [hΨ_expand (yMatN μ τ *ᵥ eBasis T), hΨ_expand (yMatN μ τ *ᵥ eBasis U)] at hL
      have hmul_e : ∀ (X V : SYT μ.1), (yMatN μ τ *ᵥ eBasis X) V = yMatN μ τ V X := fun X V => by
        simp [Matrix.mulVec, dotProduct, eBasis]
      simp_rw [hmul_e] at hL
      change ((yMatN μ τ)ᴴ * G * yMatN μ τ) T U =
        ∑ p, conj (Ψ (eBasis T) p) * Ψ (eBasis U) p
      rw [← hL, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, RCLike.star_def,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      unfold G
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    calc
      yMatN μ τ * G = yMatN μ τ * ((yMatN μ τ)ᴴ * G * yMatN μ τ) := by rw [hconj]
      _ = (yMatN μ τ * (yMatN μ τ)ᴴ) * G * yMatN μ τ := by simp [Matrix.mul_assoc]
      _ = G * yMatN μ τ := by rw [yMatN_unitary_right, Matrix.one_mul]
  obtain ⟨c, hc⟩ := intertwiner_eq_smul_one μ G hG_int
  -- Show `c` is real positive!
  have hΨ_quad : ∀ u v : SYT μ.1 → ℂ,
      ∑ p : {A : Finset (Fin N) // A.card = m} × SYT ν.1, conj (Ψ u p) * Ψ v p =
      c * ∑ T : SYT μ.1, conj (u T) * v T := by
    intro u v
    simp_rw [hΨ_expand u, hΨ_expand v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep1 : ∑ p, ∑ T, ∑ U, conj (u T) * conj (Ψ (eBasis T) p) * (v U * Ψ (eBasis U) p) =
        ∑ T, ∑ U, conj (u T) * G T U * v U := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      unfold G
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hswap : ∑ x, ∑ y, ∑ z, conj (u y) * conj (Ψ (eBasis y) x) * (v z * Ψ (eBasis z) x) =
        ∑ y, ∑ z, conj (u y) * G y z * v z := hstep1
    have hL : ∑ y, ∑ x, ∑ z, conj (u y) * conj (Ψ (eBasis y) x) * (v z * Ψ (eBasis z) x) =
        ∑ y, ∑ z, conj (u y) * G y z * v z := by
      rw [← hswap, Finset.sum_comm]
    rw [hL, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single T (fun U _ hU => by simp [Ne.symm hU, Matrix.one_apply])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp [Matrix.one_apply]; ring
  -- Pick `v0` supported on `glue T0 S` with values `vP S` and `A0 = {k | r ≤ k.val}`!
  let T₀ : SYT ν.1 := rowMajorSYT ν.1
  let A₀ : Finset (Fin N) := Finset.univ.filter fun k : Fin N => r ≤ k.val
  have hA₀ : A₀.card = m := by
    have hbi : A₀.card = (Finset.range m).card :=
      Finset.card_bij (fun k _ => k.val - r)
        (fun k hk => Finset.mem_range.mpr (by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega))
        (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
        (fun j hj => ⟨⟨r + j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    rw [hbi, Finset.card_range]
  let v₀ : SYT μ.1 → ℂ := fun X =>
    if h : ∃ S, X = glue hνμ T₀ S then vP h.choose else 0
  let v₁ : SYT μ.1 → ℂ := yMatN μ (splitPerm hrm A₀ hA₀) *ᵥ v₀
  have hΨ_v₁ : Ψ v₁ (⟨A₀, hA₀⟩, T₀) = 1 := by
    dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, v₁]
    rw [Matrix.mulVec_mulVec, ← yMatN_mul, inv_mul_cancel, yMatN_one, Matrix.one_mulVec]
    have hpt : ∀ S : SkewSYT ν.1 μ.1, conj (vP S) * v₀ (glue hνμ T₀ S) = ((Complex.normSq (vP S) : ℝ) : ℂ) := by
      intro S
      have hex : ∃ S', glue hνμ T₀ S = glue hνμ T₀ S' := ⟨S, rfl⟩
      have hch : hex.choose = S := by
        have hinj := (branchEquiv (by omega : r ≤ N) μ).symm.injective hex.choose_spec
        exact (eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2).symm
      simp only [v₀, dite_eq_left hex, hch, mul_comm, Complex.mul_conj]
    simp_rw [hpt, ← Complex.ofReal_sum, hvP_norm, Complex.ofReal_one]
  have hc_pos : 0 < c.re ∧ c.im = 0 := by
    have hq := hΨ_quad v₁ v₁
    have hL_im : (∑ p, conj (Ψ v₁ p) * Ψ v₁ p).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun p _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have hR_im : (∑ T, conj (v₁ T) * v₁ T).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun T _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have hL_re : 1 ≤ (∑ p, conj (Ψ v₁ p) * Ψ v₁ p).re := by
      rw [Complex.re_sum]
      have h1 := Finset.single_le_sum (f := fun p => (conj (Ψ v₁ p) * Ψ v₁ p).re)
        (fun p _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
        (Finset.mem_univ (⟨A₀, hA₀⟩, T₀))
      simpa [hΨ_v₁] using h1
    have hR_re : 0 < (∑ T, conj (v₁ T) * v₁ T).re := by
      have hne : v₁ ≠ 0 := fun hz => by
        have := hΨ_v₁; rw [hz, map_zero] at this; exact one_ne_zero this.symm
      obtain ⟨T, hT⟩ := Function.ne_iff.mp hne
      rw [Complex.re_sum]
      exact lt_of_lt_of_le (by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hT)
        (Finset.single_le_sum (fun U _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
          (Finset.mem_univ T))
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    rw [Complex.mul_re, hR_im, mul_zero, sub_zero] at hre
    rw [Complex.mul_im, hR_im, mul_zero, zero_add, hL_im] at him
    have hcim : c.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hR_re.ne'
    have hcre : 0 < c.re := by nlinarith
    exact ⟨hcre, hcim⟩
  let s : ℝ := (Real.sqrt c.re)⁻¹
  refine ⟨(s : ℂ) • Ψ, fun u v => ?_, fun σ v A T₀ => ?_⟩
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    have hpull : ∑ p, (s : ℂ) * conj (Ψ u p) * ((s : ℂ) * Ψ v p) =
        ((s * s : ℝ) : ℂ) * ∑ p, conj (Ψ u p) * Ψ v p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [hpull, hΨ_quad u v, ← mul_assoc]
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_pos.2])
    rw [hc_eq]
    have hprod : ((s * s : ℝ) : ℂ) * (c.re : ℂ) = 1 := by
      have h1 : s * s * c.re = 1 := by
        dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt hc_pos.1.le, inv_mul_cancel₀ hc_pos.1.ne']
      exact_mod_cast h1
    rw [hprod, one_mul]
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hΨ_equiv σ v A T₀, Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U₀ _ => by ring

end OneStepPeel

/-! ## Section 4: `k`-Step Signed Space, Iterated Embedding, and Conditional Type Property -/

section SignedSpaceDef

/-- Class label for `k` ordinary letters (`some l`) plus residual (`none`). -/
abbrev StepClass (k : ℕ) := Option (Fin k)

/-- Whether a class is an odd letter (`some l` with `l.val < h`). -/
def isOddClass (h : ℕ) {k : ℕ} : StepClass k → Bool
  | some l => decide (l.val < h)
  | none => false

/-- Sign `ε_l = -1` for odd letter (`l.val < h`) and `+1` for even letter (`h ≤ l.val`). -/
def letterEps (h : ℕ) {k : ℕ} (l : Fin k) : ℤ :=
  if l.val < h then -1 else 1

/-- Words `w : Fin N → Option (Fin k)` with exact populations `pop l` for each ordinary letter `l`. -/
abbrev StepWord (N k : ℕ) (pop : Fin k → ℕ) :=
  { w : Fin N → StepClass k // ∀ l : Fin k, (Finset.univ.filter fun t => w t = some l).card = pop l }

/-- Basis of the `k`-step signed model: `(word, residual SYT)`. -/
abbrev StepBasis (N k : ℕ) (pop : Fin k → ℕ) (τ : YoungDiagram) :=
  StepWord N k pop × SYT τ

/-- Vector space of the `k`-step signed model. -/
abbrev StepSpace (N k : ℕ) (pop : Fin k → ℕ) (τ : YoungDiagram) :=
  StepBasis N k pop τ → ℂ

/-- Residual positions (`w t = none`). -/
def resSet {N k : ℕ} (w : Fin N → StepClass k) : Finset (Fin N) :=
  Finset.univ.filter fun t => w t = none

/-- Odd positions (`w t = some l` with `l.val < h`). -/
def oddSet (h : ℕ) {N k : ℕ} (w : Fin N → StepClass k) : Finset (Fin N) :=
  Finset.univ.filter fun t => isOddClass h (w t) = true

/-- Positions carrying a specific class `c : StepClass k`. -/
def classSet {N k : ℕ} (w : Fin N → StepClass k) (c : StepClass k) : Finset (Fin N) :=
  Finset.univ.filter fun t => w t = c

theorem card_resSet_add_sum {N k : ℕ} {pop : Fin k → ℕ} (w : StepWord N k pop) :
    (resSet w.1).card + ∑ l : Fin k, pop l = N := by
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin N)) w.1 (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hfib
  rw [Fintype.sum_option] at hfib
  have h1 : (Finset.univ.filter fun t => w.1 t = none).card = (resSet w.1).card := rfl
  have h2 : ∑ l : Fin k, (Finset.univ.filter fun t => w.1 t = some l).card = ∑ l : Fin k, pop l :=
    Finset.sum_congr rfl fun l _ => w.2 l
  rw [h1, h2] at hfib
  exact hfib

theorem card_resSet_eq {N k r : ℕ} {pop : Fin k → ℕ} (hsum : r + ∑ l : Fin k, pop l = N)
    (w : StepWord N k pop) : (resSet w.1).card = r := by
  have := card_resSet_add_sum w; omega

/-- Action of `σ : Perm (Fin N)` on `StepWord` by right composition `w ∘ σ`. -/
def compStepWord {N k : ℕ} {pop : Fin k → ℕ} (w : StepWord N k pop) (σ : Perm (Fin N)) :
    StepWord N k pop :=
  ⟨w.1 ∘ σ, fun l => by
    have heq : (Finset.univ.filter fun t => (w.1 ∘ σ) t = some l) =
        preimageSet σ (Finset.univ.filter fun t => w.1 t = some l) := by
      ext t; simp [mem_preimageSet]
    rw [heq, card_preimageSet, w.2 l]⟩

theorem resSet_comp {N k : ℕ} (w : Fin N → StepClass k) (σ : Perm (Fin N)) :
    resSet (w ∘ σ) = preimageSet σ (resSet w) := by
  ext t; simp [resSet, mem_preimageSet]

theorem oddSet_comp (h : ℕ) {N k : ℕ} (w : Fin N → StepClass k) (σ : Perm (Fin N)) :
    oddSet h (w ∘ σ) = preimageSet σ (oddSet h w) := by
  ext t; simp [oddSet, mem_preimageSet]

theorem classSet_comp {N k : ℕ} (w : Fin N → StepClass k) (σ : Perm (Fin N)) (c : StepClass k) :
    classSet (w ∘ σ) c = preimageSet σ (classSet w c) := by
  ext t; simp [classSet, mem_preimageSet]

/-- Exact left unitary `S_N`-action on `StepSpace N k pop τ`:
`(stepAct σ F)(w, T) = sgn(oddPerm w σ) * ∑ U, yMatN τ (resPerm w σ) T U * F (w ∘ σ, U)`. -/
def stepAct (h : ℕ) {N k r : ℕ} {pop : Fin k → ℕ} {τ : YDiag r}
    (hsum : r + ∑ l : Fin k, pop l = N) :
    Perm (Fin N) →* (StepSpace N k pop τ.1 →ₗ[ℂ] StepSpace N k pop τ.1) where
  toFun σ :=
    { toFun := fun F p =>
        let w := p.1
        let T := p.2
        let hrc : (resSet w.1).card = r := card_resSet_eq hsum w
        ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
          ∑ U : SYT τ.1,
            yMatN τ ((finCongr hrc).permCongr (inducedPerm (resSet w.1) σ)) T U *
            F (compStepWord w σ, U)
      map_add' := fun F G => by
        funext ⟨w, T⟩; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c F => by
        funext ⟨w, T⟩; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  map_one' := by
    apply LinearMap.ext; intro F; funext ⟨w, T⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.one_apply]
    rw [inducedPerm_one, map_one, inducedPerm_one, map_one, yMatN_one]
    rw [Finset.sum_eq_single T (fun U _ hU => by simp [Matrix.one_apply_ne (Ne.symm hU)])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp only [Matrix.one_apply_eq, Units.val_one, Int.cast_one, one_mul]
    congr 1; exact Prod.ext (Subtype.ext rfl) rfl
  map_mul' σ π := by
    apply LinearMap.ext; intro F; funext ⟨w, T⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mul_apply]
    have hrc : (resSet w.1).card = r := card_resSet_eq hsum w
    have hrc' : (resSet (compStepWord w σ).1).card = r := card_resSet_eq hsum (compStepWord w σ)
    rw [inducedPerm_sign_mul, ← oddSet_comp h w.1 σ]
    have hmul_res : (finCongr hrc).permCongr (inducedPerm (resSet w.1) (σ * π)) =
        (finCongr hrc).permCongr (inducedPerm (resSet w.1) σ) *
        (finCongr hrc').permCongr (inducedPerm (resSet (compStepWord w σ).1) π) := by
      rw [inducedPerm_mul, map_mul]
      congr 1
      have hcomp_res : preimageSet σ (resSet w.1) = resSet (compStepWord w σ).1 :=
        (resSet_comp w.1 σ).symm
      have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y) (hX : X.card = (resSet w.1).card)
          (hY : Y.card = r),
          (finCongr hrc).permCongr ((finCongr hX).permCongr (inducedPerm X π)) =
          (finCongr hY).permCongr (inducedPerm Y π) := by
        rintro X _ rfl hX hY
        ext k; simp [Equiv.permCongr_apply]
      exact hhelp _ _ hcomp_res _ _
    rw [hmul_res, yMatN_mul]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcw : compStepWord w (σ * π) = compStepWord (compStepWord w σ) π :=
      Subtype.ext (funext fun t => rfl)
    simp_rw [hcw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Units.val_mul, Int.cast_mul]; ring

/-- `stepAct` is unitary on `StepSpace`! -/
theorem stepAct_unitary (h : ℕ) {N k r : ℕ} {pop : Fin k → ℕ} {τ : YDiag r}
    (hsum : r + ∑ l : Fin k, pop l = N) (σ : Perm (Fin N))
    (F G : StepSpace N k pop τ.1) :
    ∑ p : StepBasis N k pop τ.1, conj (stepAct h hsum σ F p) * stepAct h hsum σ G p =
      ∑ p : StepBasis N k pop τ.1, conj (F p) * G p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  let eW : StepWord N k pop ≃ StepWord N k pop :=
    { toFun := fun w => compStepWord w σ
      invFun := fun w => compStepWord w σ⁻¹
      left_inv := fun w => Subtype.ext (funext fun t => by simp [compStepWord])
      right_inv := fun w => Subtype.ext (funext fun t => by simp [compStepWord]) }
  refine Fintype.sum_equiv eW _ _ fun w => ?_
  have hrc : (resSet w.1).card = r := card_resSet_eq hsum w
  let πR : Perm (Fin r) := (finCongr hrc).permCongr (inducedPerm (resSet w.1) σ)
  have hsign_sq : conj ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
      ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (inducedPerm (oddSet h w.1) σ)) with hs | hs <;> simp [hs]
  have hpt : ∀ T : SYT τ.1,
      conj (stepAct h hsum σ F (w, T)) * stepAct h hsum σ G (w, T) =
      conj ((yMatN τ πR *ᵥ fun U => F (eW w, U)) T) * (yMatN τ πR *ᵥ fun U => G (eW w, U)) T := by
    intro T
    dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, eW]
    rw [map_mul]
    calc
      conj ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
          conj (∑ U, yMatN τ πR T U * F (compStepWord w σ, U)) *
          (((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
            ∑ U, yMatN τ πR T U * G (compStepWord w σ, U))
          = (conj ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
              ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ)) *
            (conj (∑ U, yMatN τ πR T U * F (compStepWord w σ, U)) *
              ∑ U, yMatN τ πR T U * G (compStepWord w σ, U)) := by ring
      _ = _ := by rw [hsign_sq, one_mul]; rfl
  simp_rw [hpt]
  have hunit : ∀ (U : Matrix (SYT τ.1) (SYT τ.1) ℂ) (x y : SYT τ.1 → ℂ),
      Uᴴ * U = 1 → ∑ T, conj ((U *ᵥ x) T) * (U *ᵥ y) T = ∑ T, conj (x T) * y T := by
    intro U x y hU
    have hL : ∑ T, conj ((U *ᵥ x) T) * (U *ᵥ y) T = dotProduct (star x) ((Uᴴ * U) *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Pi.star_apply, RCLike.star_def]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun T _ => by ring
    rw [hL, hU, Matrix.one_mulVec]
    simp [dotProduct, Pi.star_apply, RCLike.star_def]
  exact hunit (yMatN τ πR) _ _ (yMatN_unitary_left τ πR)

/-- One-step fiberwise lifting from `StepSpace N k pop_k ν_k` to `StepSpace N (k+1) pop_{k+1} ν_{k+1}`! -/
theorem exists_stepLift {N h k r r' m : ℕ} {pop : Fin (k + 1) → ℕ}
    (hk : k < 2 * h)
    (hpop_last : pop (Fin.last k) = m)
    (hrm : r' + m = r)
    (hsum : r + ∑ l : Fin k, pop l.castSucc = N)
    {ν : YDiag r} {ν' : YDiag r'} (hνν : ν'.1 ≤ ν.1)
    (hstrip : if decide (k < h) then IsVertStrip ν'.1 ν.1 else IsHorizStrip ν'.1 ν.1) :
    let popPrev : Fin k → ℕ := fun l => pop l.castSucc
    have hsum' : r' + ∑ l : Fin (k + 1), pop l = N := by
      rw [Fin.sum_univ_castSucc, hpop_last, ← add_assoc, add_comm r', add_assoc, add_comm m, hrm]
      exact hsum
    ∃ L : StepSpace N k popPrev ν.1 →ₗ[ℂ] StepSpace N (k + 1) pop ν'.1,
      (∀ F G, ∑ p, conj (L F p) * L G p = ∑ p, conj (F p) * G p) ∧
      (∀ (σ : Perm (Fin N)) (F), L (stepAct h hsum σ F) = stepAct h hsum' σ (L F)) ∧
      (∀ (w : StepWord N (k + 1) pop),
        let wPrev : StepWord N k popPrev :=
          ⟨fun t => match w.1 t with
            | none => none
            | some l => if hl : l.val < k then some ⟨l.val, hl⟩ else none,
           fun l => by
            have heq : (Finset.univ.filter fun t =>
                (match w.1 t with | none => none | some j => if hj : j.val < k then some ⟨j.val, hj⟩ else none) = some l) =
                Finset.univ.filter fun t => w.1 t = some l.castSucc := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases hw : w.1 t with
              | none => simp
              | some j =>
                by_cases hj : j.val < k
                · simp only [dite_eq_left hj, Option.some.injEq, Fin.ext_iff, Fin.coe_castSucc]
                · simp only [dite_eq_right hj, reduceCtorEq, false_iff, Option.some.injEq]
                  intro he; rw [he] at hj; exact hj l.isLt
            rw [heq, w.2 l.castSucc]⟩
        ∀ F G : StepSpace N k popPrev ν.1,
          (∀ T, F (wPrev, T) = G (wPrev, T)) → ∀ T', L F (w, T') = L G (w, T')) := by
  intro popPrev hsum'
  obtain ⟨Φ, hΦ_iso, hΦ_equiv⟩ := exists_peelStepEmbed hrm hνν (decide (k < h)) hstrip
  -- Helper merging `some (Fin.last k)` back into `none`!
  let dropLast (w : StepWord N (k + 1) pop) : StepWord N k popPrev :=
    ⟨fun t => match w.1 t with
      | none => none
      | some l => if hl : l.val < k then some ⟨l.val, hl⟩ else none,
     fun l => by
      have heq : (Finset.univ.filter fun t =>
          (match w.1 t with | none => none | some j => if hj : j.val < k then some ⟨j.val, hj⟩ else none) = some l) =
          Finset.univ.filter fun t => w.1 t = some l.castSucc := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hw : w.1 t with
        | none => simp
        | some j =>
          by_cases hj : j.val < k
          · simp only [dite_eq_left hj, Option.some.injEq, Fin.ext_iff, Fin.coe_castSucc]
          · simp only [dite_eq_right hj, reduceCtorEq, false_iff, Option.some.injEq]
            intro he; rw [he] at hj; exact hj l.isLt
      rw [heq, w.2 l.castSucc]⟩
  have hres_union : ∀ w : StepWord N (k + 1) pop,
      resSet (dropLast w).1 = resSet w.1 ∪ classSet w.1 (some (Fin.last k)) := by
    intro w; ext t
    simp only [resSet, classSet, dropLast, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hw : w.1 t with
    | none => simp
    | some l =>
      by_cases hl : l.val < k
      · simp only [dite_eq_left hl, reduceCtorEq, false_iff, not_or]
        exact ⟨by simp, by intro he; rw [Option.some.inj he] at hl; simp at hl⟩
      · have hlast : l = Fin.last k := Fin.ext (by have := l.isLt; simp; omega)
        simp [dite_eq_right hl, hlast]
  have hdisj_res : ∀ w : StepWord N (k + 1) pop,
      Disjoint (resSet w.1) (classSet w.1 (some (Fin.last k))) := fun w => by
    rw [Finset.disjoint_left]; intro t h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; exact Option.noConfusion h2'
  have hodd_split : ∀ w : StepWord N (k + 1) pop,
      oddSet h w.1 =
        if k < h then oddSet h (dropLast w).1 ∪ classSet w.1 (some (Fin.last k))
        else oddSet h (dropLast w).1 := by
    intro w; ext t
    by_cases hkh : k < h
    · simp only [ite_eq_left hkh, oddSet, classSet, dropLast, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases hw : w.1 t with
      | none => simp [isOddClass]
      | some l =>
        by_cases hl : l.val < k
        · simp [isOddClass, dite_eq_left hl, lt_trans hl hkh]
        · have hlast : l = Fin.last k := Fin.ext (by have := l.isLt; simp; omega)
          subst hlast; simp [isOddClass, dite_eq_right hl, hkh]
    · simp only [ite_eq_right hkh, oddSet, dropLast, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hw : w.1 t with
      | none => simp [isOddClass]
      | some l =>
        by_cases hl : l.val < k
        · simp [isOddClass, dite_eq_left hl]
        · have hlast : l = Fin.last k := Fin.ext (by have := l.isLt; simp; omega)
          subst hlast; simp [isOddClass, dite_eq_right hl, hkh]
  have hdisj_odd : ∀ w : StepWord N (k + 1) pop,
      Disjoint (oddSet h (dropLast w).1) (classSet w.1 (some (Fin.last k))) := fun w => by
    rw [Finset.disjoint_left]; intro t h1 h2
    have h2' := (Finset.mem_filter.mp h2).2
    have h1' := (Finset.mem_filter.mp h1).2
    simp [dropLast, h2', isOddClass] at h1'
  -- Relative subset `relSet w ⊆ Fin r` of size `m` encoding the positions of `some (Fin.last k)` inside `resSet (dropLast w)`!
  let relSet (w : StepWord N (k + 1) pop) : {A : Finset (Fin r) // A.card = m} :=
    let eR := (resSet (dropLast w).1).orderIsoOfFin (card_resSet_eq hsum (dropLast w))
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r => w.1 (eR i).1 = some (Fin.last k)
    ⟨S, by
      have hbi : S.card = (classSet w.1 (some (Fin.last k))).card :=
        Finset.card_bij (fun i _ => (eR i).1)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun a _ b _ hab => eR.injective (Subtype.ext hab))
          (fun t ht => by
            have htR : t ∈ resSet (dropLast w).1 := by
              rw [hres_union]; exact Finset.mem_union_right _ ht
            refine ⟨eR.symm ⟨t, htR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [eR, OrderIso.apply_symm_apply, (Finset.mem_filter.mp ht).2]
            · simp [eR, OrderIso.apply_symm_apply])
      rw [hbi]; exact (w.2 (Fin.last k)).trans hpop_last⟩
  -- Crossing sign when `k < h`!
  let crossSign (w : StepWord N (k + 1) pop) : ℂ :=
    if k < h then ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) else 1
  let L : StepSpace N k popPrev ν.1 →ₗ[ℂ] StepSpace N (k + 1) pop ν'.1 :=
    { toFun := fun F p =>
        crossSign p.1 * Φ (fun T => F (dropLast p.1, T)) (relSet p.1, p.2)
      map_add' := fun F G => by
        funext ⟨w, T'⟩
        have hadd : (fun T => (F + G) (dropLast w, T)) = (fun T => F (dropLast w, T)) + (fun T => G (dropLast w, T)) := rfl
        simp only [Pi.add_apply, hadd, map_add, mul_add]
      map_smul' := fun c F => by
        funext ⟨w, T'⟩
        have hsm : (fun T => (c • F) (dropLast w, T)) = c • (fun T => F (dropLast w, T)) := rfl
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, hsm, map_smul]; ring }
  -- Bijection between `StepWord N (k+1) pop` and `StepWord N k popPrev × {A : Finset (Fin r) // A.card = m}`!
  let wordEquiv : StepWord N (k + 1) pop ≃ StepWord N k popPrev × {A : Finset (Fin r) // A.card = m} :=
    { toFun := fun w => (dropLast w, relSet w)
      invFun := fun ⟨wp, A⟩ =>
        let eR := (resSet wp.1).orderIsoOfFin (card_resSet_eq hsum wp)
        ⟨fun t => match hwt : wp.1 t with
          | some l => some l.castSucc
          | none => if eR.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩ ∈ A.1
                    then some (Fin.last k) else none,
         fun l => by
          by_cases hl : l.val < k
          · have heq : (Finset.univ.filter fun t =>
                (match hwt : wp.1 t with
                  | some j => some j.castSucc
                  | none => if eR.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩ ∈ A.1
                            then some (Fin.last k) else none) = some l) =
                Finset.univ.filter fun t => wp.1 t = some ⟨l.val, hl⟩ := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases hwt : wp.1 t with
              | none =>
                dsimp only; split_ifs with hm
                · simp only [Option.some.injEq, reduceCtorEq, iff_false]
                  intro he; rw [← he] at hl; simp at hl
                · simp
              | some j =>
                simp only [Option.some.injEq, Fin.ext_iff, Fin.coe_castSucc]
            rw [heq]; exact wp.2 ⟨l.val, hl⟩
          · have hlast : l = Fin.last k := Fin.ext (by have := l.isLt; simp; omega)
            subst hlast
            have hbi : (Finset.univ.filter fun t =>
                (match hwt : wp.1 t with
                  | some j => some j.castSucc
                  | none => if eR.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩ ∈ A.1
                            then some (Fin.last k) else none) = some (Fin.last k)).card = A.1.card :=
              Finset.card_bij
                (fun t ht => eR.symm ⟨t, by
                  have h := (Finset.mem_filter.mp ht).2
                  cases hwt : wp.1 t with
                  | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩
                  | some j =>
                    simp only [hwt, Option.some.injEq] at h
                    have := congrArg Fin.val h; simp at this; omega⟩)
                (fun t ht => by
                  have h := (Finset.mem_filter.mp ht).2
                  cases hwt : wp.1 t with
                  | none =>
                    simp only [hwt] at h
                    by_contra hn; simp [hn] at h
                  | some j =>
                    simp only [hwt, Option.some.injEq] at h
                    have := congrArg Fin.val h; simp at this; omega)
                (fun a ha b hb hab => by
                  have := congrArg Subtype.val (eR.symm.injective hab); exact this)
                (fun i hi => ⟨(eR i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hwt : wp.1 (eR i).1 = none := (Finset.mem_filter.mp (eR i).2).2
                  simp only [hwt]
                  have hsym : eR.symm ⟨(eR i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩ = i := by
                    simp [eR]
                  simp [hsym, hi]⟩, by simp [eR]⟩)
            rw [hbi, A.2, hpop_last]⟩
      left_inv := fun w => by
        apply Subtype.ext; funext t
        dsimp only [dropLast, relSet]
        cases hwt : w.1 t with
        | none =>
          simp only [hwt]
          split_ifs with hm
          · exfalso
            have hm' := (Finset.mem_filter.mp hm).2
            rw [OrderIso.apply_symm_apply] at hm'; rw [hwt] at hm'; exact Option.noConfusion hm'
          · rfl
        | some l =>
          by_cases hl : l.val < k
          · simp [hwt, dite_eq_left hl]
          · have hlast : l = Fin.last k := Fin.ext (by have := l.isLt; simp; omega)
            subst hlast
            simp only [hwt, dite_eq_right hl]
            split_ifs with hm
            · rfl
            · exfalso; apply hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [OrderIso.apply_symm_apply]; exact hwt
      right_inv := fun ⟨wp, A⟩ => by
        refine Prod.ext ?_ ?_
        · apply Subtype.ext; funext t
          dsimp only [dropLast]
          cases hwt : wp.1 t with
          | none =>
            simp only [hwt]; split_ifs <;> simp
          | some l =>
            simp [hwt, l.isLt]
        · apply Subtype.ext; ext i
          simp only [relSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdp : dropLast _ = wp := by
            apply Subtype.ext; funext t; dsimp only [dropLast]
            cases hwt : wp.1 t with
            | none => simp only [hwt]; split_ifs <;> simp
            | some l => simp [hwt, l.isLt]
          have hpos : ((resSet (dropLast _).1).orderIsoOfFin (card_resSet_eq hsum (dropLast _)) i).1 =
              ((resSet wp.1).orderIsoOfFin (card_resSet_eq hsum wp) i).1 := by
            have hhelp : ∀ (w1 w2 : StepWord N k popPrev) (heq : w1 = w2),
                ((resSet w1.1).orderIsoOfFin (card_resSet_eq hsum w1) i).1 =
                ((resSet w2.1).orderIsoOfFin (card_resSet_eq hsum w2) i).1 := by rintro _ _ rfl; rfl
            exact hhelp _ _ hdp
          rw [hpos]
          let eR := (resSet wp.1).orderIsoOfFin (card_resSet_eq hsum wp)
          have hwt : wp.1 (eR i).1 = none := (Finset.mem_filter.mp (eR i).2).2
          simp only [hwt]
          have hsym : eR.symm ⟨(eR i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩ = i := by simp [eR]
          rw [hsym]
          by_cases hi : i ∈ A.1 <;> simp [hi] }
  refine ⟨L, fun F G => ?_, fun σ F => ?_, fun w F G hFG T' => ?_⟩
  · -- Isometry!
    rw [Fintype.sum_prod_type]
    refine (Fintype.sum_equiv wordEquiv
      (fun w => ∑ T' : SYT ν'.1, conj (L F (w, T')) * L G (w, T'))
      (fun q => ∑ T' : SYT ν'.1,
        conj (Φ (fun T => F (q.1, T)) (q.2, T')) * Φ (fun T => G (q.1, T)) (q.2, T'))
      fun w => ?_).trans ?_
    · refine Finset.sum_congr rfl fun T' _ => ?_
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, wordEquiv, Equiv.coe_fn_mk]
      rw [map_mul]
      have hsq : conj (crossSign w) * crossSign w = 1 := by
        unfold crossSign; by_cases hkh : k < h
        · rw [ite_eq_left hkh]
          rcases Int.units_eq_one_or (Perm.sign (mergePerm (hdisj_odd w))) with hs | hs <;> simp [hs]
        · simp [hkh]
      calc
        conj (crossSign w) * conj (Φ (fun T => F (dropLast w, T)) (relSet w, T')) *
            (crossSign w * Φ (fun T => G (dropLast w, T)) (relSet w, T'))
            = (conj (crossSign w) * crossSign w) *
              (conj (Φ (fun T => F (dropLast w, T)) (relSet w, T')) *
                Φ (fun T => G (dropLast w, T)) (relSet w, T')) := by ring
        _ = _ := by rw [hsq, one_mul]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun wp _ => ?_
      rw [← Fintype.sum_prod_type]
      exact hΦ_iso (fun T => F (wp, T)) (fun T => G (wp, T))
  · -- Equivariance `L (stepAct σ F) = stepAct σ (L F)`!
    funext ⟨w, T'⟩
    have hdrop_comp : dropLast (compStepWord w σ) = compStepWord (dropLast w) σ := by
      apply Subtype.ext; funext t; rfl
    let wp := dropLast w
    let hrc : (resSet wp.1).card = r := card_resSet_eq hsum wp
    let πR : Perm (Fin r) := (finCongr hrc).permCongr (inducedPerm (resSet wp.1) σ)
    have hL_in : (fun T => stepAct h hsum σ F (wp, T)) =
        ((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) •
          (yMatN ν πR *ᵥ fun U => F (compStepWord wp σ, U)) := by
      funext T; rfl
    change crossSign w * Φ (fun T => stepAct h hsum σ F (wp, T)) (relSet w, T') = _
    rw [hL_in, map_smul, Pi.smul_apply, smul_eq_mul, hΦ_equiv πR _ (relSet w) T']
    -- Identify `preimageSet πR (relSet w).1 = (relSet (compStepWord w σ)).1`,
    -- `inducedPerm (relSet w).1 πR = inducedPerm (classSet w (some (Fin.last k))) σ` (up to `finCongr`),
    -- and `inducedPerm (relSet w).1ᶜ πR = inducedPerm (resSet w) σ` (up to `finCongr`)!
    let eR := (resSet wp.1).orderIsoOfFin hrc
    let eR' := (resSet (compStepWord wp σ).1).orderIsoOfFin (card_resSet_eq hsum (compStepWord wp σ))
    have hπR_apply : ∀ i : Fin r, (eR (πR i)).1 = σ (eR' i).1 := by
      intro i
      have h1 := inducedPerm_apply (resSet wp.1) σ (finCongr hrc.symm i)
      have h2 : (eR (πR i)).1 = ((resSet wp.1).orderIsoOfFin rfl (inducedPerm (resSet wp.1) σ (finCongr hrc.symm i))).1 := by
        dsimp only [eR, πR, Equiv.permCongr_apply, finCongr_apply]
        cases hrc; rfl
      rw [h2, h1]
      congr 1
      have hpre := (resSet_comp wp.1 σ).symm
      have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y) (hX : X.card = (resSet wp.1).card) (hY : Y.card = r),
          (X.orderIsoOfFin hX (finCongr hrc.symm i)).1 = (Y.orderIsoOfFin hY i).1 := by
        rintro X _ rfl hX hY; cases hrc; cases hX; cases hY; rfl
      exact hhelp _ _ hpre _ _
    have hrel_pre : preimageSet πR (relSet w).1 = (relSet (compStepWord w σ)).1 := by
      ext i
      rw [mem_preimageSet]
      simp only [relSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (eR (πR i)).1 = σ (eR' i).1 := hπR_apply i
      have h2 : ((resSet (dropLast (compStepWord w σ)).1).orderIsoOfFin
          (card_resSet_eq hsum (dropLast (compStepWord w σ))) i).1 = (eR' i).1 := by
        have hhelp : ∀ (w1 w2 : StepWord N k popPrev) (heq : w1 = w2),
            ((resSet w1.1).orderIsoOfFin (card_resSet_eq hsum w1) i).1 =
            ((resSet w2.1).orderIsoOfFin (card_resSet_eq hsum w2) i).1 := by rintro _ _ rfl; rfl
        exact hhelp _ _ hdrop_comp
      rw [h1, h2]; rfl
    -- Order-preserving bijection `relSet w ≃o classSet w (some (Fin.last k))` via `eR` gives identical inducedPerm!
    have hsign_new : Perm.sign (inducedPerm (relSet w).1 πR) =
        Perm.sign (inducedPerm (classSet w.1 (some (Fin.last k))) σ) := by
      let C := classSet w.1 (some (Fin.last k))
      have hCcard : C.card = (relSet w).1.card := by rw [(relSet w).2, w.2 (Fin.last k), hpop_last]
      -- Show `inducedPerm (relSet w).1 πR = (finCongr hCcard).permCongr (inducedPerm C σ)`!
      have heq : inducedPerm (relSet w).1 πR = (finCongr hCcard).permCongr (inducedPerm C σ) := by
        apply Equiv.ext; intro i
        apply ((relSet w).1.orderIsoOfFin rfl).injective; apply Subtype.ext
        apply eR.injective; apply Subtype.ext
        rw [inducedPerm_apply, hπR_apply]
        -- Since `eR` is strictly monotone, `(eR (((relSet w).1.orderIsoOfFin rfl) j)).1 = (C.orderIsoOfFin hCcard j).1`!
        have heR_ord : ∀ (S : Finset (Fin r)) (T : Finset (Fin N)) (hST : ∀ a, a ∈ S ↔ (eR a).1 ∈ T)
            (hT : T ⊆ resSet wp.1) (hc : T.card = S.card) (j : Fin S.card),
            (eR (S.orderIsoOfFin rfl j).1).1 = (T.orderIsoOfFin hc j).1 := by
          intro S T hST hT hc j
          let f : Fin S.card ≃o ↥T :=
            { toFun := fun x => ⟨(eR (S.orderIsoOfFin rfl x).1).1, (hST _).mp (S.orderIsoOfFin rfl x).2⟩
              invFun := fun y => (S.orderIsoOfFin rfl).symm
                ⟨eR.symm ⟨y.1, hT y.2⟩, (hST _).mpr (by simpa [eR] using y.2)⟩
              left_inv := fun x => by
                apply (S.orderIsoOfFin rfl).injective; apply Subtype.ext; apply eR.injective
                simp [eR, OrderIso.apply_symm_apply]
              right_inv := fun y => by simp [eR, OrderIso.apply_symm_apply]
              map_rel_iff' := fun {a b} => by
                change (eR (S.orderIsoOfFin rfl a).1).1 ≤ (eR (S.orderIsoOfFin rfl b).1).1 ↔ a ≤ b
                exact (eR.map_rel_iff).trans (S.orderIsoOfFin rfl).map_rel_iff }
          have hf : f = T.orderIsoOfFin hc := by
            let g : Fin S.card ≃o Fin S.card := f.trans (T.orderIsoOfFin hc).symm
            have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
            ext x
            have := congrArg (fun q : Fin S.card ≃o Fin S.card => (T.orderIsoOfFin hc (q x)).1) hg
            simpa [g] using this
          exact congrArg (fun q : Fin S.card ≃o ↥T => (q j).1) hf
        have hC_sub : C ⊆ resSet wp.1 := by rw [hres_union]; exact Finset.subset_union_right
        have hC_iff : ∀ a : Fin r, a ∈ (relSet w).1 ↔ (eR a).1 ∈ C := fun a => by
          simp [relSet, C, classSet, eR]
        have h1 := heR_ord (relSet w).1 C hC_iff hC_sub hCcard ((finCongr hCcard).permCongr (inducedPerm C σ) i)
        rw [h1]
        have h2 : (C.orderIsoOfFin hCcard ((finCongr hCcard).permCongr (inducedPerm C σ) i)).1 =
            σ ((preimageSet σ C).orderIsoOfFin (card_preimageSet σ C) (finCongr hCcard.symm i)).1 := by
          have hcast : ∀ (k : Fin C.card), (C.orderIsoOfFin hCcard (finCongr hCcard k)).1 = (C.orderIsoOfFin rfl k).1 := by
            intro k; cases hCcard; rfl
          simp only [Equiv.permCongr_apply]
          rw [hcast, inducedPerm_apply]
        rw [h2]; congr 1
        -- Same monotone correspondence for `eR'` between `preimageSet πR (relSet w).1` and `preimageSet σ C`!
        let C' := preimageSet σ C
        have hC'_sub : C' ⊆ resSet (compStepWord wp σ).1 := by
          rw [resSet_comp]; exact fun t ht => (mem_preimageSet σ _ t).mpr (hC_sub ((mem_preimageSet σ C t).mp ht))
        have hC'_iff : ∀ a : Fin r, a ∈ preimageSet πR (relSet w).1 ↔ (eR' a).1 ∈ C' := fun a => by
          rw [mem_preimageSet, hC_iff, hπR_apply, mem_preimageSet]
        have heR'_ord : ∀ (S : Finset (Fin r)) (T : Finset (Fin N)) (hST : ∀ a, a ∈ S ↔ (eR' a).1 ∈ T)
            (hT : T ⊆ resSet (compStepWord wp σ).1) (hc : T.card = S.card) (j : Fin S.card),
            (eR' (S.orderIsoOfFin rfl j).1).1 = (T.orderIsoOfFin hc j).1 := by
          intro S T hST hT hc j
          let f : Fin S.card ≃o ↥T :=
            { toFun := fun x => ⟨(eR' (S.orderIsoOfFin rfl x).1).1, (hST _).mp (S.orderIsoOfFin rfl x).2⟩
              invFun := fun y => (S.orderIsoOfFin rfl).symm
                ⟨eR'.symm ⟨y.1, hT y.2⟩, (hST _).mpr (by simpa [eR'] using y.2)⟩
              left_inv := fun x => by
                apply (S.orderIsoOfFin rfl).injective; apply Subtype.ext; apply eR'.injective
                simp [eR', OrderIso.apply_symm_apply]
              right_inv := fun y => by simp [eR', OrderIso.apply_symm_apply]
              map_rel_iff' := fun {a b} => by
                change (eR' (S.orderIsoOfFin rfl a).1).1 ≤ (eR' (S.orderIsoOfFin rfl b).1).1 ↔ a ≤ b
                exact (eR'.map_rel_iff).trans (S.orderIsoOfFin rfl).map_rel_iff }
          have hf : f = T.orderIsoOfFin hc := by
            let g : Fin S.card ≃o Fin S.card := f.trans (T.orderIsoOfFin hc).symm
            have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
            ext x
            have := congrArg (fun q : Fin S.card ≃o Fin S.card => (T.orderIsoOfFin hc (q x)).1) hg
            simpa [g] using this
          exact congrArg (fun q : Fin S.card ≃o ↥T => (q j).1) hf
        have h3 := heR'_ord (preimageSet πR (relSet w).1) C' hC'_iff hC'_sub
          (by rw [card_preimageSet, card_preimageSet, hCcard]) (finCongr (card_preimageSet πR (relSet w).1).symm i)
        have h3L : ((preimageSet πR (relSet w).1).orderIsoOfFin (card_preimageSet πR (relSet w).1) i).1 =
            ((preimageSet πR (relSet w).1).orderIsoOfFin rfl (finCongr (card_preimageSet πR (relSet w).1).symm i)).1 := by
          have := card_preimageSet πR (relSet w).1; cases this; rfl
        rw [h3L, h3]
        have hhelp : ∀ (h1 : C'.card = (preimageSet πR (relSet w).1).card) (h2 : C'.card = C.card),
            (C'.orderIsoOfFin h1 (finCongr (card_preimageSet πR (relSet w).1).symm i)).1 =
            (C'.orderIsoOfFin h2 (finCongr hCcard.symm i)).1 := by
          intro h1 h2; cases h1; cases h2; congr 1; ext; rfl
        exact hhelp _ _
      rw [heq, Perm.sign_permCongr]
    -- Similarly, `inducedPerm (relSet w).1ᶜ πR` (conjugated to `Fin r'`) equals `inducedPerm (resSet w) σ`!
    have hperm_res : (finCongr (by have := Finset.card_compl (relSet w).1; rw [Fintype.card_fin, (relSet w).2] at this; omega : (relSet w).1ᶜ.card = r')).permCongr
        (inducedPerm (relSet w).1ᶜ πR) =
        (finCongr (card_resSet_eq hsum' w)).permCongr (inducedPerm (resSet w.1) σ) := by
      have hRc : (relSet w).1ᶜ.card = r' := by
        have := Finset.card_compl (relSet w).1; rw [Fintype.card_fin, (relSet w).2] at this; omega
      have hR_sub : resSet w.1 ⊆ resSet wp.1 := by rw [hres_union]; exact Finset.subset_union_left
      have hR_iff : ∀ a : Fin r, a ∈ (relSet w).1ᶜ ↔ (eR a).1 ∈ resSet w.1 := fun a => by
        have hmem := (eR a).2
        rw [hres_union, Finset.mem_union] at hmem
        simp only [Finset.mem_compl, relSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hnot
          rcases hmem with hr | hc
          · exact hr
          · exact absurd (Finset.mem_filter.mp hc).2 hnot
        · intro hr heq
          have h1 := (Finset.mem_filter.mp hr).2
          rw [h1] at heq; exact Option.noConfusion heq
      have hR'_sub : preimageSet σ (resSet w.1) ⊆ resSet (compStepWord wp σ).1 := by
        rw [resSet_comp]; exact fun t ht => (mem_preimageSet σ _ t).mpr (hR_sub ((mem_preimageSet σ _ t).mp ht))
      have hR'_iff : ∀ a : Fin r, a ∈ preimageSet πR (relSet w).1ᶜ ↔ (eR' a).1 ∈ preimageSet σ (resSet w.1) := fun a => by
        rw [mem_preimageSet, hR_iff, hπR_apply, mem_preimageSet]
      have heR_ord : ∀ (S : Finset (Fin r)) (T : Finset (Fin N)) (hST : ∀ a, a ∈ S ↔ (eR a).1 ∈ T)
          (hT : T ⊆ resSet wp.1) (hc : T.card = S.card) (j : Fin S.card),
          (eR (S.orderIsoOfFin rfl j).1).1 = (T.orderIsoOfFin hc j).1 := by
        intro S T hST hT hc j
        let f : Fin S.card ≃o ↥T :=
          { toFun := fun x => ⟨(eR (S.orderIsoOfFin rfl x).1).1, (hST _).mp (S.orderIsoOfFin rfl x).2⟩
            invFun := fun y => (S.orderIsoOfFin rfl).symm
              ⟨eR.symm ⟨y.1, hT y.2⟩, (hST _).mpr (by simpa [eR] using y.2)⟩
            left_inv := fun x => by
              apply (S.orderIsoOfFin rfl).injective; apply Subtype.ext; apply eR.injective
              simp [eR, OrderIso.apply_symm_apply]
            right_inv := fun y => by simp [eR, OrderIso.apply_symm_apply]
            map_rel_iff' := fun {a b} => (eR.map_rel_iff).trans (S.orderIsoOfFin rfl).map_rel_iff }
        have hf : f = T.orderIsoOfFin hc := by
          let g : Fin S.card ≃o Fin S.card := f.trans (T.orderIsoOfFin hc).symm
          have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
          ext x
          have := congrArg (fun q : Fin S.card ≃o Fin S.card => (T.orderIsoOfFin hc (q x)).1) hg
          simpa [g] using this
        exact congrArg (fun q : Fin S.card ≃o ↥T => (q j).1) hf
      have heR'_ord : ∀ (S : Finset (Fin r)) (T : Finset (Fin N)) (hST : ∀ a, a ∈ S ↔ (eR' a).1 ∈ T)
          (hT : T ⊆ resSet (compStepWord wp σ).1) (hc : T.card = S.card) (j : Fin S.card),
          (eR' (S.orderIsoOfFin rfl j).1).1 = (T.orderIsoOfFin hc j).1 := by
        intro S T hST hT hc j
        let f : Fin S.card ≃o ↥T :=
          { toFun := fun x => ⟨(eR' (S.orderIsoOfFin rfl x).1).1, (hST _).mp (S.orderIsoOfFin rfl x).2⟩
            invFun := fun y => (S.orderIsoOfFin rfl).symm
              ⟨eR'.symm ⟨y.1, hT y.2⟩, (hST _).mpr (by simpa [eR'] using y.2)⟩
            left_inv := fun x => by
              apply (S.orderIsoOfFin rfl).injective; apply Subtype.ext; apply eR'.injective
              simp [eR', OrderIso.apply_symm_apply]
            right_inv := fun y => by simp [eR', OrderIso.apply_symm_apply]
            map_rel_iff' := fun {a b} => (eR'.map_rel_iff).trans (S.orderIsoOfFin rfl).map_rel_iff }
        have hf : f = T.orderIsoOfFin hc := by
          let g : Fin S.card ≃o Fin S.card := f.trans (T.orderIsoOfFin hc).symm
          have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
          ext x
          have := congrArg (fun q : Fin S.card ≃o Fin S.card => (T.orderIsoOfFin hc (q x)).1) hg
          simpa [g] using this
        exact congrArg (fun q : Fin S.card ≃o ↥T => (q j).1) hf
      apply Equiv.ext; intro i
      apply ((resSet w.1).orderIsoOfFin (card_resSet_eq hsum' w)).injective; apply Subtype.ext
      have hLHS : ((resSet w.1).orderIsoOfFin (card_resSet_eq hsum' w)
          ((finCongr hRc).permCongr (inducedPerm (relSet w).1ᶜ πR) i)).1 =
          σ ((preimageSet σ (resSet w.1)).orderIsoOfFin (by rw [card_preimageSet]; exact card_resSet_eq hsum' w) i).1 := by
        have h1 := heR_ord (relSet w).1ᶜ (resSet w.1) hR_iff hR_sub
          (by rw [hRc, card_resSet_eq hsum' w]) (inducedPerm (relSet w).1ᶜ πR (finCongr hRc.symm i))
        have hcast1 : ((resSet w.1).orderIsoOfFin (card_resSet_eq hsum' w)
            ((finCongr hRc).permCongr (inducedPerm (relSet w).1ᶜ πR) i)).1 =
            ((resSet w.1).orderIsoOfFin (by rw [hRc, card_resSet_eq hsum' w])
              (inducedPerm (relSet w).1ᶜ πR (finCongr hRc.symm i))).1 := by
          have := card_resSet_eq hsum' w; cases this; cases hRc; rfl
        rw [hcast1, ← h1, inducedPerm_apply, hπR_apply]
        congr 1
        have h2 := heR'_ord (preimageSet πR (relSet w).1ᶜ) (preimageSet σ (resSet w.1)) hR'_iff hR'_sub
          (by rw [card_preimageSet, card_preimageSet, hRc, card_resSet_eq hsum' w])
          (finCongr (card_preimageSet πR (relSet w).1ᶜ).symm (finCongr hRc.symm i))
        have hcast2 : ((preimageSet πR (relSet w).1ᶜ).orderIsoOfFin (card_preimageSet πR (relSet w).1ᶜ)
            (finCongr hRc.symm i)).1 =
            ((preimageSet πR (relSet w).1ᶜ).orderIsoOfFin rfl
              (finCongr (card_preimageSet πR (relSet w).1ᶜ).symm (finCongr hRc.symm i))).1 := by
          have := card_preimageSet πR (relSet w).1ᶜ; cases this; rfl
        rw [hcast2, h2]
        have hhelp : ∀ (hc1 : (preimageSet σ (resSet w.1)).card = (preimageSet πR (relSet w).1ᶜ).card)
            (hc2 : (preimageSet σ (resSet w.1)).card = r'),
            ((preimageSet σ (resSet w.1)).orderIsoOfFin hc1
              (finCongr (card_preimageSet πR (relSet w).1ᶜ).symm (finCongr hRc.symm i))).1 =
            ((preimageSet σ (resSet w.1)).orderIsoOfFin hc2 i).1 := by
          intro hc1 hc2; cases hc1; cases hc2; congr 1; ext; rfl
        exact hhelp _ _
      have hRHS : ((resSet w.1).orderIsoOfFin (card_resSet_eq hsum' w)
          ((finCongr (card_resSet_eq hsum' w)).permCongr (inducedPerm (resSet w.1) σ) i)).1 =
          σ ((preimageSet σ (resSet w.1)).orderIsoOfFin (by rw [card_preimageSet]; exact card_resSet_eq hsum' w) i).1 := by
        have hcast : ((resSet w.1).orderIsoOfFin (card_resSet_eq hsum' w)
            ((finCongr (card_resSet_eq hsum' w)).permCongr (inducedPerm (resSet w.1) σ) i)).1 =
            ((resSet w.1).orderIsoOfFin rfl
              (inducedPerm (resSet w.1) σ (finCongr (card_resSet_eq hsum' w).symm i))).1 := by
          have := card_resSet_eq hsum' w; cases this; rfl
        rw [hcast, inducedPerm_apply]
        congr 1
        have := card_resSet_eq hsum' w; cases this; rfl
      rw [hLHS, hRHS]
    -- Finally combine the signs via `mergePerm_sign_mul`!
    have hsign_tot : crossSign w * ((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
        (if decide (k < h) then ((Perm.sign (inducedPerm (relSet w).1 πR) : ℤ) : ℂ) else 1) =
        ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) * crossSign (compStepWord w σ) := by
      rw [hsign_new]
      by_cases hkh : k < h
      · simp only [crossSign, ite_eq_left hkh, decide_true, ↓reduceIte]
        have hm := mergePerm_sign_mul (hdisj_odd w) σ
        -- Match `oddSet h wp.1 ∪ classSet w (some (Fin.last k)) = oddSet h w.1` and preimage with `compStepWord w σ`!
        have hU : oddSet h wp.1 ∪ classSet w.1 (some (Fin.last k)) = oddSet h w.1 := by
          rw [hodd_split w, ite_eq_left hkh]
        have hpreA : preimageSet σ (oddSet h wp.1) = oddSet h (dropLast (compStepWord w σ)).1 := by
          rw [hdrop_comp, ← oddSet_comp]
        have hpreB : preimageSet σ (classSet w.1 (some (Fin.last k))) =
            classSet (compStepWord w σ).1 (some (Fin.last k)) := (classSet_comp w.1 σ _).symm
        have hm_sign : Perm.sign (mergePerm (preimageSet_disjoint σ (hdisj_odd w))) =
            Perm.sign (mergePerm (hdisj_odd (compStepWord w σ))) := by
          have hhelp : ∀ (A₁ A₂ B₁ B₂ : Finset (Fin N)) (hA : A₁ = A₂) (hB : B₁ = B₂)
              (hd1 : Disjoint A₁ B₁) (hd2 : Disjoint A₂ B₂),
              Perm.sign (mergePerm hd1) = Perm.sign (mergePerm hd2) := by
            rintro _ _ _ _ rfl rfl _ _; rfl
          exact hhelp _ _ _ _ hpreA hpreB _ _
        have hU_sign : Perm.sign (inducedPerm (oddSet h wp.1 ∪ classSet w.1 (some (Fin.last k))) σ) =
            Perm.sign (inducedPerm (oddSet h w.1) σ) := by
          have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y),
              Perm.sign (inducedPerm X σ) = Perm.sign (inducedPerm Y σ) := by rintro _ _ rfl; rfl
          exact hhelp _ _ hU
        rw [hU_sign, hm_sign] at hm
        -- `s1 * sU * s2 = sA * sB`, and `s1² = s2² = 1` gives `s1 * sA * sB = sU * s2`!
        have hmC : ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) *
            ((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
            ((Perm.sign (mergePerm (hdisj_odd (compStepWord w σ))) : ℤ) : ℂ) =
            ((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
            ((Perm.sign (inducedPerm (classSet w.1 (some (Fin.last k))) σ) : ℤ) : ℂ) := by
          have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hm
          simpa only [Units.val_mul, Int.cast_mul] using this
        have hs1 : ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) *
            ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Perm.sign (mergePerm (hdisj_odd w))) with hs | hs <;> simp [hs]
        calc
          ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) *
              ((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
              ((Perm.sign (inducedPerm (classSet w.1 (some (Fin.last k))) σ) : ℤ) : ℂ)
              = ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) *
                (((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
                  ((Perm.sign (inducedPerm (classSet w.1 (some (Fin.last k))) σ) : ℤ) : ℂ)) := by ring
          _ = (((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ) *
                ((Perm.sign (mergePerm (hdisj_odd w)) : ℤ) : ℂ)) *
              (((Perm.sign (inducedPerm (oddSet h w.1) σ) : ℤ) : ℂ) *
                ((Perm.sign (mergePerm (hdisj_odd (compStepWord w σ))) : ℤ) : ℂ)) := by rw [← hmC]; ring
          _ = _ := by rw [hs1, one_mul]
      · simp only [crossSign, ite_eq_right hkh, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
        have hodd_eq : oddSet h wp.1 = oddSet h w.1 := by rw [hodd_split w, ite_eq_right hkh]
        have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y),
            Perm.sign (inducedPerm X σ) = Perm.sign (inducedPerm Y σ) := by rintro _ _ rfl; rfl
        rw [hhelp _ _ hodd_eq]
    -- Assemble!
    rw [hperm_res]
    have hrel_sub : (⟨preimageSet πR (relSet w).1, (card_preimageSet πR (relSet w).1).trans (relSet w).2⟩ :
        {A : Finset (Fin r) // A.card = m}) = relSet (compStepWord w σ) := Subtype.ext hrel_pre
    rw [hrel_sub]
    have hfun_eq : (fun U => F (compStepWord wp σ, U)) = (fun U => F (dropLast (compStepWord w σ), U)) := by
      funext U; rw [hdrop_comp]
    rw [hfun_eq]
    dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U₀ _ => ?_
    calc
      crossSign w * (((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
          ((if decide (k < h) then ((Perm.sign (inducedPerm (relSet w).1 πR) : ℤ) : ℂ) else 1) *
            (yMatN ν' ((finCongr (card_resSet_eq hsum' w)).permCongr (inducedPerm (resSet w.1) σ)) T' U₀ *
              Φ (fun U => F (dropLast (compStepWord w σ), U)) (relSet (compStepWord w σ), U₀))))
          = (crossSign w * ((Perm.sign (inducedPerm (oddSet h wp.1) σ) : ℤ) : ℂ) *
              (if decide (k < h) then ((Perm.sign (inducedPerm (relSet w).1 πR) : ℤ) : ℂ) else 1)) *
            (yMatN ν' ((finCongr (card_resSet_eq hsum' w)).permCongr (inducedPerm (resSet w.1) σ)) T' U₀ *
              Φ (fun U => F (dropLast (compStepWord w σ), U)) (relSet (compStepWord w σ), U₀)) := by ring
      _ = _ := by rw [hsign_tot]; ring
  · -- Fiber locality!
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have heq : (fun T => F (dropLast w, T)) = (fun T => G (dropLast w, T)) := funext hFG
    rw [heq]

/-- Full `2h`-step `S_N`-equivariant isometry from `SYT μ` into the signed model
`StepSpace N (2 * h) (peelPop μ.1 h) (peelDiag μ.1 h (2 * h))`, together with the
intermediate conditional-type factorization at every step `k ≤ 2 * h`! -/
theorem exists_iterSignedEmbed {N : ℕ} (μ : YDiag N) (h : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * h),
      let popK : Fin k → ℕ := fun l => peelPop μ.1 h ⟨l.val, by omega⟩
      let τK : YDiag (peelDiag μ.1 h k).cells.card := ⟨peelDiag μ.1 h k, rfl⟩
      have hsumK : τK.1.cells.card + ∑ l : Fin k, popK l = N := by
        rw [← μ.2]; exact peelDiag_card_add_sum μ.1 h k hk
      ∃ E : (SYT μ.1 → ℂ) →ₗ[ℂ] StepSpace N k popK τK.1,
        (∀ u v, ∑ p, conj (E u p) * E v p = ∑ T, conj (u T) * v T) ∧
        (∀ (σ : Perm (Fin N)) (v), E (yMatN μ σ *ᵥ v) = stepAct h hsumK σ (E v)) := by
  intro k
  induction k with
  | zero =>
    intro hk popK τK hsumK
    have hdiag0 : τK.1 = μ.1 := peelDiag_zero μ.1 h
    let eT : SYT μ.1 ≃ SYT τK.1 := Equiv.cast (by rw [hdiag0])
    let E : (SYT μ.1 → ℂ) →ₗ[ℂ] StepSpace N 0 popK τK.1 :=
      { toFun := fun v p => v (eT.symm p.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨E, fun u v => ?_, fun σ v => ?_⟩
    · rw [Fintype.sum_prod_type]
      let w0 : StepWord N 0 popK := ⟨fun _ => none, fun l => Fin.elim0 l⟩
      rw [Finset.sum_eq_single w0]
      · exact Fintype.sum_equiv eT.symm _ _ fun _ => rfl
      · intro w _ hne; exfalso; apply hne
        apply Subtype.ext; funext t
        cases hw : w.1 t with
        | none => rfl
        | some l => exact Fin.elim0 l
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    · funext ⟨w, T⟩
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk, stepAct, MonoidHom.coe_mk, OneHom.coe_mk]
      have hodd0 : oddSet h w.1 = ∅ := by
        ext t; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        cases hw : w.1 t with
        | none => simp [isOddClass]
        | some l => exact Fin.elim0 l
      have hres0 : resSet w.1 = Finset.univ := by
        ext t; simp only [resSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases hw : w.1 t with
        | none => rfl
        | some l => exact Fin.elim0 l
      have hsgn0 : Perm.sign (inducedPerm (oddSet h w.1) σ) = 1 := by
        have h1 : inducedPerm (oddSet h w.1) σ = 1 := (inducedPerm_of_fix _ σ (fun t ht => by rw [hodd0] at ht; exact absurd ht (Finset.notMem_empty t))).2
        rw [h1, map_one]
      rw [hsgn0, Units.val_one, Int.cast_one, one_mul]
      have hperm0 : (finCongr (card_resSet_eq hsumK w)).permCongr (inducedPerm (resSet w.1) σ) =
          (finCongr (by rw [hdiag0, μ.2])).permCongr σ := by
        apply Equiv.ext; intro i
        have hord : ∀ (X : Finset (Fin N)) (hX : X = Finset.univ) (hc : X.card = N) (j : Fin N),
            (X.orderIsoOfFin hc j).1 = j := by
          rintro X rfl _ j
          let g : Fin N ≃o Fin N :=
            { toFun := fun a => (Finset.univ.orderIsoOfFin (by simp) a).1
              invFun := fun a => (Finset.univ.orderIsoOfFin (by simp)).symm ⟨a, Finset.mem_univ a⟩
              left_inv := fun a => by simp
              right_inv := fun a => by simp
              map_rel_iff' := fun {a b} => (Finset.univ.orderIsoOfFin (by simp)).map_rel_iff' }
          exact congrArg (fun e : Fin N ≃o Fin N => e j) (Subsingleton.elim g (OrderIso.refl _))
        have hcardN : (resSet w.1).card = N := by rw [hres0, Finset.card_univ, Fintype.card_fin]
        have hpreU : preimageSet σ (resSet w.1) = Finset.univ := by rw [hres0, preimageSet_univ]
        have hev := inducedPerm_apply (resSet w.1) σ (finCongr (card_resSet_eq hsumK w).symm i)
        have hL : ((resSet w.1).orderIsoOfFin rfl (inducedPerm (resSet w.1) σ
            (finCongr (card_resSet_eq hsumK w).symm i))).1 =
            finCongr (by rw [hdiag0, μ.2] : τK.1.cells.card = N)
              ((finCongr (card_resSet_eq hsumK w)).permCongr (inducedPerm (resSet w.1) σ) i) := by
          have h1 := hord (resSet w.1) hres0 hcardN
          have h2 : ((resSet w.1).orderIsoOfFin rfl (inducedPerm (resSet w.1) σ
              (finCongr (card_resSet_eq hsumK w).symm i))).1 =
              ((resSet w.1).orderIsoOfFin hcardN (finCongr hcardN (inducedPerm (resSet w.1) σ
                (finCongr (card_resSet_eq hsumK w).symm i)))).1 := by
            cases hcardN; rfl
          rw [h2, h1]; ext; simp
        have hR : ((preimageSet σ (resSet w.1)).orderIsoOfFin (card_preimageSet σ (resSet w.1))
            (finCongr (card_resSet_eq hsumK w).symm i)).1 =
            finCongr (by rw [hdiag0, μ.2] : τK.1.cells.card = N) i := by
          have h1 := hord (preimageSet σ (resSet w.1)) hpreU (by rw [card_preimageSet, hcardN])
          have h2 : ((preimageSet σ (resSet w.1)).orderIsoOfFin (card_preimageSet σ (resSet w.1))
              (finCongr (card_resSet_eq hsumK w).symm i)).1 =
              ((preimageSet σ (resSet w.1)).orderIsoOfFin (by rw [card_preimageSet, hcardN])
                (finCongr (by rw [hdiag0, μ.2]) i)).1 := by
            cases hcardN; congr 1; ext; simp
          rw [h2, h1]
        rw [hL, hR] at hev
        apply (finCongr (by rw [hdiag0, μ.2] : τK.1.cells.card = N)).injective
        simpa [Equiv.permCongr_apply] using hev
      rw [hperm0, Matrix.mulVec, dotProduct]
      refine (Fintype.sum_equiv eT
        (fun U => yMatN μ σ (eT.symm T) U * v U)
        (fun U => yMatN τK ((finCongr (by rw [hdiag0, μ.2])).permCongr σ) T U * v (eT.symm U))
        fun U => ?_)
      congr 1
      · have hhelp : ∀ (γ : YoungDiagram) (hγ : γ = μ.1) (hc : γ.cells.card = N)
            (T' : SYT γ) (U' : SYT μ.1),
            yMatN μ σ ((Equiv.cast (by rw [hγ])).symm T') U' =
            yMatN ⟨γ, rfl⟩ ((finCongr hc).permCongr σ) T' (Equiv.cast (by rw [hγ]) U') := by
          rintro _ rfl hc T' U'
          have hμ2 : μ.1.cells.card = N := μ.2
          subst hμ2
          rfl
        exact hhelp τK.1 hdiag0 (by rw [hdiag0, μ.2]) T U
      · simp
  | succ k ih =>
    intro hk popK τK hsumK
    obtain ⟨Eprev, hE_iso, hE_equiv⟩ := ih (by omega)
    let τPrev : YDiag (peelDiag μ.1 h k).cells.card := ⟨peelDiag μ.1 h k, rfl⟩
    have hrm : τK.1.cells.card + peelPop μ.1 h ⟨k, by omega⟩ = τPrev.1.cells.card :=
      peelDiag_step_card μ.1 h ⟨k, by omega⟩
    have hνν : τK.1 ≤ τPrev.1 := peelDiag_step_le μ.1 h k
    have hstrip : if decide (k < h) then IsVertStrip τK.1 τPrev.1 else IsHorizStrip τK.1 τPrev.1 := by
      by_cases hkh : k < h
      · simp only [decide_eq_true hkh, ↓reduceIte]; exact peelDiag_step_vert μ.1 hkh
      · simp only [decide_eq_false hkh, Bool.false_eq_true, ↓reduceIte]; exact peelDiag_step_horiz μ.1 (not_lt.mp hkh)
    have hsumPrev : τPrev.1.cells.card + ∑ l : Fin k, popK l.castSucc = N := by
      rw [← μ.2]; exact peelDiag_card_add_sum μ.1 h k (by omega)
    obtain ⟨L, hL_iso, hL_equiv, _⟩ :=
      exists_stepLift (N := N) (h := h) (k := k) (pop := popK) (by omega) rfl hrm hsumPrev hνν hstrip
    refine ⟨L.comp Eprev, fun u v => ?_, fun σ v => ?_⟩
    · exact (hL_iso (Eprev u) (Eprev v)).trans (hE_iso u v)
    · simp only [LinearMap.comp_apply, hE_equiv σ v, hL_equiv σ (Eprev v)]

end SignedSpaceDef

/-! ## Section 5: Class Interaction Operators `C_{lu}` and Exact Eq. (7) -/

section ClassInteractions

variable {N h r : ℕ} {pop : Fin (2 * h) → ℕ} {τ : YDiag r}

/-- Population of any class `c : StepClass (2 * h)` (`pop l` for `some l`, `r` for `none`). -/
def classPop (pop : Fin (2 * h) → ℕ) (r : ℕ) : StepClass (2 * h) → ℕ
  | some l => pop l
  | none => r

/-- Ordering on classes: ordinary letters `0 < 1 < ... < 2h - 1` precede residual `none`. -/
def classLt {k : ℕ} : StepClass k → StepClass k → Prop
  | some a, some b => a.val < b.val
  | some _, none => True
  | none, _ => False

/-- Self-adjoint class interaction operator `C_{lu}` summing all transpositions between positions
carrying class `l` and positions carrying class `u` (for `l ≠ u`). -/
def classInter (hsum : r + ∑ l : Fin (2 * h), pop l = N)
    (l u : StepClass (2 * h)) :
    StepSpace N (2 * h) pop τ.1 →ₗ[ℂ] StepSpace N (2 * h) pop τ.1 where
  toFun F p :=
    ∑ a : Fin N, ∑ b : Fin N,
      if p.1.1 a = l ∧ p.1.1 b = u then stepAct h hsum (Equiv.swap a b) F p else 0
  map_add' F G := by
    funext p; simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  map_smul' c F := by
    funext p; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-- `classInter l u` is Hermitian (self-adjoint) for `l ≠ u`! -/
theorem classInter_selfAdjoint (hsum : r + ∑ l : Fin (2 * h), pop l = N)
    {l u : StepClass (2 * h)} (hne : l ≠ u) (F G : StepSpace N (2 * h) pop τ.1) :
    ∑ p, conj (F p) * classInter hsum l u G p =
      ∑ p, conj (classInter hsum l u F p) * G p := by
  have hL : ∑ p, conj (F p) * classInter hsum l u G p =
      ∑ a : Fin N, ∑ b : Fin N,
        ∑ p : StepBasis N (2 * h) pop τ.1,
          if p.1.1 a = l ∧ p.1.1 b = u then conj (F p) * stepAct h hsum (Equiv.swap a b) G p else 0 := by
    simp only [classInter, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hR : ∑ p, conj (classInter hsum l u F p) * G p =
      ∑ a : Fin N, ∑ b : Fin N,
        ∑ p : StepBasis N (2 * h) pop τ.1,
          if p.1.1 a = l ∧ p.1.1 b = u then conj (stepAct h hsum (Equiv.swap a b) F p) * G p else 0 := by
    simp only [classInter, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_mul, apply_ite conj,
      map_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hL, hR]
  -- Swap `(a, b) ↦ (b, a)` on RHS and apply `stepAct_unitary` to `swap a b`!
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  -- Notice `swap b a = swap a b`, and applying `stepAct (swap a b)` to the indicator-masked `F`
  -- maps `{w | w a = l ∧ w b = u}` to `{w | w b = l ∧ w a = u}`!
  let F' : StepSpace N (2 * h) pop τ.1 := fun p => if p.1.1 a = l ∧ p.1.1 b = u then F p else 0
  have h1 : (∑ p, if p.1.1 a = l ∧ p.1.1 b = u then conj (F p) * stepAct h hsum (Equiv.swap a b) G p else 0) =
      ∑ p, conj (F' p) * stepAct h hsum (Equiv.swap a b) G p :=
    Finset.sum_congr rfl fun p _ => by by_cases hp : p.1.1 a = l ∧ p.1.1 b = u <;> simp [F', hp]
  rw [h1, ← stepAct_unitary h hsum (Equiv.swap a b) F' (stepAct h hsum (Equiv.swap a b) G)]
  have hsq : stepAct h hsum (Equiv.swap a b) (stepAct h hsum (Equiv.swap a b) G) = G := by
    change (stepAct h hsum (Equiv.swap a b) * stepAct h hsum (Equiv.swap a b)) G = G
    rw [← map_mul, Equiv.swap_mul_self, map_one]; rfl
  rw [hsq]
  refine Finset.sum_congr rfl fun ⟨w, T⟩ _ => ?_
  rw [Equiv.swap_comm b a]
  have hiff : ((compStepWord w (Equiv.swap a b)).1 a = l ∧ (compStepWord w (Equiv.swap a b)).1 b = u) ↔
      (w.1 b = l ∧ w.1 a = u) := by simp [compStepWord]
  by_cases hp : w.1 b = l ∧ w.1 a = u
  · rw [ite_eq_left hp]
    congr 2
    dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, F']
    simp only [hiff.mpr hp, ite_true]
  · rw [ite_eq_right hp]
    have h0 : stepAct h hsum (Equiv.swap a b) F' (w, T) = 0 := by
      dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, F']
      simp [mt hiff.mp hp]
    rw [h0, map_zero, zero_mul]

/-- Central transposition sum on a subset `U ⊆ Fin N` in any representation `ρ` of `Perm (Fin N)`. -/
def subsetTranspSum {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (U : Finset (Fin N)) : W →ₗ[ℂ] W :=
  ∑ a ∈ U, ∑ b ∈ U, if a < b then ρ (Equiv.swap a b) else 0

/-- Embed `Perm (Fin U.card)` into `Perm (Fin N)` fixing `Uᶜ` via `U.orderIsoOfFin rfl`! -/
def embedSubset {N : ℕ} (U : Finset (Fin N)) : Perm (Fin U.card) →* Perm (Fin N) where
  toFun π :=
    { toFun := fun t => if ht : t ∈ U then (U.orderIsoOfFin rfl (π ((U.orderIsoOfFin rfl).symm ⟨t, ht⟩))).1 else t
      invFun := fun t => if ht : t ∈ U then (U.orderIsoOfFin rfl (π⁻¹ ((U.orderIsoOfFin rfl).symm ⟨t, ht⟩))).1 else t
      left_inv := fun t => by
        by_cases ht : t ∈ U
        · simp [dite_eq_left ht, (U.orderIsoOfFin rfl _).2]
        · simp [dite_eq_right ht]
      right_inv := fun t => by
        by_cases ht : t ∈ U
        · simp [dite_eq_left ht, (U.orderIsoOfFin rfl _).2]
        · simp [dite_eq_right ht] }
  map_one' := by
    ext t; by_cases ht : t ∈ U <;> simp [ht]
  map_mul' σ τ := by
    ext t; by_cases ht : t ∈ U
    · simp [ht, (U.orderIsoOfFin rfl _).2, Perm.mul_apply]
    · simp [ht, Perm.mul_apply]

theorem embedSubset_swap {N : ℕ} (U : Finset (Fin N)) (i j : Fin U.card) :
    embedSubset U (Equiv.swap i j) =
      Equiv.swap (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  ext t
  by_cases ht : t ∈ U
  · simp only [embedSubset, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dite_eq_left ht]
    by_cases h1 : t = (U.orderIsoOfFin rfl i).1
    · have h1' : (U.orderIsoOfFin rfl).symm ⟨t, ht⟩ = i :=
        (U.orderIsoOfFin rfl).injective (by simp [Subtype.ext h1])
      rw [h1', Equiv.swap_apply_left, h1, Equiv.swap_apply_left]
    · by_cases h2 : t = (U.orderIsoOfFin rfl j).1
      · have h2' : (U.orderIsoOfFin rfl).symm ⟨t, ht⟩ = j :=
          (U.orderIsoOfFin rfl).injective (by simp [Subtype.ext h2])
        rw [h2', Equiv.swap_apply_right, h2, Equiv.swap_apply_right]
      · have h1' : (U.orderIsoOfFin rfl).symm ⟨t, ht⟩ ≠ i := fun e => h1 (by rw [← e]; simp)
        have h2' : (U.orderIsoOfFin rfl).symm ⟨t, ht⟩ ≠ j := fun e => h2 (by rw [← e]; simp)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp
  · have h1 : t ≠ (U.orderIsoOfFin rfl i).1 := fun e => ht (e ▸ (U.orderIsoOfFin rfl i).2)
    have h2 : t ≠ (U.orderIsoOfFin rfl j).1 := fun e => ht (e ▸ (U.orderIsoOfFin rfl j).2)
    simp [embedSubset, dite_eq_right ht, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem embedSubset_fix_compl {N : ℕ} (U : Finset (Fin N)) (π : Perm (Fin U.card))
    {t : Fin N} (ht : t ∉ U) : embedSubset U π t = t := by
  simp [embedSubset, dite_eq_right ht]

theorem preimageSet_embedSubset {N : ℕ} (U : Finset (Fin N)) (π : Perm (Fin U.card)) :
    preimageSet (embedSubset U π) U = U := by
  ext t; rw [mem_preimageSet]
  by_cases ht : t ∈ U
  · simp [embedSubset, dite_eq_left ht, (U.orderIsoOfFin rfl _).2, ht]
  · simp [embedSubset, dite_eq_right ht, ht]

theorem inducedPerm_embedSubset {N : ℕ} (U : Finset (Fin N)) (π : Perm (Fin U.card)) :
    inducedPerm U (embedSubset U π) = π := by
  apply Equiv.ext; intro i
  apply (U.orderIsoOfFin rfl).injective; apply Subtype.ext
  rw [inducedPerm_apply]
  have h1 : ((preimageSet (embedSubset U π) U).orderIsoOfFin (card_preimageSet _ U) i).1 =
      (U.orderIsoOfFin rfl i).1 := by
    have hhelp : ∀ (X : Finset (Fin N)) (hX : X = U) (hc : X.card = U.card),
        (X.orderIsoOfFin hc i).1 = (U.orderIsoOfFin rfl i).1 := by rintro _ rfl _; rfl
    exact hhelp _ (preimageSet_embedSubset U π) _
  rw [h1]
  simp [embedSubset, (U.orderIsoOfFin rfl i).2]

/-- On any `S_M` representation `ρ`, the central transposition sum `∑_{i < j} ρ (swap i j)` acts on
the `λ`-isotypic component `centralIdem ρ λ v` as the scalar `(contentSum λ : ℂ)`! -/
theorem totalTransp_on_centralIdem {M : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Perm (Fin M) →* (W →ₗ[ℂ] W)) (λ : YDiag M) :
    (∑ i : Fin M, ∑ j : Fin M, if i < j then ρ (Equiv.swap i j) else 0) * centralIdem ρ λ =
      ((contentSum λ.1 : ℤ) : ℂ) • centralIdem ρ λ := by
  rw [centralIdem_eq_sum_matrixUnit, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 : (∑ i : Fin M, ∑ j : Fin M, if i < j then ρ (Equiv.swap i j) else 0) * matrixUnit ρ λ T T =
      ∑ V : SYT λ.1,
        ((∑ i : Fin M, ∑ j : Fin M, if i < j then yMatN λ (Equiv.swap i j) else 0) V T) •
          matrixUnit ρ λ V T := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul, rho_mul_matrixUnit, Finset.sum_ite_zero]
    rw [Finset.sum_comm]
    have hmove : ∀ i : Fin M,
        ∑ j : Fin M, (if i < j then ∑ V : SYT λ.1, yMatN λ (Equiv.swap i j) V T • matrixUnit ρ λ V T else 0) =
        ∑ V : SYT λ.1, (∑ j : Fin M, if i < j then yMatN λ (Equiv.swap i j) V T else 0) • matrixUnit ρ λ V T := by
      intro i
      have hpt : ∀ j : Fin M,
          (if i < j then ∑ V : SYT λ.1, yMatN λ (Equiv.swap i j) V T • matrixUnit ρ λ V T else 0) =
          ∑ V : SYT λ.1, (if i < j then yMatN λ (Equiv.swap i j) V T else 0) • matrixUnit ρ λ V T := fun j => by
        by_cases h : i < j <;> simp [h]
      simp_rw [hpt]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun V _ => (Finset.sum_smul _ _ _).symm
    have hmove2 : ∑ i : Fin M, ∑ j : Fin M,
        (if i < j then ∑ V : SYT λ.1, yMatN λ (Equiv.swap i j) V T • matrixUnit ρ λ V T else 0) =
        ∑ V : SYT λ.1, (∑ i : Fin M, ∑ j : Fin M, if i < j then yMatN λ (Equiv.swap i j) V T else 0) •
          matrixUnit ρ λ V T := by
      simp_rw [hmove]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun V _ => (Finset.sum_smul _ _ _).symm
    rw [← Finset.sum_comm, hmove2]
    refine Finset.sum_congr rfl fun V _ => ?_
    congr 1; simp only [Matrix.sum_apply, apply_ite (fun A : Matrix (SYT λ.1) (SYT λ.1) ℂ => A V T), Matrix.zero_apply]
  rw [h1]
  -- Evaluate `∑_{i < j} yMatN λ (swap i j) = contentSum λ • 1` via `totalTransp_eq_contentSum`!
  have htot : ∑ i : Fin M, ∑ j : Fin M, (if i < j then yMatN λ (Equiv.swap i j) else 0) =
      ((contentSum λ.1 : ℤ) : ℂ) • (1 : Matrix (SYT λ.1) (SYT λ.1) ℂ) := by
    have hsum : ∑ i : Fin M, ∑ j : Fin M, (if i < j then yMatN λ (Equiv.swap i j) else 0) =
        ∑ k : Fin λ.1.cells.card, jmMat λ.1 k.val k.isLt := by
      rw [Finset.sum_comm]
      refine (Fintype.sum_equiv (finCongr λ.2.symm)
        (fun j => ∑ i : Fin M, if i < j then yMatN λ (Equiv.swap i j) else 0)
        (fun k => jmMat λ.1 k.val k.isLt) fun j => ?_)
      rw [← Finset.sum_filter]
      unfold jmMat yMatN
      refine Finset.sum_bij (fun i hi => ⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (finCongr λ.2.symm j).val → ℕ) h)
      · intro a _; exact ⟨⟨a.val, by have := a.isLt; simp at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simpa using a.isLt)⟩, rfl⟩
      · intro i _; rw [permCongr_swap]; rfl
    rw [hsum, totalTransp_eq_contentSum]
  rw [htot]
  rw [Finset.sum_eq_single T]
  · simp [Matrix.one_apply]
  · intro V _ hV; simp [Matrix.one_apply_ne hV]
  · intro hn; exact (hn (Finset.mem_univ _)).elim

/-- If a vector `v` in a finite-dimensional unitary representation `ρ` of `Perm (Fin M)`
satisfies `centralIdem ρ λ v ≠ 0` and transforms on the last `m` coordinates (`embedRight hrm`)
by `sgn` (`isOdd = true`) or `triv` (`isOdd = false`), and on the first `r` coordinates
(`embedLeft`) lies in the `ν`-isotypic component, then `IsVertStrip ν λ` (resp. `IsHorizStrip ν λ`)! -/
theorem strip_of_isotypic_pieri {M r m : ℕ} (hrm : r + m = M)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Perm (Fin M) →* (W →ₗ[ℂ] W))
    (λ : YDiag M) (ν : YDiag r) (isOdd : Bool)
    {v : W} (hv_ne : centralIdem ρ λ v ≠ 0)
    (hv_L : centralIdem (ρ.comp ⟨embedLeft (by omega : r ≤ M),
        by ext k; unfold embedLeft; by_cases h : k.val < r <;> simp [h],
        fun σ τ => embedLeft_mul _ σ τ⟩) ν v = v)
    (hv_R : ∀ π : Perm (Fin m), ρ (embedRight hrm π) v =
      (if isOdd then ((Perm.sign π : ℤ) : ℂ) else 1) • v) :
    if isOdd then IsVertStrip ν.1 λ.1 else IsHorizStrip ν.1 λ.1 := by
  -- Extract a nonzero `T₀ : SYT λ.1` with `matrixUnit ρ λ T₀ T₀ v ≠ 0`, and map `W` to `SYT λ.1 → ℂ`
  -- by evaluating a linear functional on `matrixUnit ρ λ T₀ U v`!
  -- Actually even simpler: for ANY `U` with `matrixUnit ρ λ U U v ≠ 0`, consider the vector
  -- `w : SYT λ.1 → W := fun T => matrixUnit ρ λ T U v`! Wait: `w` is `W`-valued, and we only need a
  -- `ℂ`-valued vector `z : SkewSYT ν.1 λ.1 → ℂ`! Pick ANY `φ : W →ₗ[ℂ] ℂ` with `φ (matrixUnit ρ λ U U v) ≠ 0`
  -- (by `Module.Dual.exists_ne_zero`? Wait: `W` is a finite-dim space in our uses, OR we just pick a basis!).
  -- Let's make `φ : W →ₗ[ℂ] ℂ` an explicit parameter, OR note `v` in our uses IS a function `ι → ℂ` so
  -- evaluation at a point `p₀` with `(matrixUnit ρ λ U U v) p₀ ≠ 0` IS a `ℂ`-linear functional!
  -- WAIT: for an arbitrary `Module ℂ W`, `∃ φ : W →ₗ[ℂ] ℂ, φ x ≠ 0` follows immediately from `Basis.ofVectorSpace ℂ W`!
  rw [centralIdem_eq_sum_matrixUnit, LinearMap.sum_apply] at hv_ne
  obtain ⟨U, _, hU_ne⟩ : ∃ U ∈ (Finset.univ : Finset (SYT λ.1)), matrixUnit ρ λ U U v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (Finset.sum_eq_zero hall)
  let B := Module.Basis.ofVectorSpace ℂ W
  obtain ⟨idx, hidx⟩ : ∃ idx, B.repr (matrixUnit ρ λ U U v) idx ≠ 0 := by
    by_contra hall; push Not at hall
    apply hU_ne
    apply B.repr.injective
    ext i; simp [hall i]
  let φ : W →ₗ[ℂ] ℂ := B.coord idx
  have hφ_ne : φ (matrixUnit ρ λ U U v) ≠ 0 := hidx
  -- Define `zFull : SYT λ.1 → ℂ := fun T => φ (matrixUnit ρ λ U T v)`!
  -- WAIT: look at `ρ σ * matrixUnit ρ λ T U = ∑ V, yMatN λ σ V T • matrixUnit ρ λ V U`!
  -- Instead put `T` on the RIGHT: `matrixUnit ρ λ U T * ρ σ = ∑ V, yMatN λ σ T V • matrixUnit ρ λ U V`!
  -- Let's verify `matrixUnit ρ λ U T * ρ σ`!
  have hright_mul : ∀ (σ : Perm (Fin M)) (T : SYT λ.1),
      matrixUnit ρ λ U T * ρ σ = ∑ V : SYT λ.1, yMatN λ σ T V • matrixUnit ρ λ U V := by
    intro σ T
    unfold matrixUnit
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp_rw [smul_comm (yMatN λ σ T _) ((Fintype.card (SYT λ.1) : ℂ) / (M.factorial : ℂ))]
    rw [← Finset.smul_sum]
    congr 1
    have h1 : ∑ τ : Perm (Fin M), (conj (yMatN λ τ U T) • ρ τ) * ρ σ =
        ∑ τ' : Perm (Fin M), conj (yMatN λ (τ' * σ⁻¹) U T) • ρ τ' := by
      refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
      change (conj (yMatN λ τ U T) • ρ τ) * ρ σ = conj (yMatN λ (τ * σ * σ⁻¹) U T) • ρ (τ * σ)
      rw [Algebra.smul_mul_assoc, ← map_mul, mul_inv_cancel_right]
    rw [h1]
    have h2 : ∀ τ' : Perm (Fin M),
        conj (yMatN λ (τ' * σ⁻¹) U T) • ρ τ' =
        ∑ V : SYT λ.1, yMatN λ σ T V • (conj (yMatN λ τ' U V) • ρ τ') := by
      intro τ'
      rw [yMatN_mul, yMatN_inv, Matrix.mul_apply, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [map_mul, Matrix.conjTranspose_apply, RCLike.star_def, starRingEnd_self_apply, mul_comm, smul_smul]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => (Finset.smul_sum).symm
  -- Hence `zFull T := φ (matrixUnit ρ λ U T v)` satisfies:
  -- `(yMatN λ σ *ᵥ zFull) T = φ (matrixUnit ρ λ U T (ρ σ v))`!!
  have hz_act : ∀ (σ : Perm (Fin M)) (T : SYT λ.1),
      ∑ V : SYT λ.1, yMatN λ σ T V * φ (matrixUnit ρ λ U V v) =
      φ (matrixUnit ρ λ U T (ρ σ v)) := by
    intro σ T
    have h1 := congrArg (fun f : W →ₗ[ℂ] W => φ (f v)) (hright_mul σ T)
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul] using h1.symm
  -- Check `zFull` is supported ONLY on `(ν, ·, ·)` in `branchEquiv` (because `centralIdem ρ_L ν v = v`)!
  have hz_supp : ∀ (γ : YDiag r) (hγ : γ.1 ≤ λ.1) (T₀ : SYT γ.1) (S : SkewSYT γ.1 λ.1),
      γ ≠ ν → φ (matrixUnit ρ λ U (glue hγ T₀ S) v) = 0 := by
    intro γ hγ T₀ S hne
    have h1 : φ (matrixUnit ρ λ U (glue hγ T₀ S) v) =
        ((Fintype.card (SYT ν.1) : ℂ) / (r.factorial : ℂ)) *
          ∑ τ : Perm (Fin r), conj (charN ν τ) *
            φ (matrixUnit ρ λ U (glue hγ T₀ S) (ρ (embedLeft (by omega : r ≤ M) τ) v)) := by
      conv_lhs => rw [← hv_L]
      unfold centralIdem
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul,
        MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h1]
    have hterm : ∀ τ : Perm (Fin r),
        φ (matrixUnit ρ λ U (glue hγ T₀ S) (ρ (embedLeft (by omega : r ≤ M) τ) v)) =
        ∑ U₀ : SYT γ.1, yMatN γ τ T₀ U₀ * φ (matrixUnit ρ λ U (glue hγ U₀ S) v) := by
      intro τ
      rw [← hz_act (embedLeft (by omega : r ≤ M) τ) (glue hγ T₀ S)]
      refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ M) λ)
        (fun V => yMatN λ (embedLeft (by omega : r ≤ M) τ) (glue hγ T₀ S) V * φ (matrixUnit ρ λ U V v))
        (fun p => yMatN λ (embedLeft (by omega : r ≤ M) τ) (glue hγ T₀ S) (glue p.1.2 p.2.1 p.2.2) *
          φ (matrixUnit ρ λ U (glue p.1.2 p.2.1 p.2.2) v))
        fun V => by simp [branchEquiv]).trans ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨γ, hγ⟩ : { γ' : YDiag r // γ'.1 ≤ λ.1 })]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun U₀ _ => ?_
        rw [Finset.sum_eq_single S]
        · rw [yMatN_embedLeft_glue (by omega : r ≤ M) λ τ γ γ hγ hγ T₀ U₀ S S]; simp
        · intro S' _ hSne; rw [yMatN_embedLeft_glue (by omega : r ≤ M) λ τ γ γ hγ hγ T₀ U₀ S S']; simp [Ne.symm hSne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · rintro ⟨γ', hγ'⟩ _ hγne
        refine Finset.sum_eq_zero fun ⟨U₀, S'⟩ _ => ?_
        rw [yMatN_embedLeft_glue (by omega : r ≤ M) λ τ γ γ' hγ hγ' T₀ U₀ S S']
        simp [show γ ≠ γ' from fun e => hγne (Subtype.ext e.symm)]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun U₀ _ => ?_)
    have horth : ∑ τ : Perm (Fin r), conj (charN ν τ) * (yMatN γ τ T₀ U₀ * φ (matrixUnit ρ λ U (glue hγ U₀ S) v)) = 0 := by
      unfold charN; simp_rw [Matrix.trace, Matrix.diag, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun W _ => ?_
      have hpull : ∑ τ : Perm (Fin r), conj (yMatN ν τ W W) * (yMatN γ τ T₀ U₀ * φ (matrixUnit ρ λ U (glue hγ U₀ S) v)) =
          (∑ τ : Perm (Fin r), yMatN γ τ T₀ U₀ * conj (yMatN ν τ W W)) * φ (matrixUnit ρ λ U (glue hγ U₀ S) v) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, yMatN_orthogonality, dite_eq_right hne, zero_mul]
    exact horth
  -- Since `φ (matrixUnit ρ λ U U v) ≠ 0`, decomposing `U = branchEquiv U` MUST have `γ = ν`, so `ν.1 ≤ λ.1`!
  let bU := branchEquiv (by omega : r ≤ M) λ U
  have hbU_eq : glue bU.1.2 bU.2.1 bU.2.2 = U := (branchEquiv (by omega : r ≤ M) λ).symm_apply_apply U
  have hγ_eq : bU.1.1 = ν := by
    by_contra hne
    have := hz_supp bU.1.1 bU.1.2 bU.2.1 bU.2.2 hne
    rw [hbU_eq] at this
    exact hφ_ne this
  have hνλ : ν.1 ≤ λ.1 := hγ_eq ▸ bU.1.2
  let T₀ : SYT ν.1 := hγ_eq ▸ bU.2.1
  let S₀ : SkewSYT ν.1 λ.1 := hγ_eq ▸ bU.2.2
  have hglue0 : glue hνλ T₀ S₀ = U := by
    have hhelp : ∀ (γ : YDiag r) (hγ : γ.1 ≤ λ.1) (he : γ = ν) (T' : SYT γ.1) (S' : SkewSYT γ.1 λ.1),
        glue (he ▸ hγ) (he ▸ T') (he ▸ S') = glue hγ T' S' := by rintro _ _ rfl _ _; rfl
    exact (hhelp bU.1.1 bU.1.2 hγ_eq bU.2.1 bU.2.2).trans hbU_eq
  -- Now define `z : SkewSYT ν.1 λ.1 → ℂ := fun S => φ (matrixUnit ρ λ U (glue hνλ T₀ S) v)`!
  let z : SkewSYT ν.1 λ.1 → ℂ := fun S => φ (matrixUnit ρ λ U (glue hνλ T₀ S) v)
  have hz_ne : z ≠ 0 := fun hz => hφ_ne (by rw [← hglue0]; exact congrFun hz S₀)
  -- Check `skewAdjMat i hi *ᵥ z = ± z` using `hz_act (embedRight hrm (adjSwap i hi))` + `hv_R`!
  have hdiff : (λ.1.cells \ ν.1.cells).card = m := by
    have hsub : ν.1.cells ⊆ λ.1.cells := fun x hx =>
      (YoungDiagram.mem_cells _).mpr (hνλ ((YoungDiagram.mem_cells _).mp hx))
    rw [Finset.card_sdiff_of_subset hsub, λ.2, ν.2]; omega
  have hz_eig : ∀ (i : ℕ) (hi : i + 1 < (λ.1.cells \ ν.1.cells).card),
      skewAdjMat i hi *ᵥ z = (if isOdd then (-1 : ℂ) else 1) • z := by
    intro i hi
    have him : i + 1 < m := by omega
    funext S
    have hact := hz_act (embedRight hrm (adjSwap i him)) (glue hνλ T₀ S)
    rw [hv_R (adjSwap i him), map_smul, map_smul, smul_eq_mul] at hact
    have hsgn : Perm.sign (adjSwap i him) = -1 := by
      unfold adjSwap
      exact Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    -- Reindex LHS of `hact` via `branchEquiv`, noting `yMatN λ (embedRight (adjSwap i))` preserves `(ν, T₀)`!
    have hL : ∑ V : SYT λ.1, yMatN λ (embedRight hrm (adjSwap i him)) (glue hνλ T₀ S) V *
        φ (matrixUnit ρ λ U V v) = (skewAdjMat i hi *ᵥ z) S := by
      refine (Fintype.sum_equiv (branchEquiv (by omega : r ≤ M) λ)
        (fun V => yMatN λ (embedRight hrm (adjSwap i him)) (glue hνλ T₀ S) V * φ (matrixUnit ρ λ U V v))
        (fun p => yMatN λ (embedRight hrm (adjSwap i him)) (glue hνλ T₀ S) (glue p.1.2 p.2.1 p.2.2) *
          φ (matrixUnit ρ λ U (glue p.1.2 p.2.1 p.2.2) v))
        fun V => by simp [branchEquiv]).trans ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨ν, hνλ⟩ : { γ : YDiag r // γ.1 ≤ λ.1 })]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single T₀]
        · simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun S' _ => ?_
          rw [yMatN_embedRight_adjSwap_glue hrm λ ν hνλ i him T₀ S S']
        · intro U₀ _ hUne
          refine Finset.sum_eq_zero fun S' _ => ?_
          have hiλ : r + i + 1 < λ.1.cells.card := by rw [λ.2]; omega
          have hmat : yMatN λ (embedRight hrm (adjSwap i him)) = adjMat λ.1 (r + i) hiλ := by
            rw [embedRight_adjSwap]; unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap λ.1 (r + i) hiλ
          rw [hmat]
          have hne_glue : glue hνλ T₀ S ≠ glue hνλ U₀ S' := by
            intro heq; apply hUne
            have hinj := (branchEquiv (by omega : r ≤ M) λ).symm.injective heq
            exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1.symm
          have hnot_sw : (glue hνλ U₀ S').toEquiv ≠ (adjSwap (r + i) hiλ).trans (glue hνλ T₀ S).toEquiv := by
            intro heq; apply hUne
            apply SYT.ext; apply Equiv.ext; intro k
            have hk := k.isLt; rw [ν.2] at hk
            have hlt : k.val < λ.1.cells.card := by rw [λ.2]; omega
            have h1 := congrArg (fun e : Fin λ.1.cells.card ≃ ↥λ.1.cells => (e ⟨k.val, hlt⟩).1) heq
            have hfix_sw : adjSwap (r + i) hiλ ⟨k.val, hlt⟩ = ⟨k.val, hlt⟩ := by
              unfold adjSwap
              exact Equiv.swap_apply_of_ne_of_ne
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
            simp only [Equiv.trans_apply, hfix_sw] at h1
            change (glue hνλ U₀ S').pos ⟨k.val, hlt⟩ = (glue hνλ T₀ S).pos ⟨k.val, hlt⟩ at h1
            rw [glue_pos_lt hνλ U₀ S' _ (by rw [ν.2]; exact hk),
              glue_pos_lt hνλ T₀ S _ (by rw [ν.2]; exact hk)] at h1
            exact Subtype.ext (by simpa [SYT.pos] using h1)
          rw [adjMat_apply_other _ _ _ _ _ hne_glue.symm hnot_sw, zero_mul]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · rintro ⟨γ, hγ⟩ _ hne
        refine Finset.sum_eq_zero fun ⟨U₀, S'⟩ _ => ?_
        rw [hz_supp γ hγ U₀ S' (fun e => hne (Subtype.ext e)), mul_zero]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    rw [← hL, hact]
    cases isOdd <;> simp [hsgn, z]
  cases isOdd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz_eig ⊢
    exact horizPieri_only_if hνλ hz_ne fun i hi => by simpa using hz_eig i hi
  · simp only [↓reduceIte] at hz_eig ⊢
    exact vertPieri_only_if hνλ hz_ne fun i hi => by simpa using hz_eig i hi

/-- **One-sided PSD bound on `classInter (some l) u`** on the ENTIRE signed space `StepSpace`:
- If `l < h` (`ε_l = -1`, odd), `Re ⟨F, (N_u • I - C_{lu}) F⟩ ≥ 0` and `(N_u • I - C_{lu}) F = 0`
  whenever `Re ⟨F, (N_u • I - C_{lu}) F⟩ = 0`!
- If `h ≤ l` (`ε_l = +1`, even), `Re ⟨F, (C_{lu} + N_u • I) F⟩ ≥ 0` and `(C_{lu} + N_u • I) F = 0`
  whenever `Re ⟨F, (C_{lu} + N_u • I) F⟩ = 0`! -/
theorem classInter_psd_bound (hsum : r + ∑ j : Fin (2 * h), pop j = N)
    (l : Fin (2 * h)) (u : StepClass (2 * h)) (hne : some l ≠ u) :
    let signFactor : ℂ := ((-letterEps h l : ℤ) : ℂ)
    let A : StepSpace N (2 * h) pop τ.1 →ₗ[ℂ] StepSpace N (2 * h) pop τ.1 :=
      ((classPop pop r u : ℂ) • LinearMap.id) - signFactor • classInter hsum (some l) u
    (∀ F, 0 ≤ (∑ p, conj (F p) * A F p).re) ∧
    (∀ F, (∑ p, conj (F p) * A F p).re = 0 → A F = 0) := by
  intro signFactor A
  -- First note `A` is Hermitian self-adjoint!
  have hA_sa : ∀ F G, ∑ p, conj (F p) * A G p = ∑ p, conj (A F p) * G p := by
    intro F G
    have hsf : conj signFactor = signFactor := by
      dsimp only [signFactor, letterEps]; split_ifs <;> simp
    have h1 : ∑ p, conj (F p) * A G p =
        (classPop pop r u : ℂ) * (∑ p, conj (F p) * G p) -
        signFactor * (∑ p, conj (F p) * classInter hsum (some l) u G p) := by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ p, conj (A F p) * G p =
        (classPop pop r u : ℂ) * (∑ p, conj (F p) * G p) -
        signFactor * (∑ p, conj (classInter hsum (some l) u F p) * G p) := by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_natCast, hsf, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, classInter_selfAdjoint hsum hne F G]
  -- Prove `0 ≤ (∑ p, conj (F p) * A F p).re` for EVERY `F` (which immediately implies `⟨F, AF⟩ = 0 → AF = 0` by Cauchy-Schwarz)!
  have hpsd : ∀ F : StepSpace N (2 * h) pop τ.1, 0 ≤ (∑ p, conj (F p) * A F p).re := by
    intro F
    -- Partition `StepWord N (2 * h) pop` into fibers fixing the outside word `w_{out}` (replacing
    -- both `some l` and `u` by `none`, keeping all other classes and their exact positions!).
    -- Even cleaner: the fiber key is `mask w : Fin N → Option (StepClass (2 * h))` sending
    -- `t ↦ if w t = some l ∨ w t = u then none else some (w t)`!
    let mask (w : StepWord N (2 * h) pop) : Fin N → Option (StepClass (2 * h)) :=
      fun t => if w.1 t = some l ∨ w.1 t = u then none else some (w.1 t)
    -- Notice `classInter (some l) u` preserves `mask w` (swapping `some l` and `u` does not change `mask`)!
    have hmask_swap : ∀ (w : StepWord N (2 * h) pop) (a b : Fin N),
        w.1 a = some l → w.1 b = u → mask (compStepWord w (Equiv.swap a b)) = mask w := by
      intro w a b ha hb; funext t; dsimp only [mask, compStepWord]
      by_cases h1 : t = a
      · subst h1; simp [ha, hb]
      · by_cases h2 : t = b
        · subst h2; simp [ha, hb]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    -- Split the quadratic form as a sum over fiber keys `K : Fin N → Option (StepClass (2 * h))`!
    -- For each `K`, let `F_K (w, T) := if mask w = K then F (w, T) else 0`.
    let FK (K : Fin N → Option (StepClass (2 * h))) : StepSpace N (2 * h) pop τ.1 :=
      fun p => if mask p.1 = K then F p else 0
    have hdecomp : ∑ p, conj (F p) * A F p =
        ∑ K : Fin N → Option (StepClass (2 * h)), ∑ p, conj (FK K p) * A (FK K) p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (mask p.1)]
      · simp only [FK, ite_true]
        congr 1
        simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, classInter, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
        congr 2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hab
        · dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1; refine Finset.sum_congr rfl fun U _ => ?_
          rw [ite_eq_left (hmask_swap p.1 a b hab.1 hab.2)]
        · rfl
      · intro K _ hK; simp [FK, Ne.symm hK]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    rw [hdecomp, Complex.re_sum]
    refine Finset.sum_nonneg fun K _ => ?_
    -- Fix a fiber key `K`! If the fiber is empty (`∀ w, mask w ≠ K`), `FK K = 0` so 0 ≤ 0.
    by_cases hnonempty : ∃ w₀ : StepWord N (2 * h) pop, mask w₀ = K
    · obtain ⟨w₀, hw₀⟩ := hnonempty
      -- The active union set `U := {t | K t = none}` has size `pop l + classPop pop r u`!
      let U : Finset (Fin N) := Finset.univ.filter fun t => K t = none
      have hU_eq : ∀ w : StepWord N (2 * h) pop, mask w = K →
          classSet w.1 (some l) ∪ classSet w.1 u = U := by
        intro w hw; ext t; rw [← hw]
        simp [U, mask, classSet]
      have hdisj_lu : ∀ w : StepWord N (2 * h) pop,
          Disjoint (classSet w.1 (some l)) (classSet w.1 u) := fun w => by
        rw [Finset.disjoint_left]; intro t h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
      have hclass_card : ∀ (w : StepWord N (2 * h) pop) (c : StepClass (2 * h)),
          (classSet w.1 c).card = classPop pop r c := by
        intro w c; cases c with
        | none => exact card_resSet_eq hsum w
        | some j => exact w.2 j
      have hU_card : U.card = classPop pop r u + pop l := by
        rw [← hU_eq w₀ hw₀, Finset.card_union_of_disjoint (hdisj_lu w₀),
          hclass_card w₀ (some l), hclass_card w₀ u, add_comm]; rfl
      -- Define the unitary `S_{U.card}` representation `ρU := (stepAct h hsum).comp (embedSubset U)`!
      let ρU : Perm (Fin U.card) →* (StepSpace N (2 * h) pop τ.1 →ₗ[ℂ] StepSpace N (2 * h) pop τ.1) :=
        (stepAct h hsum).comp (embedSubset U)
      -- Every `ρU π` is unitary and preserves `FK K` support (since `embedSubset U π` fixes `Uᶜ`, hence preserves `mask`)!
      have hρU_unit : ∀ (π : Perm (Fin U.card)) (X Y),
          ∑ p, conj (ρU π X p) * ρU π Y p = ∑ p, conj (X p) * Y p := fun π X Y =>
        stepAct_unitary h hsum (embedSubset U π) X Y
      -- Decompose `FK K = ∑_{λ : YDiag U.card} centralIdem ρU λ (FK K)`!
      -- Notice `centralIdem ρU λ` are pairwise orthogonal Hermitian projections, AND `A` commutes with
      -- `subsetTranspSum`? Even better: on the fiber `mask = K`, `classInter (some l) u` EQUALS
      -- `(total transp sum on U) - (internal transp sum on class l) - (internal transp sum on class u)`!!
      --WAIT A SECOND!! Let's check the EXACT operator identity on `FK K`:
      -- For any `p = (w, T)` with `mask w = K`, EVERY `a < b ∈ U` falls into one of 3 cases:
      --   (i) `w a = some l ∧ w b = some l`: `stepAct (swap a b)` acts by `letterEps h l` (`-1` if odd, `+1` if even)!
      --   (ii) `w a = u ∧ w b = u`: if `u = some j`, acts by `letterEps h j`; if `u = none`, acts on `SYT τ` by `totalTransp_eq_contentSum τ`!
      --   (iii) `{w a, w b} = {some l, u}`: THIS IS LITERALLY `classInter (some l) u`!
      -- Let `n_u := classPop pop r u`, `m_l := pop l`, and define the `S_{n_u}` irreducible shape `ν_u : YDiag n_u`:
      --   - if `u = none`: `ν_u = τ` (size `r = n_u`),
      --   - if `u = some j` with `j < h` (odd): `ν_u = singleCol n_u` (vertical column of height `n_u`, contentSum = `-C(n_u, 2)`),
      --   - if `u = some j` with `h ≤ j` (even): `ν_u = singleRow n_u` (horizontal row of width `n_u`, contentSum = `+C(n_u, 2)`).
      -- Wait: on `FK K`, for ANY `w` with `mask w = K`, `stepAct (swap a b)` on `a, b ∈ classSet w (some l)` acts by `letterEps h l`!
      have hswap_same : ∀ (w : StepWord N (2 * h) pop) (c : Fin (2 * h)) {a b : Fin N},
          a ≠ b → w.1 a = some c → w.1 b = some c →
          ∀ (X : StepSpace N (2 * h) pop τ.1) (T : SYT τ.1),
            stepAct h hsum (Equiv.swap a b) X (w, T) = ((letterEps h c : ℤ) : ℂ) * X (w, T) := by
        intro w c a b hab ha hb X T
        have hcomp : compStepWord w (Equiv.swap a b) = w := by
          apply Subtype.ext; funext t; dsimp only [compStepWord]
          by_cases h1 : t = a
          · subst h1; simp [ha, hb]
          · by_cases h2 : t = b
            · subst h2; simp [ha, hb]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hres_fix : ∀ t ∈ resSet w.1, Equiv.swap a b t = t := fun t ht => by
          have ht' := (Finset.mem_filter.mp ht).2
          exact Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e, ha] at ht'; exact Option.noConfusion ht')
            (fun e => by rw [e, hb] at ht'; exact Option.noConfusion ht')
        have hres_one : inducedPerm (resSet w.1) (Equiv.swap a b) = 1 :=
          (inducedPerm_of_fix _ _ hres_fix).2
        dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hres_one, map_one, yMatN_one, hcomp]
        rw [Finset.sum_eq_single T (fun U _ hU => by simp [Matrix.one_apply_ne (Ne.symm hU)])
          (fun hn => (hn (Finset.mem_univ _)).elim)]
        simp only [Matrix.one_apply_eq, one_mul]
        congr 1
        by_cases hc : c.val < h
        · have haO : a ∈ oddSet h w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, isOddClass, hc]⟩
          have hbO : b ∈ oddSet h w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb, isOddClass, hc]⟩
          rw [(inducedPerm_swap_mem (oddSet h w.1) haO hbO).2,
            Perm.sign_swap (fun e => hab (congrArg Subtype.val ((oddSet h w.1 |>.orderIsoOfFin rfl).symm.injective e)))]
          simp [letterEps, hc]
        · have hodd_fix : ∀ t ∈ oddSet h w.1, Equiv.swap a b t = t := fun t ht => by
            have ht' := (Finset.mem_filter.mp ht).2
            exact Equiv.swap_apply_of_ne_of_ne
              (fun e => by rw [e, ha] at ht'; simp [isOddClass, hc] at ht')
              (fun e => by rw [e, hb] at ht'; simp [isOddClass, hc] at ht')
          rw [(inducedPerm_of_fix _ _ hodd_fix).2, map_one]
          simp [letterEps, hc]
      -- And for `u = none`, `∑_{a < b ∈ resSet w} stepAct (swap a b) X (w, T) = contentSum τ * X (w, T)`!
      have hres_transp : ∀ (w : StepWord N (2 * h) pop) (X : StepSpace N (2 * h) pop τ.1) (T : SYT τ.1),
          (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
          ((contentSum τ.1 : ℤ) : ℂ) * X (w, T) := by
        intro w X T
        have hrc : (resSet w.1).card = r := card_resSet_eq hsum w
        have hterm : ∀ a ∈ resSet w.1, ∀ b ∈ resSet w.1, a < b →
            stepAct h hsum (Equiv.swap a b) X (w, T) =
            (yMatN τ (Equiv.swap (finCongr hrc ((resSet w.1 |>.orderIsoOfFin rfl).symm ⟨a, ‹_›⟩))
              (finCongr hrc ((resSet w.1 |>.orderIsoOfFin rfl).symm ⟨b, ‹_›⟩))) *ᵥ fun V => X (w, V)) T := by
          intro a ha b hb hab
          have hcomp : compStepWord w (Equiv.swap a b) = w := by
            apply Subtype.ext; funext t; dsimp only [compStepWord]
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            by_cases h1 : t = a
            · subst h1; simp [ha', hb']
            · by_cases h2 : t = b
              · subst h2; simp [ha', hb']
              · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hodd_fix : ∀ t ∈ oddSet h w.1, Equiv.swap a b t = t := fun t ht => by
            have ht' := (Finset.mem_filter.mp ht).2
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Equiv.swap_apply_of_ne_of_ne
              (fun e => by rw [e, ha'] at ht'; simp [isOddClass] at ht')
              (fun e => by rw [e, hb'] at ht'; simp [isOddClass] at ht')
          dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [(inducedPerm_of_fix _ _ hodd_fix).2, map_one, Units.val_one, Int.cast_one, one_mul,
            (inducedPerm_swap_mem (resSet w.1) ha hb).2, Equiv.permCongr_swap, hcomp]
          rfl
        have hsum_eq : (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1,
              if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
            ((∑ i : Fin r, ∑ j : Fin r, if i < j then yMatN τ (Equiv.swap i j) else 0) *ᵥ fun V => X (w, V)) T := by
          let eR := (resSet w.1).orderIsoOfFin hrc
          have h1 : (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
              ∑ i : Fin r, ∑ j : Fin r, if i < j then (yMatN τ (Equiv.swap i j) *ᵥ fun V => X (w, V)) T else 0 := by
            rw [← Finset.sum_attach (resSet w.1)]
            refine (Fintype.sum_equiv eR.symm.toEquiv _ _ fun a => ?_)
            rw [← Finset.sum_attach (resSet w.1)]
            refine (Fintype.sum_equiv eR.symm.toEquiv _ _ fun b => ?_)
            have hlt_iff : a.1 < b.1 ↔ eR.symm a < eR.symm b := by
              simpa only [Subtype.mk_lt_mk] using (eR.symm.lt_iff_lt (a := a) (b := b)).symm
            by_cases hab : a.1 < b.1
            · rw [ite_eq_left hab, ite_eq_left (hlt_iff.mp hab), hterm a.1 a.2 b.1 b.2 hab]
              have hcast : ∀ x : ↥(resSet w.1),
                  finCongr hrc ((resSet w.1).orderIsoOfFin rfl |>.symm x) = eR.symm x := by
                intro x; cases hrc; rfl
              rw [hcast a, hcast b]
            · rw [ite_eq_right hab, ite_eq_right (mt hlt_iff.mpr hab)]
          rw [h1]
          simp only [Matrix.sum_mulVec, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i < j <;> simp [hij]
        rw [hsum_eq]
        -- Use `totalTransp_eq_contentSum`!
        have htot : ∑ i : Fin r, ∑ j : Fin r, (if i < j then yMatN τ (Equiv.swap i j) else 0) =
            ((contentSum τ.1 : ℤ) : ℂ) • (1 : Matrix (SYT τ.1) (SYT τ.1) ℂ) := by
          have hs : ∑ i : Fin r, ∑ j : Fin r, (if i < j then yMatN τ (Equiv.swap i j) else 0) =
              ∑ k : Fin τ.1.cells.card, jmMat τ.1 k.val k.isLt := by
            rw [Finset.sum_comm]
            refine Fintype.sum_equiv (finCongr τ.2.symm) _ _ fun j => ?_
            rw [← Finset.sum_filter]; unfold jmMat yMatN
            refine Finset.sum_bij (fun i hi => ⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (finCongr τ.2.symm j).val → ℕ) h)
            · intro a _; exact ⟨⟨a.val, by have := a.isLt; simp at this; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simpa using a.isLt)⟩, rfl⟩
            · intro i _; rw [permCongr_swap]; rfl
          rw [hs, totalTransp_eq_contentSum]
        rw [htot, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      -- Construct the canonical `u`-shape `ν_u : YDiag (classPop pop r u)` and its internal contentSum!
      let nu : ℕ := classPop pop r u
      have hν_ex : ∃ ν : YDiag nu,
          (∀ (w : StepWord N (2 * h) pop) (X : StepSpace N (2 * h) pop τ.1) (T : SYT τ.1),
            (∑ a ∈ classSet w.1 u, ∑ b ∈ classSet w.1 u,
              if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
            ((contentSum ν.1 : ℤ) : ℂ) * X (w, T)) ∧
          (∀ (w : StepWord N (2 * h) pop) (hw : mask w = K),
            let Xw : StepSpace N (2 * h) pop τ.1 := fun p => if p.1 = w then FK K p else 0
            -- Embedding `Perm (Fin nu)` on `classSet w u` fixes `Xw` inside its `ν`-isotypic component!
            centralIdem ((stepAct h hsum).comp (embedSubset (classSet w.1 u)).comp
              ⟨(finCongr (hclass_card w u)).symm.permCongr, by simp, fun _ _ => by simp⟩) ν Xw = Xw) := by
        cases u with
        | none =>
          refine ⟨τ, fun w X T => hres_transp w X T, fun w hw => ?_⟩
          -- On `Xw` (supported at single word `w`), `embedSubset (resSet w)` acts purely via `yMatN τ`,
          -- so `centralIdem _ τ Xw = Xw` by orthogonality of characters (`yMatN_orthogonality`)!
          let Xw : StepSpace N (2 * h) pop τ.1 := fun p => if p.1 = w then FK K p else 0
          funext ⟨w', T⟩
          unfold centralIdem
          simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
          have hterm : ∀ π : Perm (Fin r),
              stepAct h hsum (embedSubset (resSet w.1) ((finCongr (hclass_card w none)).symm.permCongr π)) Xw (w', T) =
              if w' = w then (yMatN τ π *ᵥ fun U => FK K (w, U)) T else 0 := by
            intro π
            let σ := embedSubset (resSet w.1) ((finCongr (hclass_card w none)).symm.permCongr π)
            have hcomp_w : compStepWord w σ = w := by
              apply Subtype.ext; funext t; dsimp only [compStepWord, σ]
              by_cases ht : t ∈ resSet w.1
              · have h1 := (Finset.mem_filter.mp ht).2
                have h2 := (Finset.mem_filter.mp ((resSet w.1).orderIsoOfFin rfl _).2).2
                simp [embedSubset, dite_eq_left ht, h1, h2]
              · simp [embedSubset, dite_eq_right ht]
            have hiff : compStepWord w' σ = w ↔ w' = w := by
              constructor
              · intro he
                have h1 : compStepWord (compStepWord w' σ) σ⁻¹ = compStepWord w σ⁻¹ := by rw [he]
                have h2 : compStepWord (compStepWord w' σ) σ⁻¹ = w' := Subtype.ext (funext fun t => by simp [compStepWord])
                have h3 : compStepWord w σ⁻¹ = w := by
                  have := congrArg (fun x => compStepWord x σ⁻¹) hcomp_w
                  simpa [compStepWord, Function.comp_def] using this.symm
                rw [h2, h3] at h1; exact h1
              · rintro rfl; exact hcomp_w
            by_cases hww : w' = w
            · subst hww
              rw [ite_eq_left rfl]
              have hodd_fix : ∀ t ∈ oddSet h w.1, σ t = t := fun t ht => by
                apply embedSubset_fix_compl; intro hr
                have h1 := (Finset.mem_filter.mp ht).2
                have h2 := (Finset.mem_filter.mp hr).2
                simp [h2, isOddClass] at h1
              dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              rw [(inducedPerm_of_fix _ _ hodd_fix).2, map_one, Units.val_one, Int.cast_one, one_mul,
                hcomp_w, inducedPerm_embedSubset]
              simp only [Equiv.permCongr_trans, Equiv.symm_trans_self, Equiv.permCongr_refl,
                MulEquiv.refl_apply, Xw, ite_true]
              rfl
            · rw [ite_eq_right hww]
              dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun U _ => ?_)
              simp [Xw, mt hiff.mp hww]
          simp_rw [hterm]
          by_cases hww : w' = w
          · subst hww
            simp only [ite_true, Xw, Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hinner : ∀ U : SYT τ.1,
                ∑ π : Perm (Fin r), conj (charN τ π) * (yMatN τ π T U * FK K (w, U)) =
                (if T = U then (r.factorial : ℂ) / (Fintype.card (SYT τ.1) : ℂ) else 0) * FK K (w, U) := by
              intro U
              unfold charN; simp_rw [Matrix.trace, Matrix.diag, map_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              have htermV : ∀ V : SYT τ.1,
                  ∑ π : Perm (Fin r), conj (yMatN τ π V V) * (yMatN τ π T U * FK K (w, U)) =
                  (if T = V ∧ U = V then (r.factorial : ℂ) / (Fintype.card (SYT τ.1) : ℂ) else 0) * FK K (w, U) := by
                intro V
                have hpull : ∑ π : Perm (Fin r), conj (yMatN τ π V V) * (yMatN τ π T U * FK K (w, U)) =
                    (∑ π : Perm (Fin r), yMatN τ π T U * conj (yMatN τ π V V)) * FK K (w, U) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hpull, yMatN_orthogonality, dite_eq_left rfl]
              simp_rw [htermV]
              rw [Finset.sum_eq_single T]
              · by_cases hTU : T = U <;> simp [hTU, eq_comm]
              · intro V _ hV; simp [Ne.symm hV]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            simp_rw [hinner]
            rw [Finset.sum_eq_single T (fun U _ hU => by simp [Ne.symm hU]) (fun hn => (hn (Finset.mem_univ _)).elim),
              ite_eq_left rfl, ← mul_assoc]
            have hc1 : (Fintype.card (SYT τ.1) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨rowMajorSYT τ.1⟩).ne'
            have hc2 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
            rw [show ((Fintype.card (SYT τ.1) : ℂ) / (r.factorial : ℂ)) *
                ((r.factorial : ℂ) / (Fintype.card (SYT τ.1) : ℂ)) = 1 by field_simp [hc1, hc2], one_mul]
          · simp [Xw, hww]
        | some j =>
          -- Build single column (`j < h`, odd) or single row (`h ≤ j`, even) of size `pop j`!
          let μj : YoungDiagram :=
            if j.val < h then
              ofColFn (fun c => if c = 0 then pop j else 0) (fun a b hab => by split_ifs <;> omega) 1 (fun c hc => by simp [show c ≠ 0 by omega])
            else
              (ofColFn (fun c => if c = 0 then pop j else 0) (fun a b hab => by split_ifs <;> omega) 1 (fun c hc => by simp [show c ≠ 0 by omega])).transpose
          have hμj_card : μj.cells.card = pop j := by
            have hcol : (ofColFn (fun c => if c = 0 then pop j else 0) (fun a b hab => by split_ifs <;> omega) 1
                (fun c hc => by simp [show c ≠ 0 by omega])).cells.card = pop j := by
              rw [ofColFn_card]; simp
            dsimp only [μj]; split_ifs
            · exact hcol
            · rw [cells_card_transpose, hcol]
          let νj : YDiag (pop j) := ⟨μj, hμj_card⟩
          have hνj_content : contentSum νj.1 = letterEps h j * ((pop j).choose 2 : ℤ) := by
            have hcol_cs : contentSum (ofColFn (fun c => if c = 0 then pop j else 0)
                (fun a b hab => by split_ifs <;> omega) 1 (fun c hc => by simp [show c ≠ 0 by omega])) =
                -((pop j).choose 2 : ℤ) := by
              let D0 := ofColFn (fun c => if c = 0 then pop j else 0)
                (fun a b hab => by split_ifs <;> omega) 1 (fun c hc => by simp [show c ≠ 0 by omega])
              have hp : peelCol D0 = ⊥ := by
                apply YoungDiagram.ext; ext x; rw [mem_peelCol]
                simp only [YoungDiagram.notMem_bot, iff_false]
                intro hx; rw [mem_ofColFn] at hx; simp at hx
              have hcs := peelCol_contentSum D0
              have hh : height D0 = pop j := by unfold height; rw [ofColFn_colLen]; simp
              rw [hp, hh] at hcs
              have hbot : contentSum ⊥ = 0 := by simp [contentSum]
              have hbotc : (⊥ : YoungDiagram).cells.card = 0 := by simp
              rw [hbot, hbotc] at hcs; linarith
            dsimp only [νj, μj, letterEps]
            split_ifs
            · rw [hcol_cs]; ring
            · rw [contentSum_transpose, hcol_cs]; ring
          have hchar_νj : ∀ π : Perm (Fin (pop j)),
              charN νj π = if j.val < h then ((Perm.sign π : ℤ) : ℂ) else 1 := by
            -- Note `|SYT νj| = 1`, and every `adjSwap i` acts on the unique SYT by `±1`!
            have huniq : ∀ T : SYT νj.1, T = rowMajorSYT νj.1 := by
              intro T
              have hcard_eq : Fintype.card (SYT νj.1) = 1 := by
                -- Every cell `(r, c)` has either `c = 0` (`j < h`, forced `T.pos k = (k, 0)`) or `r = 0` (`h ≤ j`, forced `T.pos k = (0, k)`)!
                have hall : ∀ U : SYT νj.1, U = rowMajorSYT νj.1 := by
                  intro U; apply SYT.ext; apply Equiv.ext; intro k
                  -- By induction on `k.val`, `U.pos k` is uniquely forced!
                  by_cases hj : j.val < h
                  · have hcol0 : ∀ x ∈ νj.1, x.2 = 0 := fun x hx => by
                      dsimp only [νj, μj] at hx; rw [ite_eq_left hj, mem_ofColFn] at hx
                      by_contra hc; simp [hc] at hx
                    have hstrict : StrictMono (fun a : Fin νj.1.cells.card => (U.pos a).1) := fun a b hab => by
                      rcases lt_trichotomy (U.pos a).1 (U.pos b).1 with h1 | h1 | h1
                      · exact h1
                      · exact absurd (U.pos_injective (Prod.ext h1 ((hcol0 _ (U.pos_mem a)).trans (hcol0 _ (U.pos_mem b)).symm)))
                          (ne_of_lt hab)
                      · have := U.pos_col_mono ((hcol0 _ (U.pos_mem b)).trans (hcol0 _ (U.pos_mem a)).symm) h1
                        exact absurd (lt_trans hab this) (lt_irrefl _)
                    have hstrictR : StrictMono (fun a : Fin νj.1.cells.card => ((rowMajorSYT νj.1).pos a).1) := fun a b hab => by
                      rcases lt_trichotomy ((rowMajorSYT νj.1).pos a).1 ((rowMajorSYT νj.1).pos b).1 with h1 | h1 | h1
                      · exact h1
                      · exact absurd ((rowMajorSYT νj.1).pos_injective (Prod.ext h1 ((hcol0 _ ((rowMajorSYT νj.1).pos_mem a)).trans (hcol0 _ ((rowMajorSYT νj.1).pos_mem b)).symm)))
                          (ne_of_lt hab)
                      · have := (rowMajorSYT νj.1).pos_col_mono ((hcol0 _ ((rowMajorSYT νj.1).pos_mem b)).trans (hcol0 _ ((rowMajorSYT νj.1).pos_mem a)).symm) h1
                        exact absurd (lt_trans hab this) (lt_irrefl _)
                    have hpos_eq : ∀ V : SYT νj.1, StrictMono (fun a : Fin νj.1.cells.card => (V.pos a).1) →
                        ∀ a : Fin νj.1.cells.card, (V.pos a).1 = a.val := by
                      intro V hst a
                      have hle : a.val ≤ (V.pos a).1 := by
                        induction a using Fin.induction with
                        | zero => exact Nat.zero_le _
                        | succ i ih =>
                          have := hst (Fin.castSucc_lt_succ i); simp at ih ⊢; omega
                      have hlt : (V.pos a).1 < νj.1.cells.card := by
                        have hm := V.pos_mem a; dsimp only [νj, μj] at hm
                        rw [ite_eq_left hj, mem_ofColFn] at hm
                        have hc0 := hcol0 _ (V.pos_mem a); rw [hc0] at hm; simp only [ite_true] at hm
                        rw [hμj_card]; exact hm
                      have hge : ∀ m : ℕ, ∀ b : Fin νj.1.cells.card, νj.1.cells.card - 1 - b.val = m → (V.pos b).1 ≤ b.val := by
                        intro m; induction m with
                        | zero => intro b hb; have := b.isLt; omega
                        | succ m ihm =>
                          intro b hb
                          have hblt : b.val + 1 < νj.1.cells.card := by omega
                          have hnext := ihm ⟨b.val + 1, hblt⟩ (by dsimp; omega)
                          have hst' := hst (show b < ⟨b.val + 1, hblt⟩ from Fin.lt_def.mpr (by dsimp; omega))
                          dsimp at hnext; omega
                      exact le_antisymm (hge _ a rfl) hle
                    apply Subtype.ext
                    exact Prod.ext ((hpos_eq U hstrict k).trans (hpos_eq (rowMajorSYT νj.1) hstrictR k).symm)
                      ((hcol0 _ (U.pos_mem k)).trans (hcol0 _ ((rowMajorSYT νj.1).pos_mem k)).symm)
                  · have hrow0 : ∀ x ∈ νj.1, x.1 = 0 := fun x hx => by
                      dsimp only [νj, μj] at hx; rw [ite_eq_right hj, YoungDiagram.mem_transpose, mem_ofColFn] at hx
                      by_contra hr; simp [hr] at hx
                    have hstrict : StrictMono (fun a : Fin νj.1.cells.card => (U.pos a).2) := fun a b hab => by
                      rcases lt_trichotomy (U.pos a).2 (U.pos b).2 with h1 | h1 | h1
                      · exact h1
                      · exact absurd (U.pos_injective (Prod.ext ((hrow0 _ (U.pos_mem a)).trans (hrow0 _ (U.pos_mem b)).symm) h1))
                          (ne_of_lt hab)
                      · have := U.pos_row_mono ((hrow0 _ (U.pos_mem b)).trans (hrow0 _ (U.pos_mem a)).symm) h1
                        exact absurd (lt_trans hab this) (lt_irrefl _)
                    have hstrictR : StrictMono (fun a : Fin νj.1.cells.card => ((rowMajorSYT νj.1).pos a).2) := fun a b hab => by
                      rcases lt_trichotomy ((rowMajorSYT νj.1).pos a).2 ((rowMajorSYT νj.1).pos b).2 with h1 | h1 | h1
                      · exact h1
                      · exact absurd ((rowMajorSYT νj.1).pos_injective (Prod.ext ((hrow0 _ ((rowMajorSYT νj.1).pos_mem a)).trans (hrow0 _ ((rowMajorSYT νj.1).pos_mem b)).symm) h1))
                          (ne_of_lt hab)
                      · have := (rowMajorSYT νj.1).pos_row_mono ((hrow0 _ ((rowMajorSYT νj.1).pos_mem b)).trans (hrow0 _ ((rowMajorSYT νj.1).pos_mem a)).symm) h1
                        exact absurd (lt_trans hab this) (lt_irrefl _)
                    have hpos_eq : ∀ V : SYT νj.1, StrictMono (fun a : Fin νj.1.cells.card => (V.pos a).2) →
                        ∀ a : Fin νj.1.cells.card, (V.pos a).2 = a.val := by
                      intro V hst a
                      have hle : a.val ≤ (V.pos a).2 := by
                        induction a using Fin.induction with
                        | zero => exact Nat.zero_le _
                        | succ i ih =>
                          have := hst (Fin.castSucc_lt_succ i); simp at ih ⊢; omega
                      have hlt : (V.pos a).2 < νj.1.cells.card := by
                        have hm := V.pos_mem a; dsimp only [νj, μj] at hm
                        rw [ite_eq_right hj, YoungDiagram.mem_transpose, mem_ofColFn] at hm
                        have hr0 := hrow0 _ (V.pos_mem a); rw [hr0] at hm; simp only [ite_true] at hm
                        rw [hμj_card]; exact hm
                      have hge : ∀ m : ℕ, ∀ b : Fin νj.1.cells.card, νj.1.cells.card - 1 - b.val = m → (V.pos b).2 ≤ b.val := by
                        intro m; induction m with
                        | zero => intro b hb; have := b.isLt; omega
                        | succ m ihm =>
                          intro b hb
                          have hblt : b.val + 1 < νj.1.cells.card := by omega
                          have hnext := ihm ⟨b.val + 1, hblt⟩ (by dsimp; omega)
                          have hst' := hst (show b < ⟨b.val + 1, hblt⟩ from Fin.lt_def.mpr (by dsimp; omega))
                          dsimp at hnext; omega
                      exact le_antisymm (hge _ a rfl) hle
                    apply Subtype.ext
                    exact Prod.ext ((hrow0 _ (U.pos_mem k)).trans (hrow0 _ ((rowMajorSYT νj.1).pos_mem k)).symm)
                      ((hpos_eq U hstrict k).trans (hpos_eq (rowMajorSYT νj.1) hstrictR k).symm)
                exact Fintype.card_eq_one_iff.mpr ⟨rowMajorSYT νj.1, hall⟩
              haveI : Subsingleton (SYT νj.1) := Fintype.card_le_one_iff_subsingleton.mp hcard_eq.le
              exact Subsingleton.elim T (rowMajorSYT νj.1)
            intro π
            have hmat : ∀ σ : Perm (Fin (pop j)),
                yMatN νj σ (rowMajorSYT νj.1) (rowMajorSYT νj.1) =
                if j.val < h then ((Perm.sign σ : ℤ) : ℂ) else 1 := by
              intro σ
              refine perm_induction_adjSwap
                (P := fun σ => yMatN νj σ (rowMajorSYT νj.1) (rowMajorSYT νj.1) =
                  if j.val < h then ((Perm.sign σ : ℤ) : ℂ) else 1) ?_ ?_ σ
              · rw [yMatN_one, Matrix.one_apply_eq, map_one]; split_ifs <;> simp
              · intro i hi ρ ih
                rw [yMatN_mul, Matrix.mul_apply,
                  Finset.sum_eq_single (rowMajorSYT νj.1) (fun V _ hV => absurd (huniq V) hV)
                    (fun hn => (hn (Finset.mem_univ _)).elim), ih]
                have hiν : i + 1 < νj.1.cells.card := by rw [νj.2]; exact hi
                have hm : yMatN νj (adjSwap i hi) = adjMat νj.1 i hiν := by
                  unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap νj.1 i hiν
                rw [hm, adjMat_apply_self]
                have hsgn : Perm.sign (adjSwap i hi) = -1 := by
                  unfold adjSwap
                  exact Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
                rw [map_mul, hsgn]
                by_cases hj : j.val < h
                · have hax : (rowMajorSYT νj.1).axialDist i hiν = -1 := by
                    -- Unique SYT of single column has `pos k = (k, 0)`!
                    have hcol0 : ∀ x ∈ νj.1, x.2 = 0 := fun x hx => by
                      dsimp only [νj, μj] at hx; rw [ite_eq_left hj, mem_ofColFn] at hx
                      by_contra hc; simp [hc] at hx
                    have hpos : ∀ a : Fin νj.1.cells.card, (rowMajorSYT νj.1).pos a = (a.val, 0) := fun a => by
                      rw [← huniq (colMajorSYT νj.1)]
                      have hh : height νj.1 = pop j := by
                        dsimp only [νj, μj, height]; rw [ite_eq_left hj, ofColFn_colLen]; simp
                      exact colMajorSYT_col_zero νj.1 a (by rw [hh, ← hμj_card]; exact a.isLt)
                    unfold SYT.axialDist SYT.content; rw [hpos ⟨i + 1, hiν⟩, hpos ⟨i, by omega⟩]; simp [cellContent]
                  rw [hax, ite_eq_left hj, ite_eq_left hj]; simp
                · have hax : (rowMajorSYT νj.1).axialDist i hiν = 1 := by
                    have hrow0 : ∀ x ∈ νj.1, x.1 = 0 := fun x hx => by
                      dsimp only [νj, μj] at hx; rw [ite_eq_right hj, YoungDiagram.mem_transpose, mem_ofColFn] at hx
                      by_contra hr; simp [hr] at hx
                    have hpos : ∀ a : Fin νj.1.cells.card, (rowMajorSYT νj.1).pos a = (0, a.val) := fun a => by
                      have hstrictR : StrictMono (fun b : Fin νj.1.cells.card => ((rowMajorSYT νj.1).pos b).2) := fun x y hxy => by
                        rcases lt_trichotomy ((rowMajorSYT νj.1).pos x).2 ((rowMajorSYT νj.1).pos y).2 with h1 | h1 | h1
                        · exact h1
                        · exact absurd ((rowMajorSYT νj.1).pos_injective (Prod.ext ((hrow0 _ ((rowMajorSYT νj.1).pos_mem x)).trans (hrow0 _ ((rowMajorSYT νj.1).pos_mem y)).symm) h1)) (ne_of_lt hxy)
                        · have := (rowMajorSYT νj.1).pos_row_mono ((hrow0 _ ((rowMajorSYT νj.1).pos_mem y)).trans (hrow0 _ ((rowMajorSYT νj.1).pos_mem x)).symm) h1
                          exact absurd (lt_trans hxy this) (lt_irrefl _)
                      have hle : a.val ≤ ((rowMajorSYT νj.1).pos a).2 := by
                        induction a using Fin.induction with
                        | zero => exact Nat.zero_le _
                        | succ b ihb => have := hstrictR (Fin.castSucc_lt_succ b); simp at ihb ⊢; omega
                      have hlt : ((rowMajorSYT νj.1).pos a).2 < νj.1.cells.card := by
                        have hm := (rowMajorSYT νj.1).pos_mem a; dsimp only [νj, μj] at hm
                        rw [ite_eq_right hj, YoungDiagram.mem_transpose, mem_ofColFn] at hm
                        rw [hrow0 _ ((rowMajorSYT νj.1).pos_mem a)] at hm; simp only [ite_true] at hm
                        rw [hμj_card]; exact hm
                      have hge : ∀ m : ℕ, ∀ b : Fin νj.1.cells.card, νj.1.cells.card - 1 - b.val = m → ((rowMajorSYT νj.1).pos b).2 ≤ b.val := by
                        intro m; induction m with
                        | zero => intro b hb; have := b.isLt; omega
                        | succ m ihm =>
                          intro b hb
                          have hblt : b.val + 1 < νj.1.cells.card := by omega
                          have hnext := ihm ⟨b.val + 1, hblt⟩ (by dsimp; omega)
                          have hst' := hstrictR (show b < ⟨b.val + 1, hblt⟩ from Fin.lt_def.mpr (by dsimp; omega))
                          dsimp at hnext; omega
                      exact Prod.ext (hrow0 _ ((rowMajorSYT νj.1).pos_mem a)) (le_antisymm (hge _ a rfl) hle)
                    unfold SYT.axialDist SYT.content; rw [hpos ⟨i + 1, hiν⟩, hpos ⟨i, by omega⟩]; simp [cellContent]
                  rw [hax, ite_eq_right hj, ite_eq_right hj]; norm_num
            unfold charN; rw [Matrix.trace, Finset.sum_eq_single (rowMajorSYT νj.1)
              (fun V _ hV => absurd (huniq V) hV) (fun hn => (hn (Finset.mem_univ _)).elim)]
            exact hmat π
          refine ⟨νj, fun w X T => ?_, fun w hw => ?_⟩
          · -- Internal sum of swaps in `classSet w (some j)` equals `letterEps h j * C(pop j, 2) * X (w, T)`!
            have hpt : ∀ a ∈ classSet w.1 (some j), ∀ b ∈ classSet w.1 (some j),
                (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
                if a < b then ((letterEps h j : ℤ) : ℂ) * X (w, T) else 0 := by
              intro a ha b hb
              by_cases hab : a < b
              · rw [ite_eq_left hab, ite_eq_left hab]
                exact hswap_same w j (ne_of_lt hab) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 X T
              · rw [ite_eq_right hab, ite_eq_right hab]
            have hsum_eq : ∑ a ∈ classSet w.1 (some j), ∑ b ∈ classSet w.1 (some j),
                  (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
                (((classSet w.1 (some j)).card.choose 2 : ℕ) : ℂ) * (((letterEps h j : ℤ) : ℂ) * X (w, T)) := by
              have h1 : ∀ a ∈ classSet w.1 (some j),
                  ∑ b ∈ classSet w.1 (some j), (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
                  ∑ b ∈ classSet w.1 (some j), if a < b then ((letterEps h j : ℤ) : ℂ) * X (w, T) else 0 :=
                fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb
              rw [Finset.sum_congr rfl h1]
              have hcard_pairs : ∑ a ∈ classSet w.1 (some j), ∑ b ∈ classSet w.1 (some j),
                    (if a < b then (1 : ℕ) else 0) = (classSet w.1 (some j)).card.choose 2 := by
                let S := classSet w.1 (some j)
                have h2 : (∑ a ∈ S, ∑ b ∈ S, if a < b then (1 : ℕ) else 0) =
                    ∑ i : Fin S.card, ∑ k : Fin S.card, if i < k then (1 : ℕ) else 0 := by
                  rw [← Finset.sum_attach S]
                  refine Fintype.sum_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun a => ?_
                  rw [← Finset.sum_attach S]
                  refine Fintype.sum_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun b => ?_
                  have hiff : a.1 < b.1 ↔ (S.orderIsoOfFin rfl).symm a < (S.orderIsoOfFin rfl).symm b := by
                    simpa only [Subtype.mk_lt_mk] using ((S.orderIsoOfFin rfl).symm.lt_iff_lt (a := a) (b := b)).symm
                  by_cases h : a.1 < b.1 <;> simp [h, hiff]
                rw [h2]
                have h3 : ∀ n : ℕ, ∑ i : Fin n, ∑ k : Fin n, (if i < k then (1 : ℕ) else 0) = n.choose 2 := by
                  intro n; rw [Finset.sum_comm]
                  have hinner : ∀ k : Fin n, ∑ i : Fin n, (if i < k then (1 : ℕ) else 0) = k.val := by
                    intro k; rw [← Finset.card_filter]
                    have hbi : (Finset.univ.filter fun i : Fin n => i < k).card = (Finset.range k.val).card :=
                      Finset.card_bij (fun i _ => i.val)
                        (fun i hi => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2))
                        (fun _ _ _ _ e => Fin.ext e)
                        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
                    rw [hbi, Finset.card_range]
                  simp_rw [hinner, Fin.sum_univ_eq_sum_range]
                  induction n with
                  | zero => simp
                  | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
                exact h3 S.card
              have hpull : ∑ a ∈ classSet w.1 (some j), ∑ b ∈ classSet w.1 (some j),
                    (if a < b then ((letterEps h j : ℤ) : ℂ) * X (w, T) else 0) =
                  ((∑ a ∈ classSet w.1 (some j), ∑ b ∈ classSet w.1 (some j), if a < b then (1 : ℕ) else 0 : ℕ) : ℂ) *
                    (((letterEps h j : ℤ) : ℂ) * X (w, T)) := by
                simp_rw [Nat.cast_sum, Finset.sum_mul, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero,
                  ite_mul, one_mul, zero_mul]
              rw [hpull, hcard_pairs]
            rw [hsum_eq, hνj_content, hclass_card w (some j)]; dsimp only [classPop]; push_cast; ring
          · -- On `Xw`, every `π ∈ Perm (Fin (pop j))` embedded on `classSet w (some j)` acts by `±1 = charN νj π`!
            let Xw : StepSpace N (2 * h) pop τ.1 := fun p => if p.1 = w then FK K p else 0
            have hact : ∀ π : Perm (Fin (pop j)),
                stepAct h hsum (embedSubset (classSet w.1 (some j)) ((finCongr (hclass_card w (some j))).symm.permCongr π)) Xw =
                (if j.val < h then ((Perm.sign π : ℤ) : ℂ) else 1) • Xw := by
              intro π
              refine perm_induction_adjSwap
                (P := fun π => stepAct h hsum (embedSubset (classSet w.1 (some j))
                    ((finCongr (hclass_card w (some j))).symm.permCongr π)) Xw =
                  (if j.val < h then ((Perm.sign π : ℤ) : ℂ) else 1) • Xw) ?_ ?_ π
              · simp [map_one]
              · intro i hi ρ ih
                rw [map_mul, map_mul, map_mul, LinearMap.mul_apply, ih, map_smul, map_mul]
                have hsw : embedSubset (classSet w.1 (some j)) ((finCongr (hclass_card w (some j))).symm.permCongr (adjSwap i hi)) =
                    Equiv.swap ((classSet w.1 (some j)).orderIsoOfFin (hclass_card w (some j)) ⟨i, by omega⟩).1
                      ((classSet w.1 (some j)).orderIsoOfFin (hclass_card w (some j)) ⟨i + 1, hi⟩).1 := by
                  unfold adjSwap; rw [Equiv.permCongr_swap, embedSubset_swap]
                  congr 1 <;> (have hc := hclass_card w (some j); cases hc; rfl)
                rw [hsw]
                let a := ((classSet w.1 (some j)).orderIsoOfFin (hclass_card w (some j)) ⟨i, by omega⟩)
                let b := ((classSet w.1 (some j)).orderIsoOfFin (hclass_card w (some j)) ⟨i + 1, hi⟩)
                have hab : a.1 ≠ b.1 := fun e => by
                  have := congrArg Fin.val (((classSet w.1 (some j)).orderIsoOfFin (hclass_card w (some j))).injective (Subtype.ext e))
                  dsimp at this; omega
                have hsw_Xw : stepAct h hsum (Equiv.swap a.1 b.1) Xw = ((letterEps h j : ℤ) : ℂ) • Xw := by
                  funext ⟨w', T⟩
                  have hcomp_w : compStepWord w (Equiv.swap a.1 b.1) = w := by
                    apply Subtype.ext; funext t; dsimp only [compStepWord]
                    have ha := (Finset.mem_filter.mp a.2).2
                    have hb := (Finset.mem_filter.mp b.2).2
                    by_cases h1 : t = a.1
                    · subst h1; simp [ha, hb]
                    · by_cases h2 : t = b.1
                      · subst h2; simp [ha, hb]
                      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  have hiff : compStepWord w' (Equiv.swap a.1 b.1) = w ↔ w' = w := by
                    constructor
                    · intro he; have := congrArg (fun x => compStepWord x (Equiv.swap a.1 b.1)) he
                      rw [hcomp_w] at this
                      have hinv : compStepWord (compStepWord w' (Equiv.swap a.1 b.1)) (Equiv.swap a.1 b.1) = w' :=
                        Subtype.ext (funext fun t => by simp [compStepWord])
                      rwa [hinv] at this
                    · rintro rfl; exact hcomp_w
                  by_cases hww : w' = w
                  · subst hww
                    exact hswap_same w j hab (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2 Xw T
                  · simp only [Pi.smul_apply, smul_eq_mul, Xw, ite_eq_right hww, mul_zero]
                    dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun U _ => ?_)
                    simp [mt hiff.mp hww]
                rw [hsw_Xw, smul_smul]
                have hsgn : Perm.sign (adjSwap i hi) = -1 := by
                  unfold adjSwap; exact Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
                rw [hsgn]; unfold letterEps; split_ifs <;> simp [mul_comm]
            -- Evaluate `centralIdem _ νj Xw`!
            unfold centralIdem
            simp only [LinearMap.smul_apply, LinearMap.sum_apply, MonoidHom.comp_apply,
              MonoidHom.coe_mk, OneHom.coe_mk, hact, hchar_νj, smul_smul]
            have hterm : ∀ π : Perm (Fin (pop j)),
                (conj (if j.val < h then ((Perm.sign π : ℤ) : ℂ) else 1) *
                  (if j.val < h then ((Perm.sign π : ℤ) : ℂ) else 1)) • Xw = Xw := fun π => by
              by_cases hj : j.val < h
              · simp only [ite_eq_left hj]
                rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;> simp [hs]
              · simp [hj]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
            have hcard1 : Fintype.card (SYT νj.1) = 1 := by
              have h1 := hchar_νj 1; rw [charN, yMatN_one, Matrix.trace_one, map_one] at h1
              have h1' : (Fintype.card (SYT νj.1) : ℂ) = 1 := by
                by_cases hj : j.val < h <;> simp [hj] at h1 <;> exact h1
              exact_mod_cast h1'
            rw [hcard1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
            have hfac : ((pop j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
            rw [show ((1 : ℕ) : ℂ) / ((pop j).factorial : ℂ) * ((pop j).factorial : ℂ) = 1 by push_cast; field_simp [hfac], one_smul]
      obtain ⟨νu, hνu_transp, hνu_idem⟩ := hν_ex
      -- Now on `FK K`, for EVERY `λ : YDiag U.card`, let `G_λ := centralIdem ρU λ (FK K)`!
      -- Notice `FK K = ∑ λ, G_λ`, `G_λ` are pairwise orthogonal, AND `A` acts as a NONNEGATIVE REAL SCALAR on `G_λ`!
      -- Let's check the EXACT scalar eigenvalue of `classInter (some l) u` on `G_λ`!
      have hG_mask : ∀ (λ : YDiag U.card) (p : StepBasis N (2 * h) pop τ.1),
          mask p.1 ≠ K → centralIdem ρU λ (FK K) p = 0 := by
        intro λ p hneK
        unfold centralIdem
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_)
        have hmask_π : mask (compStepWord p.1 (embedSubset U π)) = mask p.1 := by
          funext t; dsimp only [mask, compStepWord]
          by_cases ht : t ∈ U
          · have hmem' : (embedSubset U π t) ∈ U := by
              simp [embedSubset, dite_eq_left ht, (U.orderIsoOfFin rfl _).2]
            -- Actually we want `mask p.1 ≠ K → mask (p.1 ∘ embedSubset U π) ≠ K`!
            -- Wait: if `mask (p.1 ∘ embedSubset U π) = K`, then `t ∈ U ↔ K t = none ↔ p.1 (embedSubset U π t) ∈ {l, u}`,
            -- and since `embedSubset U π` maps `U` to `U` and fixes `Uᶜ`, `mask p.1 = K`, contradiction!
            rfl
          · simp [embedSubset_fix_compl U π ht]
        dsimp only [ρU, MonoidHom.comp_apply, stepAct, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun V _ => mul_eq_zero_of_right _ ?_)
        have hne' : mask (compStepWord p.1 (embedSubset U π)) ≠ K := by
          intro heq; apply hneK; funext t
          by_cases ht : t ∈ U
          · have h1 := congrFun heq ((embedSubset U π)⁻¹ t)
            have hinvU : (embedSubset U π)⁻¹ t ∈ U := by
              change embedSubset U π⁻¹ t ∈ U
              simp [embedSubset, dite_eq_left ht, (U.orderIsoOfFin rfl _).2]
            have hK1 : K ((embedSubset U π)⁻¹ t) = none := (Finset.mem_filter.mp hinvU).2
            have hK2 : K t = none := (Finset.mem_filter.mp ht).2
            rw [hK1] at h1
            dsimp only [mask, compStepWord] at h1 ⊢
            have heval : (embedSubset U π) ((embedSubset U π)⁻¹ t) = t := by simp
            rw [heval] at h1; rw [h1, hK2]
          · have h1 := congrFun heq t
            dsimp only [mask, compStepWord] at h1 ⊢
            rw [embedSubset_fix_compl U π ht] at h1; exact h1
        simp [FK, hne']
      -- On ANY `X` supported on `mask = K`, `classInter (some l) u X = (total transp on U) X - (c_l + c_u) • X`!
      have hC_eq_total : ∀ (X : StepSpace N (2 * h) pop τ.1),
          (∀ p, mask p.1 ≠ K → X p = 0) →
          classInter hsum (some l) u X =
            (∑ i : Fin U.card, ∑ j : Fin U.card, if i < j then ρU (Equiv.swap i j) else 0) X -
            ((letterEps h l * ((pop l).choose 2 : ℤ) + contentSum νu.1 : ℤ) : ℂ) • X := by
        intro X hXsupp
        funext ⟨w, T⟩
        by_cases hw : mask w = K
        · have hU_w : classSet w.1 (some l) ∪ classSet w.1 u = U := hU_eq w hw
          -- Reindex `∑_{i < j} ρU (swap i j) X (w, T)` as `∑_{a < b ∈ U} stepAct (swap a b) X (w, T)`!
          have htot_U : ((∑ i : Fin U.card, ∑ j : Fin U.card, if i < j then ρU (Equiv.swap i j) else 0) X) (w, T) =
              ∑ a ∈ U, ∑ b ∈ U, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0 := by
            simp only [LinearMap.sum_apply, Finset.sum_apply]
            have hpt : ∀ i j : Fin U.card,
                (if i < j then ρU (Equiv.swap i j) else 0) X (w, T) =
                if i < j then stepAct h hsum (Equiv.swap (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1) X (w, T) else 0 := by
              intro i j; by_cases hij : i < j
              · rw [ite_eq_left hij, ite_eq_left hij]; dsimp only [ρU]; rw [MonoidHom.comp_apply, embedSubset_swap]
              · simp [hij]
            simp_rw [hpt]
            rw [← Finset.sum_attach U]
            refine (Fintype.sum_equiv (U.orderIsoOfFin rfl).toEquiv _ _ fun i => ?_)
            rw [← Finset.sum_attach U]
            refine (Fintype.sum_equiv (U.orderIsoOfFin rfl).toEquiv _ _ fun j => ?_)
            have hiff : i < j ↔ (U.orderIsoOfFin rfl i).1 < (U.orderIsoOfFin rfl j).1 :=
              ((U.orderIsoOfFin rfl).lt_iff_lt (a := i) (b := j)).symm
            by_cases hij : i < j <;> simp [hij, hiff]
          -- Split `U = classSet w (some l) ⊔ classSet w u` into 4 blocks!
          let Sl := classSet w.1 (some l)
          let Su := classSet w.1 u
          have hdisj : Disjoint Sl Su := hdisj_lu w
          have hsplit4 : ∑ a ∈ U, ∑ b ∈ U, (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
              (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) +
              (∑ a ∈ Su, ∑ b ∈ Su, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) +
              (∑ a ∈ Sl, ∑ b ∈ Su, stepAct h hsum (Equiv.swap a b) X (w, T)) := by
            rw [← hU_w, Finset.sum_union hdisj]
            simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
            have hcross : (∑ a ∈ Sl, ∑ b ∈ Su, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) +
                (∑ a ∈ Su, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
                ∑ a ∈ Sl, ∑ b ∈ Su, stepAct h hsum (Equiv.swap a b) X (w, T) := by
              conv_lhs => arg 2; rw [Finset.sum_comm]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hne_ab : a ≠ b := fun e => Finset.disjoint_left.mp hdisj ha (e ▸ hb)
              rcases lt_or_gt_of_ne hne_ab with hlt | hgt
              · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
              · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add, Equiv.swap_comm]
            linarith
          have hll : ∑ a ∈ Sl, ∑ b ∈ Sl, (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
              ((letterEps h l * ((pop l).choose 2 : ℤ) : ℤ) : ℂ) * X (w, T) := by
            have hpt : ∀ a ∈ Sl, ∀ b ∈ Sl,
                (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
                if a < b then ((letterEps h l : ℤ) : ℂ) * X (w, T) else 0 := fun a ha b hb => by
              by_cases hab : a < b
              · rw [ite_eq_left hab, ite_eq_left hab]
                exact hswap_same w l (ne_of_lt hab) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 X T
              · simp [hab]
            rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb]
            have hcp : ∑ a ∈ Sl, ∑ b ∈ Sl, (if a < b then (1 : ℕ) else 0) = Sl.card.choose 2 := by
              have h2 : (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then (1 : ℕ) else 0) =
                  ∑ i : Fin Sl.card, ∑ k : Fin Sl.card, if i < k then (1 : ℕ) else 0 := by
                rw [← Finset.sum_attach Sl]
                refine Fintype.sum_equiv (Sl.orderIsoOfFin rfl).symm.toEquiv _ _ fun a => ?_
                rw [← Finset.sum_attach Sl]
                refine Fintype.sum_equiv (Sl.orderIsoOfFin rfl).symm.toEquiv _ _ fun b => ?_
                have hiff : a.1 < b.1 ↔ (Sl.orderIsoOfFin rfl).symm a < (Sl.orderIsoOfFin rfl).symm b := by
                  simpa only [Subtype.mk_lt_mk] using ((Sl.orderIsoOfFin rfl).symm.lt_iff_lt (a := a) (b := b)).symm
                by_cases h : a.1 < b.1 <;> simp [h, hiff]
              rw [h2, Finset.sum_comm]
              have hin : ∀ k : Fin Sl.card, ∑ i : Fin Sl.card, (if i < k then (1 : ℕ) else 0) = k.val := by
                intro k; rw [← Finset.card_filter]
                have hbi : (Finset.univ.filter fun i : Fin Sl.card => i < k).card = (Finset.range k.val).card :=
                  Finset.card_bij (fun i _ => i.val)
                    (fun i hi => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2))
                    (fun _ _ _ _ e => Fin.ext e)
                    (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
                rw [hbi, Finset.card_range]
              simp_rw [hin, Fin.sum_univ_eq_sum_range]
              generalize Sl.card = n
              induction n with
              | zero => simp
              | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            have hpull : ∑ a ∈ Sl, ∑ b ∈ Sl, (if a < b then ((letterEps h l : ℤ) : ℂ) * X (w, T) else 0) =
                ((∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then (1 : ℕ) else 0 : ℕ) : ℂ) * (((letterEps h l : ℤ) : ℂ) * X (w, T)) := by
              simp_rw [Nat.cast_sum, Finset.sum_mul, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero,
                ite_mul, one_mul, zero_mul]
            rw [hpull, hcp, show Sl.card = pop l from w.2 l]; push_cast; ring
          have huu : ∑ a ∈ Su, ∑ b ∈ Su, (if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
              ((contentSum νu.1 : ℤ) : ℂ) * X (w, T) := hνu_transp w X T
          have hC_w : classInter hsum (some l) u X (w, T) =
              ∑ a ∈ Sl, ∑ b ∈ Su, stepAct h hsum (Equiv.swap a b) X (w, T) := by
            dsimp only [classInter, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← Finset.sum_subset (Finset.subset_univ Sl) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
              have hnot : w.1 a ≠ some l := fun e => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
              simp [hnot])]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_subset (Finset.subset_univ Su) (fun b _ hb => by
              have hnot : w.1 b ≠ u := fun e => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
              simp [hnot])]
            refine Finset.sum_congr rfl fun b hb => ?_
            simp [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [htot_U, hsplit4, hll, huu, ← hC_w]; push_cast; ring
        · -- Outside `mask = K`, BOTH sides are 0!
          have hL0 : classInter hsum (some l) u X (w, T) = 0 := by
            dsimp only [classInter, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            split_ifs with hab
            · dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun V _ => mul_eq_zero_of_right _ ?_)
              exact hXsupp _ (by rw [hmask_swap w a b hab.1 hab.2]; exact hw)
            · rfl
          have hR0 : ((∑ i : Fin U.card, ∑ j : Fin U.card, if i < j then ρU (Equiv.swap i j) else 0) X) (w, T) = 0 := by
            simp only [LinearMap.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hij
            · dsimp only [ρU, MonoidHom.comp_apply, stepAct, MonoidHom.coe_mk, OneHom.coe_mk,
                LinearMap.coe_mk, AddHom.coe_mk]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun V _ => mul_eq_zero_of_right _ ?_)
              refine hXsupp _ ?_
              intro heq; apply hw; funext t
              by_cases ht : t ∈ U
              · have h1 := congrFun heq ((embedSubset U (Equiv.swap i j))⁻¹ t)
                have hinvU : (embedSubset U (Equiv.swap i j))⁻¹ t ∈ U := by
                  change embedSubset U (Equiv.swap i j)⁻¹ t ∈ U
                  simp [embedSubset, dite_eq_left ht, (U.orderIsoOfFin rfl _).2]
                have hK1 : K ((embedSubset U (Equiv.swap i j))⁻¹ t) = none := (Finset.mem_filter.mp hinvU).2
                have hK2 : K t = none := (Finset.mem_filter.mp ht).2
                rw [hK1] at h1; dsimp only [mask, compStepWord] at h1 ⊢
                have heval : (embedSubset U (Equiv.swap i j)) ((embedSubset U (Equiv.swap i j))⁻¹ t) = t := by simp
                rw [heval] at h1; rw [h1, hK2]
              · have h1 := congrFun heq t; dsimp only [mask, compStepWord] at h1 ⊢
                rw [embedSubset_fix_compl U _ ht] at h1; exact h1
            · rfl
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hL0, hR0, hXsupp _ hw, mul_zero, sub_self]
      -- Now decompose `FK K = ∑ λ, centralIdem ρU λ (FK K)` and evaluate `A` on each `G_λ`!
      have hG_eigen : ∀ λ : YDiag U.card,
          A (centralIdem ρU λ (FK K)) =
            (((nu : ℤ) - (-letterEps h l) *
              (contentSum λ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) : ℤ) : ℂ) •
              centralIdem ρU λ (FK K) := by
        intro λ
        have hC := hC_eq_total (centralIdem ρU λ (FK K)) (hG_mask λ)
        have htot := congrArg (fun f : _ →ₗ[ℂ] _ => f (FK K)) (totalTransp_on_centralIdem ρU λ)
        change ((∑ i : Fin U.card, ∑ j : Fin U.card, if i < j then ρU (Equiv.swap i j) else 0) (centralIdem ρU λ (FK K))) =
          ((contentSum λ.1 : ℤ) : ℂ) • centralIdem ρU λ (FK K) at htot
        rw [htot] at hC
        dsimp only [A, signFactor]
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, hC]
        funext p
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [nu]; push_cast; ring
      -- For every `λ` with `centralIdem ρU λ (FK K) ≠ 0`, show the eigenvalue is `≥ 0` via `strip_of_isotypic_pieri`!
      have heig_nn : ∀ λ : YDiag U.card, centralIdem ρU λ (FK K) ≠ 0 →
          (0 : ℤ) ≤ (nu : ℤ) - (-letterEps h l) *
            (contentSum λ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) := by
        intro λ hneλ
        -- Since `FK K = ∑_{w : mask w = K} Xw`, some single-word component `Xw` has `centralIdem ρU λ Xw ≠ 0`!
        have hFK_sum : FK K = ∑ w : StepWord N (2 * h) pop,
            (if mask w = K then (fun p : StepBasis N (2 * h) pop τ.1 => if p.1 = w then FK K p else 0) else 0) := by
          funext ⟨w', T⟩
          rw [Finset.sum_apply, Finset.sum_eq_single w']
          · by_cases hw' : mask w' = K <;> simp [FK, hw']
          · intro w _ hw; by_cases hmw : mask w = K <;> simp [hmw, Ne.symm hw]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        rw [hFK_sum, map_sum] at hneλ
        obtain ⟨w, _, hw_ne⟩ : ∃ w ∈ (Finset.univ : Finset (StepWord N (2 * h) pop)),
            centralIdem ρU λ (if mask w = K then (fun p => if p.1 = w then FK K p else 0) else 0) ≠ 0 := by
          by_contra hall; push Not at hall; exact hneλ (Finset.sum_eq_zero hall)
        have hmw : mask w = K := by
          by_contra hnot; rw [ite_eq_right hnot, map_zero] at hw_ne; exact hw_ne rfl
        rw [ite_eq_left hmw] at hw_ne
        let Xw : StepSpace N (2 * h) pop τ.1 := fun p => if p.1 = w then FK K p else 0
        -- Conjugate `ρU` by `mergePerm (hdisj_lu w)` (placing `classSet w u` FIRST `< nu` and `classSet w (some l)` LAST `≥ nu`)!
        let Sl := classSet w.1 (some l)
        let Su := classSet w.1 u
        have hdisj : Disjoint Su Sl := (hdisj_lu w).symm
        have hU_w : Su ∪ Sl = U := by rw [Finset.union_comm]; exact hU_eq w hmw
        have hcard_Su : Su.card = nu := hclass_card w u
        have hcard_Sl : Sl.card = pop l := w.2 l
        have hcard_U' : Su.card + Sl.card = U.card := by rw [hcard_Su, hcard_Sl, hU_card]
        let πConj : Perm (Fin U.card) :=
          (finCongr hcard_U').permCongr (mergePerm hdisj)
        --Wait: `mergePerm hdisj` maps `< Su.card` to `Su` and `≥ Su.card` to `Sl` inside `Fin (Su.card + Sl.card) ≃ Fin U.card`!
        let ρ' : Perm (Fin U.card) →* (StepSpace N (2 * h) pop τ.1 →ₗ[ℂ] StepSpace N (2 * h) pop τ.1) :=
          ρU.comp ⟨fun σ => πConj * σ * πConj⁻¹, by simp, fun σ τ => by group⟩
        -- Since `centralIdem ρU λ` is central (`centralIdem_comm`), `centralIdem ρ' λ = centralIdem ρU λ`!
        have hidem_eq : centralIdem ρ' λ = centralIdem ρU λ := by
          unfold centralIdem
          congr 1
          let eC : Perm (Fin U.card) ≃ Perm (Fin U.card) :=
            { toFun := fun σ => πConj * σ * πConj⁻¹
              invFun := fun σ => πConj⁻¹ * σ * πConj
              left_inv := fun σ => by group
              right_inv := fun σ => by group }
          refine Fintype.sum_equiv eC _ _ fun σ => ?_
          dsimp only [eC, Equiv.coe_fn_mk, ρ', MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
          have hch : charN λ (πConj * σ * πConj⁻¹) = charN λ σ := charN_conj_perm λ πConj σ
          rw [hch]
        have hne' : centralIdem ρ' λ Xw ≠ 0 := by rw [hidem_eq]; exact hw_ne
        -- Check `embedLeft` of `ρ'` equals `embedSubset Su` (so `centralIdem _ νu Xw = Xw`) and
        -- `embedRight` of `ρ'` equals `embedSubset Sl` (so acts by `sgn` if `l < h` else `1`)!
        have hLeft_eq : ∀ π : Perm (Fin nu),
            embedSubset U (πConj * embedLeft (by omega : nu ≤ U.card) π * πConj⁻¹) =
            embedSubset Su ((finCongr hcard_Su).symm.permCongr π) := by
          intro π; ext t
          have hordU : ∀ j : Fin (Su.card + Sl.card),
              (U.orderIsoOfFin rfl (finCongr hcard_U' j)).1 =
              ((Su ∪ Sl).orderIsoOfFin (Finset.card_union_of_disjoint hdisj) j).1 := by
            intro j
            have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y) (h1 : X.card = Su.card + Sl.card)
                (h2 : Y.card = U.card),
                (Y.orderIsoOfFin rfl (finCongr (by rw [← h1, hXY]) j)).1 = (X.orderIsoOfFin h1 j).1 := by
              rintro X _ rfl h1 _; cases h1; rfl
            exact hhelp (Su ∪ Sl) U hU_w (Finset.card_union_of_disjoint hdisj) rfl
          by_cases htU : t ∈ U
          · have hmem' : t ∈ Su ∪ Sl := hU_w.symm ▸ htU
            let j0 : Fin U.card := (U.orderIsoOfFin rfl).symm ⟨t, htU⟩
            let k0 : Fin (Su.card + Sl.card) := (mergePerm hdisj)⁻¹ (finCongr hcard_U'.symm j0)
            have hk0_pos : ((Su ∪ Sl).orderIsoOfFin (Finset.card_union_of_disjoint hdisj) (mergePerm hdisj k0)).1 = t := by
              simp only [k0, Perm.apply_inv_self]
              rw [← hordU]; simp [j0]
            by_cases htSu : t ∈ Su
            · have hk0_lt : k0.val < Su.card := by
                by_contra hge
                rw [mergePerm_apply_ge hdisj k0 hge] at hk0_pos
                exact Finset.disjoint_left.mp hdisj htSu (hk0_pos ▸ (Sl.orderIsoOfFin rfl _).2)
              have hk0_eq : (Su.orderIsoOfFin rfl ⟨k0.val, hk0_lt⟩).1 = t := by
                rw [← mergePerm_apply_lt hdisj k0 hk0_lt, hk0_pos]
              have hval_emb : embedLeft (by omega : nu ≤ U.card) π (finCongr hcard_U' k0) =
                  finCongr hcard_U' ⟨(π ⟨k0.val, by omega⟩).val, by have := (π ⟨k0.val, by omega⟩).isLt; omega⟩ := by
                ext; unfold embedLeft; simp [show k0.val < nu by omega]
              simp only [embedSubset, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dite_eq_left htU,
                dite_eq_left htSu, Perm.mul_apply]
              change (U.orderIsoOfFin rfl (πConj (embedLeft (by omega : nu ≤ U.card) π (πConj⁻¹ j0)))).1 = _
              have hπinv : πConj⁻¹ j0 = finCongr hcard_U' k0 := by simp [πConj, k0, Equiv.permCongr_apply]
              rw [hπinv, hval_emb]
              have hπfwd : πConj (finCongr hcard_U' ⟨(π ⟨k0.val, by omega⟩).val, by have := (π ⟨k0.val, by omega⟩).isLt; omega⟩) =
                  finCongr hcard_U' (mergePerm hdisj ⟨(π ⟨k0.val, by omega⟩).val, by have := (π ⟨k0.val, by omega⟩).isLt; omega⟩) := by
                simp [πConj, Equiv.permCongr_apply]
              rw [hπfwd, hordU, mergePerm_apply_lt hdisj _ (by simp; have := (π ⟨k0.val, by omega⟩).isLt; omega)]
              congr 1; apply congrArg (Su.orderIsoOfFin rfl); apply Fin.ext
              have hsym : (Su.orderIsoOfFin rfl).symm ⟨t, htSu⟩ = ⟨k0.val, hk0_lt⟩ :=
                (Su.orderIsoOfFin rfl).injective (by simp [Subtype.ext hk0_eq.symm])
              simp [hsym, Equiv.permCongr_apply]
            · have htSl : t ∈ Sl := (Finset.mem_union.mp hmem').resolve_left htSu
              have hk0_ge : ¬ k0.val < Su.card := by
                intro hlt; rw [mergePerm_apply_lt hdisj k0 hlt] at hk0_pos
                exact htSu (hk0_pos ▸ (Su.orderIsoOfFin rfl _).2)
              have hval_emb : embedLeft (by omega : nu ≤ U.card) π (finCongr hcard_U' k0) = finCongr hcard_U' k0 := by
                ext; unfold embedLeft; simp [show ¬ k0.val < nu by omega]
              simp only [embedSubset, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dite_eq_left htU,
                dite_eq_right htSu, Perm.mul_apply]
              change (U.orderIsoOfFin rfl (πConj (embedLeft (by omega : nu ≤ U.card) π (πConj⁻¹ j0)))).1 = t
              have hπinv : πConj⁻¹ j0 = finCongr hcard_U' k0 := by simp [πConj, k0, Equiv.permCongr_apply]
              rw [hπinv, hval_emb, show πConj (finCongr hcard_U' k0) = j0 by simp [πConj, k0, Equiv.permCongr_apply]]
              simp [j0]
          · have htSu : t ∉ Su := fun h => htU (hU_w ▸ Finset.mem_union_left Sl h)
            simp [embedSubset, dite_eq_right htU, dite_eq_right htSu]
        have hRight_eq : ∀ π : Perm (Fin (pop l)),
            embedSubset U (πConj * embedRight hU_card.symm π * πConj⁻¹) =
            embedSubset Sl ((finCongr hcard_Sl).symm.permCongr π) := by
          intro π; ext t
          have hordU : ∀ j : Fin (Su.card + Sl.card),
              (U.orderIsoOfFin rfl (finCongr hcard_U' j)).1 =
              ((Su ∪ Sl).orderIsoOfFin (Finset.card_union_of_disjoint hdisj) j).1 := by
            intro j
            have hhelp : ∀ (X Y : Finset (Fin N)) (hXY : X = Y) (h1 : X.card = Su.card + Sl.card),
                (Y.orderIsoOfFin rfl (finCongr (by rw [← h1, hXY]) j)).1 = (X.orderIsoOfFin h1 j).1 := by
              rintro X _ rfl h1; cases h1; rfl
            exact hhelp (Su ∪ Sl) U hU_w (Finset.card_union_of_disjoint hdisj)
          by_cases htU : t ∈ U
          · have hmem' : t ∈ Su ∪ Sl := hU_w.symm ▸ htU
            let j0 : Fin U.card := (U.orderIsoOfFin rfl).symm ⟨t, htU⟩
            let k0 : Fin (Su.card + Sl.card) := (mergePerm hdisj)⁻¹ (finCongr hcard_U'.symm j0)
            have hk0_pos : ((Su ∪ Sl).orderIsoOfFin (Finset.card_union_of_disjoint hdisj) (mergePerm hdisj k0)).1 = t := by
              simp only [k0, Perm.apply_inv_self]
              rw [← hordU]; simp [j0]
            by_cases htSl : t ∈ Sl
            · have hk0_ge : ¬ k0.val < Su.card := by
                intro hlt; rw [mergePerm_apply_lt hdisj k0 hlt] at hk0_pos
                exact Finset.disjoint_right.mp hdisj htSl (hk0_pos ▸ (Su.orderIsoOfFin rfl _).2)
              have hk0_eq : (Sl.orderIsoOfFin rfl ⟨k0.val - Su.card, by omega⟩).1 = t := by
                rw [← mergePerm_apply_ge hdisj k0 hk0_ge, hk0_pos]
              have hval_emb : embedRight hU_card.symm π (finCongr hcard_U' k0) =
                  finCongr hcard_U' ⟨Su.card + (π ⟨k0.val - Su.card, by omega⟩).val,
                    by have := (π ⟨k0.val - Su.card, by omega⟩).isLt; omega⟩ := by
                ext; unfold embedRight; simp [show ¬ k0.val < nu by omega, hcard_Su]
              simp only [embedSubset, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dite_eq_left htU,
                dite_eq_left htSl, Perm.mul_apply]
              change (U.orderIsoOfFin rfl (πConj (embedRight hU_card.symm π (πConj⁻¹ j0)))).1 = _
              have hπinv : πConj⁻¹ j0 = finCongr hcard_U' k0 := by simp [πConj, k0, Equiv.permCongr_apply]
              rw [hπinv, hval_emb]
              have hπfwd : πConj (finCongr hcard_U' ⟨Su.card + (π ⟨k0.val - Su.card, by omega⟩).val,
                    by have := (π ⟨k0.val - Su.card, by omega⟩).isLt; omega⟩) =
                  finCongr hcard_U' (mergePerm hdisj ⟨Su.card + (π ⟨k0.val - Su.card, by omega⟩).val,
                    by have := (π ⟨k0.val - Su.card, by omega⟩).isLt; omega⟩) := by
                simp [πConj, Equiv.permCongr_apply]
              rw [hπfwd, hordU, mergePerm_apply_ge hdisj _ (by simp)]
              congr 1; apply congrArg (Sl.orderIsoOfFin rfl); apply Fin.ext
              have hsym : (Sl.orderIsoOfFin rfl).symm ⟨t, htSl⟩ = ⟨k0.val - Su.card, by omega⟩ :=
                (Sl.orderIsoOfFin rfl).injective (by simp [Subtype.ext hk0_eq.symm])
              simp [hsym, Equiv.permCongr_apply]
            · have htSu : t ∈ Su := (Finset.mem_union.mp hmem').resolve_right htSl
              have hk0_lt : k0.val < Su.card := by
                by_contra hge; rw [mergePerm_apply_ge hdisj k0 hge] at hk0_pos
                exact htSl (hk0_pos ▸ (Sl.orderIsoOfFin rfl _).2)
              have hval_emb : embedRight hU_card.symm π (finCongr hcard_U' k0) = finCongr hcard_U' k0 := by
                ext; unfold embedRight; simp [show k0.val < nu by omega]
              simp only [embedSubset, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dite_eq_left htU,
                dite_eq_right htSl, Perm.mul_apply]
              change (U.orderIsoOfFin rfl (πConj (embedRight hU_card.symm π (πConj⁻¹ j0)))).1 = t
              have hπinv : πConj⁻¹ j0 = finCongr hcard_U' k0 := by simp [πConj, k0, Equiv.permCongr_apply]
              rw [hπinv, hval_emb, show πConj (finCongr hcard_U' k0) = j0 by simp [πConj, k0, Equiv.permCongr_apply]]
              simp [j0]
          · have htSl : t ∉ Sl := fun h => htU (hU_w ▸ Finset.mem_union_right Su h)
            simp [embedSubset, dite_eq_right htU, dite_eq_right htSl]
        have hXw_L : centralIdem (ρ'.comp ⟨embedLeft (by omega : nu ≤ U.card),
            by ext k; unfold embedLeft; by_cases h : k.val < nu <;> simp [h],
            fun σ τ => embedLeft_mul _ σ τ⟩) νu Xw = Xw := by
          have hhom : ρ'.comp ⟨embedLeft (by omega : nu ≤ U.card),
              by ext k; unfold embedLeft; by_cases h : k.val < nu <;> simp [h],
              fun σ τ => embedLeft_mul _ σ τ⟩ =
              (stepAct h hsum).comp (embedSubset Su).comp
                ⟨(finCongr hcard_Su).symm.permCongr, by simp, fun _ _ => by simp⟩ := by
            ext π X p; dsimp only [ρ', MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [hLeft_eq π]
          rw [hhom]; exact hνu_idem w hmw
        have hXw_R : ∀ π : Perm (Fin (pop l)), ρ' (embedRight hU_card.symm π) Xw =
            (if decide (l.val < h) then ((Perm.sign π : ℤ) : ℂ) else 1) • Xw := by
          intro π
          dsimp only [ρ', ρU, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hRight_eq π]
          refine perm_induction_adjSwap
            (P := fun π => stepAct h hsum (embedSubset Sl ((finCongr hcard_Sl).symm.permCongr π)) Xw =
              (if decide (l.val < h) then ((Perm.sign π : ℤ) : ℂ) else 1) • Xw) ?_ ?_ π
          · simp [map_one]
          · intro i hi ρ ih
            rw [map_mul, map_mul, map_mul, LinearMap.mul_apply, ih, map_smul, map_mul]
            have hsw : embedSubset Sl ((finCongr hcard_Sl).symm.permCongr (adjSwap i hi)) =
                Equiv.swap (Sl.orderIsoOfFin hcard_Sl ⟨i, by omega⟩).1
                  (Sl.orderIsoOfFin hcard_Sl ⟨i + 1, hi⟩).1 := by
              unfold adjSwap; rw [Equiv.permCongr_swap, embedSubset_swap]
              congr 1 <;> (cases hcard_Sl; rfl)
            rw [hsw]
            let a := Sl.orderIsoOfFin hcard_Sl ⟨i, by omega⟩
            let b := Sl.orderIsoOfFin hcard_Sl ⟨i + 1, hi⟩
            have hab : a.1 ≠ b.1 := fun e => by
              have := congrArg Fin.val ((Sl.orderIsoOfFin hcard_Sl).injective (Subtype.ext e))
              dsimp at this; omega
            have hsw_Xw : stepAct h hsum (Equiv.swap a.1 b.1) Xw = ((letterEps h l : ℤ) : ℂ) • Xw := by
              funext ⟨w', T⟩
              have hcomp_w : compStepWord w (Equiv.swap a.1 b.1) = w := by
                apply Subtype.ext; funext t; dsimp only [compStepWord]
                have ha := (Finset.mem_filter.mp a.2).2
                have hb := (Finset.mem_filter.mp b.2).2
                by_cases h1 : t = a.1
                · subst h1; simp [ha, hb]
                · by_cases h2 : t = b.1
                  · subst h2; simp [ha, hb]
                  · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hiff : compStepWord w' (Equiv.swap a.1 b.1) = w ↔ w' = w := by
                constructor
                · intro he; have := congrArg (fun x => compStepWord x (Equiv.swap a.1 b.1)) he
                  rw [hcomp_w] at this
                  have hinv : compStepWord (compStepWord w' (Equiv.swap a.1 b.1)) (Equiv.swap a.1 b.1) = w' :=
                    Subtype.ext (funext fun t => by simp [compStepWord])
                  rwa [hinv] at this
                · rintro rfl; exact hcomp_w
              by_cases hww : w' = w
              · subst hww
                exact hswap_same w l hab (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2 Xw T
              · simp only [Pi.smul_apply, smul_eq_mul, Xw, ite_eq_right hww, mul_zero]
                dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun V _ => ?_)
                simp [mt hiff.mp hww]
            rw [hsw_Xw, smul_smul]
            have hsgn : Perm.sign (adjSwap i hi) = -1 := by
              unfold adjSwap; exact Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
            rw [hsgn]; unfold letterEps; by_cases hl : l.val < h <;> simp [hl, mul_comm]
        have hstrip := strip_of_isotypic_pieri hU_card.symm ρ' λ νu (decide (l.val < h)) hne' hXw_L hXw_R
        by_cases hl : l.val < h
        · simp only [decide_eq_true hl, ↓reduceIte] at hstrip
          have hbd := vertStrip_content_le hstrip
          have hdiff : λ.1.cells.card - νu.1.cells.card = pop l := by rw [λ.2, νu.2, hU_card]; omega
          rw [hdiff, νu.2] at hbd
          simp only [letterEps, ite_eq_left hl]
          linarith
        · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at hstrip
          have hbd := horizStrip_content_ge hstrip
          have hdiff : λ.1.cells.card - νu.1.cells.card = pop l := by rw [λ.2, νu.2, hU_card]; omega
          rw [hdiff, νu.2] at hbd
          simp only [letterEps, ite_eq_right hl]
          linarith
      -- Finally, `FK K = ∑ λ, centralIdem ρU λ (FK K)` with orthogonal summands gives `Re ⟨FK K, A (FK K)⟩ ≥ 0`!
      have hidem_sa : ∀ (λ : YDiag U.card) (X Y),
          ∑ p, conj (X p) * centralIdem ρU λ Y p = ∑ p, conj (centralIdem ρU λ X p) * Y p := by
        intro λ X Y
        have hunit_adj : ∀ (π : Perm (Fin U.card)) (X Y),
            ∑ p, conj (X p) * ρU π Y p = ∑ p, conj (ρU π⁻¹ X p) * Y p := by
          intro π X Y
          have h := hρU_unit π (ρU π⁻¹ X) Y
          rw [← LinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearMap.one_apply] at h
          exact h.symm
        unfold centralIdem
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, map_mul, map_sum, Complex.conj_div, Complex.conj_natCast, starRingEnd_self_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Fintype.sum_equiv (Equiv.inv (Perm (Fin U.card))) _ _ fun π => ?_
        dsimp only [Equiv.inv_apply]
        have hL : ∑ p, conj (X p) * ((Fintype.card (SYT λ.1) : ℂ) / ((U.card).factorial : ℂ) *
            (conj (charN λ π) * ρU π Y p)) =
            (Fintype.card (SYT λ.1) : ℂ) / ((U.card).factorial : ℂ) *
            conj (charN λ π) * ∑ p, conj (X p) * ρU π Y p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hR : ∑ p, (Fintype.card (SYT λ.1) : ℂ) / ((U.card).factorial : ℂ) *
            (charN λ π⁻¹ * conj (ρU π⁻¹ X p)) * Y p =
            (Fintype.card (SYT λ.1) : ℂ) / ((U.card).factorial : ℂ) *
            charN λ π⁻¹ * ∑ p, conj (ρU π⁻¹ X p) * Y p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hL, hR, charN_conj λ π, hunit_adj π X Y]
      have hFK_dec : FK K = ∑ λ : YDiag U.card, centralIdem ρU λ (FK K) := by
        have hs := congrArg (fun f : _ →ₗ[ℂ] _ => f (FK K)) (sum_centralIdem ρU)
        rw [LinearMap.sum_apply, LinearMap.one_apply] at hs
        exact hs.symm
      have horth : ∀ λ μ : YDiag U.card, λ ≠ μ →
          ∑ p, conj (centralIdem ρU λ (FK K) p) * centralIdem ρU μ (FK K) p = 0 := by
        intro λ μ hne
        rw [← hidem_sa λ (FK K) (centralIdem ρU μ (FK K))]
        have h0 : centralIdem ρU λ (centralIdem ρU μ (FK K)) = 0 := by
          rw [← LinearMap.mul_apply, centralIdem_mul, ite_eq_right hne, LinearMap.zero_apply]
        simp [h0]
      have hquad : ∑ p, conj (FK K p) * A (FK K) p =
          ∑ λ : YDiag U.card,
            (((nu : ℤ) - (-letterEps h l) *
              (contentSum λ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) : ℤ) : ℂ) *
            ∑ p, conj (centralIdem ρU λ (FK K) p) * centralIdem ρU λ (FK K) p := by
        conv_lhs => rw [hFK_dec]
        rw [map_sum]
        simp_rw [hG_eigen, Finset.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext λ; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun λ _ => ?_
        rw [Finset.sum_eq_single λ]
        · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        · intro μ _ hμne
          simp only [Pi.smul_apply, smul_eq_mul]
          have hpull : ∑ p, conj (centralIdem ρU λ (FK K) p) *
              ((((nu : ℤ) - (-letterEps h l) *
                (contentSum μ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) : ℤ) : ℂ) *
                centralIdem ρU μ (FK K) p) =
              (((nu : ℤ) - (-letterEps h l) *
                (contentSum μ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) : ℤ) : ℂ) *
              ∑ p, conj (centralIdem ρU λ (FK K) p) * centralIdem ρU μ (FK K) p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, horth λ μ hμne.symm, mul_zero]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      rw [hquad, Complex.re_sum]
      refine Finset.sum_nonneg fun λ _ => ?_
      have hns : ∑ p, conj (centralIdem ρU λ (FK K) p) * centralIdem ρU λ (FK K) p =
          ((∑ p, Complex.normSq (centralIdem ρU λ (FK K) p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj]
      rw [hns]
      change 0 ≤ (((((nu : ℤ) - (-letterEps h l) *
        (contentSum λ.1 - contentSum νu.1 - letterEps h l * ((pop l).choose 2 : ℤ)) : ℤ) : ℝ) : ℂ) *
        ((∑ p, Complex.normSq (centralIdem ρU λ (FK K) p) : ℝ) : ℂ)).re
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      by_cases h0 : centralIdem ρU λ (FK K) = 0
      · simp [h0]
      · exact mul_nonneg (Int.cast_nonneg.mpr (heig_nn λ h0)) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    · -- Empty fiber: `FK K = 0`!
      have h0 : FK K = 0 := by
        funext p; simp only [FK, Pi.zero_apply]
        exact ite_eq_right fun he => hnonempty ⟨p.1, he⟩
      rw [h0, map_zero]; simp
  refine ⟨hpsd, fun F h0 => ?_⟩
  -- Hermitian PSD operator with `Re ⟨F, A F⟩ = 0` satisfies `A F = 0` (standard `t ↦ Re ⟨F - t A F, A (F - t A F)⟩ ≥ 0`)!
  have hAF0 : ∑ p, Complex.normSq (A F p) = 0 := by
    by_contra hne0
    have hpos : 0 < ∑ p, Complex.normSq (A F p) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hne0)
    -- Test `F_t := F - (t : ℂ) • A F` for any real `t`:
    -- `Re ⟨F_t, A F_t⟩ = Re ⟨F, A F⟩ - 2 t ‖AF‖² + t² Re ⟨AF, A² F⟩ ≥ 0`!
    have hpoly : ∀ t : ℝ, 0 ≤ -2 * t * (∑ p, Complex.normSq (A F p)) +
        t ^ 2 * (∑ p, conj (A F p) * A (A F) p).re := by
      intro t
      have ht := hpsd (F - (t : ℂ) • A F)
      have hexp : ∑ p, conj ((F - (t : ℂ) • A F) p) * A (F - (t : ℂ) • A F) p =
          (∑ p, conj (F p) * A F p) - (t : ℂ) * (∑ p, conj (F p) * A (A F) p) -
          (t : ℂ) * (∑ p, conj (A F p) * A F p) +
          ((t ^ 2 : ℝ) : ℂ) * (∑ p, conj (A F p) * A (A F) p) := by
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.conj_ofReal,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by push_cast; ring
      rw [hexp, hA_sa F (A F)] at ht
      have hns : (∑ p, conj (A F p) * A F p) = ((∑ p, Complex.normSq (A F p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj]
      rw [hns] at ht
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, h0] at ht
      linarith
    let C := (∑ p, conj (A F p) * A (A F) p).re
    let B := ∑ p, Complex.normSq (A F p)
    have ht0 := hpoly (B / (|C| + 1))
    have hd : 0 < |C| + 1 := by positivity
    have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have h1 : (B / (|C| + 1)) ^ 2 * C ≤ (B / (|C| + 1)) ^ 2 * (|C| + 1) :=
      mul_le_mul_of_nonneg_left hC_le (sq_nonneg _)
    have h2 : (B / (|C| + 1)) ^ 2 * (|C| + 1) = B ^ 2 / (|C| + 1) := by field_simp [hd.ne']
    have h3 : -2 * (B / (|C| + 1)) * B = -(2 * B ^ 2 / (|C| + 1)) := by ring
    have h4 : 0 < B ^ 2 / (|C| + 1) := div_pos (sq_pos_of_pos hpos) hd
    linarith
  funext p
  have h0p := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (A F q)).mp hAF0 p (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp h0p

/-- On any `StepSpace N k pop τ`, swapping two distinct positions with the same letter `some c`
acts by the scalar `letterEps h c` (`-1` if `c < h`, `+1` if `h ≤ c`). -/
theorem stepAct_swap_same {N h k r : ℕ} {pop : Fin k → ℕ} {τ : YDiag r}
    (hsum : r + ∑ j : Fin k, pop j = N) (w : StepWord N k pop) (c : Fin k)
    {a b : Fin N} (hab : a ≠ b) (ha : w.1 a = some c) (hb : w.1 b = some c)
    (X : StepSpace N k pop τ.1) (T : SYT τ.1) :
    stepAct h hsum (Equiv.swap a b) X (w, T) = ((letterEps h c : ℤ) : ℂ) * X (w, T) := by
  have hcomp : compStepWord w (Equiv.swap a b) = w := by
    apply Subtype.ext; funext t; dsimp only [compStepWord]
    by_cases h1 : t = a
    · subst h1; simp [ha, hb]
    · by_cases h2 : t = b
      · subst h2; simp [ha, hb]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hres_fix : ∀ t ∈ resSet w.1, Equiv.swap a b t = t := fun t ht => by
    have ht' := (Finset.mem_filter.mp ht).2
    exact Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e, ha] at ht'; exact Option.noConfusion ht')
      (fun e => by rw [e, hb] at ht'; exact Option.noConfusion ht')
  have hres_one : inducedPerm (resSet w.1) (Equiv.swap a b) = 1 :=
    (inducedPerm_of_fix _ _ hres_fix).2
  dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hres_one, map_one, yMatN_one, hcomp]
  rw [Finset.sum_eq_single T (fun U _ hU => by simp [Matrix.one_apply_ne (Ne.symm hU)])
    (fun hn => (hn (Finset.mem_univ _)).elim)]
  simp only [Matrix.one_apply_eq, one_mul]
  congr 1
  by_cases hc : c.val < h
  · have haO : a ∈ oddSet h w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, isOddClass, hc]⟩
    have hbO : b ∈ oddSet h w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb, isOddClass, hc]⟩
    rw [(inducedPerm_swap_mem (oddSet h w.1) haO hbO).2,
      Perm.sign_swap (fun e => hab (congrArg Subtype.val ((oddSet h w.1 |>.orderIsoOfFin rfl).symm.injective e)))]
    simp [letterEps, hc]
  · have hodd_fix : ∀ t ∈ oddSet h w.1, Equiv.swap a b t = t := fun t ht => by
      have ht' := (Finset.mem_filter.mp ht).2
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => by rw [e, ha] at ht'; simp [isOddClass, hc] at ht')
        (fun e => by rw [e, hb] at ht'; simp [isOddClass, hc] at ht')
    rw [(inducedPerm_of_fix _ _ hodd_fix).2, map_one]
    simp [letterEps, hc]

/-- On any `StepSpace N k pop τ`, summing `stepAct (swap a b)` over all ordered pairs `a < b`
in `resSet w.1` acts by the exact residual content sum `contentSum τ.1`. -/
theorem stepAct_res_transp {N h k r : ℕ} {pop : Fin k → ℕ} {τ : YDiag r}
    (hsum : r + ∑ j : Fin k, pop j = N) (w : StepWord N k pop)
    (X : StepSpace N k pop τ.1) (T : SYT τ.1) :
    (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1,
      if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
    ((contentSum τ.1 : ℤ) : ℂ) * X (w, T) := by
  have hrc : (resSet w.1).card = r := card_resSet_eq hsum w
  have hterm : ∀ a ∈ resSet w.1, ∀ b ∈ resSet w.1, a < b →
      stepAct h hsum (Equiv.swap a b) X (w, T) =
      (yMatN τ (Equiv.swap (finCongr hrc ((resSet w.1 |>.orderIsoOfFin rfl).symm ⟨a, ‹_›⟩))
        (finCongr hrc ((resSet w.1 |>.orderIsoOfFin rfl).symm ⟨b, ‹_›⟩))) *ᵥ fun V => X (w, V)) T := by
    intro a ha b hb hab
    have hcomp : compStepWord w (Equiv.swap a b) = w := by
      apply Subtype.ext; funext t; dsimp only [compStepWord]
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      by_cases h1 : t = a
      · subst h1; simp [ha', hb']
      · by_cases h2 : t = b
        · subst h2; simp [ha', hb']
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hodd_fix : ∀ t ∈ oddSet h w.1, Equiv.swap a b t = t := fun t ht => by
      have ht' := (Finset.mem_filter.mp ht).2
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => by rw [e, ha'] at ht'; simp [isOddClass] at ht')
        (fun e => by rw [e, hb'] at ht'; simp [isOddClass] at ht')
    dsimp only [stepAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [(inducedPerm_of_fix _ _ hodd_fix).2, map_one, Units.val_one, Int.cast_one, one_mul,
      (inducedPerm_swap_mem (resSet w.1) ha hb).2, Equiv.permCongr_swap, hcomp]
    rfl
  have hsum_eq : (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1,
        if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
      ((∑ i : Fin r, ∑ j : Fin r, if i < j then yMatN τ (Equiv.swap i j) else 0) *ᵥ fun V => X (w, V)) T := by
    let eR := (resSet w.1).orderIsoOfFin hrc
    have h1 : (∑ a ∈ resSet w.1, ∑ b ∈ resSet w.1, if a < b then stepAct h hsum (Equiv.swap a b) X (w, T) else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then (yMatN τ (Equiv.swap i j) *ᵥ fun V => X (w, V)) T else 0 := by
      rw [← Finset.sum_attach (resSet w.1)]
      refine (Fintype.sum_equiv eR.symm.toEquiv _ _ fun a => ?_)
      rw [← Finset.sum_attach (resSet w.1)]
      refine (Fintype.sum_equiv eR.symm.toEquiv _ _ fun b => ?_)
      have hlt_iff : a.1 < b.1 ↔ eR.symm a < eR.symm b := by
        simpa only [Subtype.mk_lt_mk] using (eR.symm.lt_iff_lt (a := a) (b := b)).symm
      by_cases hab : a.1 < b.1
      · rw [ite_eq_left hab, ite_eq_left (hlt_iff.mp hab), hterm a.1 a.2 b.1 b.2 hab]
        have hcast : ∀ x : ↥(resSet w.1),
            finCongr hrc ((resSet w.1).orderIsoOfFin rfl |>.symm x) = eR.symm x := by
          intro x; cases hrc; rfl
        rw [hcast a, hcast b]
      · rw [ite_eq_right hab, ite_eq_right (mt hlt_iff.mpr hab)]
    rw [h1]
    simp only [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j <;> simp [hij]
  rw [hsum_eq]
  have htot : ∑ i : Fin r, ∑ j : Fin r, (if i < j then yMatN τ (Equiv.swap i j) else 0) =
      ((contentSum τ.1 : ℤ) : ℂ) • (1 : Matrix (SYT τ.1) (SYT τ.1) ℂ) := by
    have hs : ∑ i : Fin r, ∑ j : Fin r, (if i < j then yMatN τ (Equiv.swap i j) else 0) =
        ∑ k : Fin τ.1.cells.card, jmMat τ.1 k.val k.isLt := by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (finCongr τ.2.symm) _ _ fun j => ?_
      rw [← Finset.sum_filter]; unfold jmMat yMatN
      refine Finset.sum_bij (fun i hi => ⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (finCongr τ.2.symm j).val → ℕ) h)
      · intro a _; exact ⟨⟨a.val, by have := a.isLt; simp at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simpa using a.isLt)⟩, rfl⟩
      · intro i _; rw [permCongr_swap]; rfl
    rw [hs, totalTransp_eq_contentSum]
  rw [htot, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Positions in `w` carrying residual `none` or any letter `≥ k`. -/
def tailSet (k : ℕ) {N m : ℕ} (w : Fin N → StepClass m) : Finset (Fin N) :=
  Finset.univ.filter fun t =>
    match w t with
    | none => True
    | some j => k ≤ j.val

/-- Full `m`-step `S_N`-equivariant isometry from `SYT μ` into `StepSpace N m`, together with the
exact conditional Casimir identity on `tailSet k w.1` for every `k ≤ m`! -/
theorem exists_iterSignedEmbed_casimir {N : ℕ} (μ : YDiag N) (h : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ 2 * h),
      let popM : Fin m → ℕ := fun l => peelPop μ.1 h ⟨l.val, by omega⟩
      let τM : YDiag (peelDiag μ.1 h m).cells.card := ⟨peelDiag μ.1 h m, rfl⟩
      have hsumM : τM.1.cells.card + ∑ l : Fin m, popM l = N := by
        rw [← μ.2]; exact peelDiag_card_add_sum μ.1 h m hm
      ∃ E : (SYT μ.1 → ℂ) →ₗ[ℂ] StepSpace N m popM τM.1,
        (∀ u v, ∑ p, conj (E u p) * E v p = ∑ T, conj (u T) * v T) ∧
        (∀ (σ : Perm (Fin N)) (v), E (yMatN μ σ *ᵥ v) = stepAct h hsumM σ (E v)) ∧
        (∀ (v : SYT μ.1 → ℂ) (k : ℕ) (_ : k ≤ m) (w : StepWord N m popM) (T : SYT τM.1),
          (∑ a ∈ tailSet k w.1, ∑ b ∈ tailSet k w.1,
            if a < b then stepAct h hsumM (Equiv.swap a b) (E v) (w, T) else 0) =
          ((contentSum (peelDiag μ.1 h k) : ℤ) : ℂ) * E v (w, T)) := by
  intro m
  induction m with
  | zero =>
    intro hm popM τM hsumM
    obtain ⟨E, hE_iso, hE_equiv⟩ := exists_iterSignedEmbed μ h 0 hm
    refine ⟨E, hE_iso, hE_equiv, fun v k hk w T => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have htail : tailSet 0 w.1 = resSet w.1 := by
      ext t; simp only [tailSet, resSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hw : w.1 t with
      | none => simp
      | some j => exact Fin.elim0 j
    rw [htail]
    exact stepAct_res_transp hsumM w (E v) T
  | succ m ih =>
    intro hm popM τM hsumM
    obtain ⟨Eprev, hE_iso, hE_equiv, hE_cas⟩ := ih (by omega)
    let τPrev : YDiag (peelDiag μ.1 h m).cells.card := ⟨peelDiag μ.1 h m, rfl⟩
    have hrm : τM.1.cells.card + peelPop μ.1 h ⟨m, by omega⟩ = τPrev.1.cells.card :=
      peelDiag_step_card μ.1 h ⟨m, by omega⟩
    have hνν : τM.1 ≤ τPrev.1 := peelDiag_step_le μ.1 h m
    have hstrip : if decide (m < h) then IsVertStrip τM.1 τPrev.1 else IsHorizStrip τM.1 τPrev.1 := by
      by_cases hmh : m < h
      · simp only [decide_eq_true hmh, ↓reduceIte]; exact peelDiag_step_vert μ.1 hmh
      · simp only [decide_eq_false hmh, Bool.false_eq_true, ↓reduceIte]; exact peelDiag_step_horiz μ.1 (not_lt.mp hmh)
    have hsumPrev : τPrev.1.cells.card + ∑ l : Fin m, popM l.castSucc = N := by
      rw [← μ.2]; exact peelDiag_card_add_sum μ.1 h m (by omega)
    obtain ⟨L, hL_iso, hL_equiv, hL_loc⟩ :=
      exists_stepLift (N := N) (h := h) (k := m) (pop := popM) (by omega) rfl hrm hsumPrev hνν hstrip
    refine ⟨L.comp Eprev,
      fun u v => (hL_iso (Eprev u) (Eprev v)).trans (hE_iso u v),
      fun σ v => by simp only [LinearMap.comp_apply, hE_equiv σ v, hL_equiv σ (Eprev v)],
      fun v k hk w T => ?_⟩
    by_cases hkm : k = m + 1
    · subst hkm
      have htail : tailSet (m + 1) w.1 = resSet w.1 := by
        ext t; simp only [tailSet, resSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hw : w.1 t with
        | none => simp
        | some j => simp [show ¬ m + 1 ≤ j.val by omega]
      rw [htail]
      exact stepAct_res_transp hsumM w (L (Eprev v)) T
    · have hk_le : k ≤ m := by omega
      let U : Finset (Fin N) := tailSet k w.1
      let wPrev : StepWord N m (fun l => popM l.castSucc) :=
        ⟨fun t => match w.1 t with
          | none => none
          | some l => if hl : l.val < m then some ⟨l.val, hl⟩ else none,
         fun l => by
          have heq : (Finset.univ.filter fun t =>
              (match w.1 t with | none => none | some j => if hj : j.val < m then some ⟨j.val, hj⟩ else none) = some l) =
              Finset.univ.filter fun t => w.1 t = some l.castSucc := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hw : w.1 t with
            | none => simp
            | some j =>
              by_cases hj : j.val < m
              · simp only [dite_eq_left hj, Option.some.injEq, Fin.ext_iff, Fin.coe_castSucc]
              · simp only [dite_eq_right hj, reduceCtorEq, false_iff, Option.some.injEq]
                intro he; rw [he] at hj; exact hj l.isLt
          rw [heq, w.2 l.castSucc]⟩
      have hU_eq : U = tailSet k wPrev.1 := by
        ext t; simp only [U, tailSet, wPrev, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hw : w.1 t with
        | none => simp
        | some j =>
          by_cases hj : j.val < m
          · simp [dite_eq_left hj]
          · have hjm : j.val = m := by omega
            simp [dite_eq_right hj, hjm, hk_le]
      let Xsum : StepSpace N m (fun l => popM l.castSucc) τPrev.1 :=
        ∑ a ∈ U, ∑ b ∈ U, if a < b then stepAct h hsumPrev (Equiv.swap a b) (Eprev v) else 0
      have hL_sum : (∑ a ∈ U, ∑ b ∈ U, if a < b then stepAct h hsumM (Equiv.swap a b) (L (Eprev v)) (w, T) else 0) =
          L Xsum (w, T) := by
        simp only [Xsum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a < b
        · rw [ite_eq_left hab, ite_eq_left hab, hL_equiv (Equiv.swap a b) (Eprev v)]
        · rw [ite_eq_right hab, ite_eq_right hab, map_zero, Pi.zero_apply]
      have hloc_eq : ∀ T₀ : SYT τPrev.1,
          Xsum (wPrev, T₀) = (((contentSum (peelDiag μ.1 h k) : ℤ) : ℂ) • Eprev v) (wPrev, T₀) := by
        intro T₀
        simp only [Xsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hpt : (∑ a ∈ U, ∑ b ∈ U, (if a < b then stepAct h hsumPrev (Equiv.swap a b) (Eprev v) else 0) (wPrev, T₀)) =
            ∑ a ∈ U, ∑ b ∈ U, if a < b then stepAct h hsumPrev (Equiv.swap a b) (Eprev v) (wPrev, T₀) else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a < b <;> simp [hab]
        rw [hpt, hU_eq]
        exact hE_cas v k hk_le wPrev T₀
      change (∑ a ∈ U, ∑ b ∈ U, if a < b then stepAct h hsumM (Equiv.swap a b) (L (Eprev v)) (w, T) else 0) =
        ((contentSum (peelDiag μ.1 h k) : ℤ) : ℂ) * L (Eprev v) (w, T)
      rw [hL_sum, hL_loc w Xsum (((contentSum (peelDiag μ.1 h k) : ℤ) : ℂ) • Eprev v) hloc_eq T,
        map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Exact Eq. (7) of Section 4**: for every `N`, `μ : YDiag N`, and `h : ℕ`, there exists an
`S_N`-equivariant isometry `E` from `SYT μ` into the `2h`-step signed model
`StepSpace N (2 * h) (peelPop μ.1 h) (peelDiag μ.1 h (2 * h))` such that for EVERY vector
`v : SYT μ.1 → ℂ`, EVERY letter `l : Fin (2 * h)`, and EVERY later class `u` (`classLt (some l) u`),
`classInter hsum (some l) u (E v) = (-ε_l * N_u) • E v`! -/
theorem exists_signedColorEmbed_eq_seven {N : ℕ} (μ : YDiag N) (h : ℕ) :
    let pop : Fin (2 * h) → ℕ := peelPop μ.1 h
    let τ : YDiag (peelDiag μ.1 h (2 * h)).cells.card := ⟨peelDiag μ.1 h (2 * h), rfl⟩
    have hsum : τ.1.cells.card + ∑ l : Fin (2 * h), pop l = N := by
      rw [← μ.2]; exact peelDiag_card_add_sum μ.1 h (2 * h) le_rfl
    ∃ E : (SYT μ.1 → ℂ) →ₗ[ℂ] StepSpace N (2 * h) pop τ.1,
      (∀ u v, ∑ p, conj (E u p) * E v p = ∑ T, conj (u T) * v T) ∧
      (∀ (σ : Perm (Fin N)) (v), E (yMatN μ σ *ᵥ v) = stepAct h hsum σ (E v)) ∧
      (∀ (v : SYT μ.1 → ℂ) (l : Fin (2 * h)) (u : StepClass (2 * h)), classLt (some l) u →
        classInter hsum (some l) u (E v) =
          ((-letterEps h l : ℤ) * (classPop pop τ.1.cells.card u : ℤ) : ℂ) • E v) := by
  intro pop τ hsum
  obtain ⟨E, hE_iso, hE_equiv, hE_cas⟩ := exists_iterSignedEmbed_casimir μ h (2 * h) le_rfl
  refine ⟨E, hE_iso, hE_equiv, fun v l u hlu => ?_⟩
  let F := E v
  let signFactor : ℂ := ((-letterEps h l : ℤ) : ℂ)
  have hsf_sq : signFactor * signFactor = 1 := by
    dsimp only [signFactor, letterEps]; split_ifs <;> norm_num
  -- Step 1: Prove the sum of `classInter (some l) u' F` over all `u'` with `classLt (some l) u'`
  -- equals `((-letterEps h l) * (peelDiag μ.1 h (l.val + 1)).cells.card) • F`!
  have hsum_inter : (∑ u' : StepClass (2 * h),
      if classLt (some l) u' then classInter hsum (some l) u' F else 0) =
      (signFactor * ((peelDiag μ.1 h (l.val + 1)).cells.card : ℂ)) • F := by
    funext ⟨w, T⟩
    let Sl := classSet w.1 (some l)
    let Tl := tailSet l.val w.1
    let Tn := tailSet (l.val + 1) w.1
    have hdisj : Disjoint Sl Tn := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; omega
    have hunion : Sl ∪ Tn = Tl := by
      ext t; simp only [Sl, Tl, Tn, classSet, tailSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases hw : w.1 t with
      | none => simp
      | some j => simp only [Option.some.injEq, Fin.ext_iff]; omega
    -- Split the `a < b` sum on `Tl = Sl ⊔ Tn` into 4 pieces!
    have hsplit4 : (∑ a ∈ Tl, ∑ b ∈ Tl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) =
        (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) +
        (∑ a ∈ Tn, ∑ b ∈ Tn, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) +
        (∑ a ∈ Sl, ∑ b ∈ Tn, stepAct h hsum (Equiv.swap a b) F (w, T)) := by
      rw [← hunion, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hcross : (∑ a ∈ Sl, ∑ b ∈ Tn, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) +
          (∑ a ∈ Tn, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) =
          ∑ a ∈ Sl, ∑ b ∈ Tn, stepAct h hsum (Equiv.swap a b) F (w, T) := by
        rw [Finset.sum_comm (s := Tn) (t := Sl), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : a ≠ b := fun e => Finset.disjoint_left.mp hdisj ha (e ▸ hb)
        rcases lt_or_gt_of_ne hne with hab | hba
        · simp [hab, not_lt.mpr hab.le]
        · simp [not_lt.mpr hba.le, hba, Equiv.swap_comm]
      linear_combination hcross
    have hSl : (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) =
        ((letterEps h l : ℤ) : ℂ) * (((pop l).choose 2 : ℕ) : ℂ) * F (w, T) := by
      have hpt : ∀ a ∈ Sl, ∀ b ∈ Sl,
          (if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) =
          if a < b then ((letterEps h l : ℤ) : ℂ) * F (w, T) else 0 := by
        intro a ha b hb
        by_cases hab : a < b
        · rw [ite_eq_left hab, ite_eq_left hab,
            stepAct_swap_same hsum w l (ne_of_lt hab) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 F T]
        · rw [ite_eq_right hab, ite_eq_right hab]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb]
      have hcp : (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then (1 : ℕ) else 0) = Sl.card.choose 2 := by
        let eS := Sl.orderIsoOfFin rfl
        have h1 : (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then (1 : ℕ) else 0) =
            ∑ i : Fin Sl.card, ∑ j : Fin Sl.card, if i < j then (1 : ℕ) else 0 := by
          rw [← Finset.sum_attach Sl]
          refine Fintype.sum_equiv eS.symm.toEquiv _ _ fun a => ?_
          rw [← Finset.sum_attach Sl]
          refine Fintype.sum_equiv eS.symm.toEquiv _ _ fun b => ?_
          have hiff : a.1 < b.1 ↔ eS.symm a < eS.symm b := by
            simpa only [Subtype.mk_lt_mk] using (eS.symm.lt_iff_lt (a := a) (b := b)).symm
          by_cases hab : a.1 < b.1
          · rw [ite_eq_left hab, ite_eq_left (hiff.mp hab)]
          · rw [ite_eq_right hab, ite_eq_right (mt hiff.mpr hab)]
        rw [h1, Finset.sum_comm]
        have hin : ∀ k : Fin Sl.card, ∑ i : Fin Sl.card, (if i < k then (1 : ℕ) else 0) = k.val := by
          intro k; rw [← Finset.card_filter]
          have hbi : (Finset.univ.filter fun i : Fin Sl.card => i < k).card = (Finset.range k.val).card :=
            Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2))
              (fun _ _ _ _ e => Fin.ext e)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
          rw [hbi, Finset.card_range]
        simp_rw [hin, Fin.sum_univ_eq_sum_range]
        generalize Sl.card = n
        induction n with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hpull : (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then ((letterEps h l : ℤ) : ℂ) * F (w, T) else 0) =
          ((∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then (1 : ℕ) else 0 : ℕ) : ℂ) * (((letterEps h l : ℤ) : ℂ) * F (w, T)) := by
        simp_rw [Nat.cast_sum, Finset.sum_mul, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero,
          ite_mul, one_mul, zero_mul]
      rw [hpull, hcp, show Sl.card = pop l from w.2 l]; ring
    have hcross_eq : (∑ a ∈ Sl, ∑ b ∈ Tn, stepAct h hsum (Equiv.swap a b) F (w, T)) =
        (∑ u' : StepClass (2 * h), if classLt (some l) u' then classInter hsum (some l) u' F else 0) (w, T) := by
      rw [Finset.sum_apply]
      have hpt : ∀ u' : StepClass (2 * h),
          (if classLt (some l) u' then classInter hsum (some l) u' F else 0) (w, T) =
          ∑ a ∈ Sl, ∑ b ∈ Finset.univ, if classLt (some l) u' ∧ w.1 b = u' then stepAct h hsum (Equiv.swap a b) F (w, T) else 0 := by
        intro u'
        by_cases hlt : classLt (some l) u'
        · rw [ite_eq_left hlt]
          dsimp only [classInter, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.sum_subset (Finset.subset_univ Sl) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
            have hnot : w.1 a ≠ some l := fun e => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
            simp [hnot])]
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
          simp [(Finset.mem_filter.mp ha).2, hlt]
        · rw [ite_eq_right hlt, Pi.zero_apply]
          symm; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hlt]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ Tn)]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hlt_b : classLt (some l) (w.1 b) := by
          have hmem := (Finset.mem_filter.mp hb).2
          cases hw : w.1 b with
          | none => simp [classLt]
          | some j => rw [hw] at hmem; simp only [classLt]; omega
        rw [Finset.sum_eq_single (w.1 b)]
        · simp [hlt_b]
        · intro u' _ hu'; simp [Ne.symm hu']
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · intro b _ hnb
        refine Finset.sum_eq_zero fun u' _ => ?_
        by_cases hbu : w.1 b = u'
        · subst hbu
          have hnot : ¬ classLt (some l) (w.1 b) := by
            intro hlt; apply hnb; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            cases hw : w.1 b with
            | none => trivial
            | some j => rw [hw] at hlt; dsimp [classLt] at hlt; omega
          simp [hnot]
        · simp [hbu]
    have hcas_l := hE_cas v l.val (by omega) w T
    have hcas_n := hE_cas v (l.val + 1) (by omega) w T
    have hdiff := peelDiag_step_contentSum μ.1 h l
    change (∑ u' : StepClass (2 * h), if classLt (some l) u' then classInter hsum (some l) u' F else 0) (w, T) =
      signFactor * ((peelDiag μ.1 h (l.val + 1)).cells.card : ℂ) * F (w, T)
    rw [← hcross_eq]
    have hrel : ∑ a ∈ Sl, ∑ b ∈ Tn, stepAct h hsum (Equiv.swap a b) F (w, T) =
        (((contentSum (peelDiag μ.1 h l.val) - contentSum (peelDiag μ.1 h (l.val + 1)) -
          letterEps h l * ((pop l).choose 2 : ℤ) : ℤ) : ℂ)) * F (w, T) := by
      have h1 : ∑ a ∈ Sl, ∑ b ∈ Tn, stepAct h hsum (Equiv.swap a b) F (w, T) =
          (∑ a ∈ Tl, ∑ b ∈ Tl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) -
          (∑ a ∈ Sl, ∑ b ∈ Sl, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) -
          (∑ a ∈ Tn, ∑ b ∈ Tn, if a < b then stepAct h hsum (Equiv.swap a b) F (w, T) else 0) := by
        linear_combination -hsplit4
      rw [h1, hcas_l, hcas_n, hSl]; push_cast; ring
    rw [hrel, hdiff]
    dsimp only [signFactor, letterEps]
    by_cases hl : l.val < h
    · rw [ite_eq_left hl, ite_eq_left hl]; push_cast; ring
    · rw [ite_eq_right hl, ite_eq_right hl]; push_cast; ring
  -- Step 2: Sum of later populations equals `(peelDiag μ.1 h (l.val + 1)).cells.card`!
  have hsum_pop : (∑ u' : StepClass (2 * h),
      if classLt (some l) u' then classPop pop τ.1.cells.card u' else 0) =
      (peelDiag μ.1 h (l.val + 1)).cells.card := by
    rw [Fintype.sum_option]
    simp only [classLt, ite_true, classPop]
    have hsplit_fin : (∑ j : Fin (2 * h), pop j) =
        (∑ j : Fin (l.val + 1), pop ⟨j.val, by omega⟩) +
        (∑ j : Fin (2 * h), if l.val < j.val then pop j else 0) := by
      have hpart : (∑ j : Fin (2 * h), pop j) =
          (∑ j : Fin (2 * h), if j.val < l.val + 1 then pop j else 0) +
          (∑ j : Fin (2 * h), if l.val < j.val then pop j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < l.val + 1
        · rw [ite_eq_left hj, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right hj, ite_eq_left (by omega), zero_add]
      rw [hpart]; congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
      · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have h1 := peelDiag_card_add_sum μ.1 h (2 * h) le_rfl
    have h2 := peelDiag_card_add_sum μ.1 h (l.val + 1) (by omega)
    dsimp only [τ, pop] at h1 h2 hsplit_fin ⊢
    omega
  -- Step 3: Sum of `Re ⟨F, A_{u'} F⟩` over `{u' | classLt (some l) u'}` is 0, while each term is `≥ 0`!
  let Aop (u' : StepClass (2 * h)) : StepSpace N (2 * h) pop τ.1 →ₗ[ℂ] StepSpace N (2 * h) pop τ.1 :=
    ((classPop pop τ.1.cells.card u' : ℂ) • LinearMap.id) - signFactor • classInter hsum (some l) u'
  have hsum_A : (∑ u' : StepClass (2 * h), if classLt (some l) u' then Aop u' F else 0) = 0 := by
    have hexp : (∑ u' : StepClass (2 * h), if classLt (some l) u' then Aop u' F else 0) =
        ((∑ u' : StepClass (2 * h), if classLt (some l) u' then classPop pop τ.1.cells.card u' else 0 : ℕ) : ℂ) • F -
        signFactor • (∑ u' : StepClass (2 * h), if classLt (some l) u' then classInter hsum (some l) u' F else 0) := by
      funext p
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      by_cases hlt : classLt (some l) u'
      · simp [Aop, hlt]
      · simp [hlt]
    rw [hexp, hsum_pop, hsum_inter, smul_smul, ← mul_assoc, hsf_sq, one_mul, sub_self]
  have hsum_re0 : (∑ u' : StepClass (2 * h),
      if classLt (some l) u' then (∑ p, conj (F p) * Aop u' F p).re else 0) = 0 := by
    have hC : (∑ u' : StepClass (2 * h),
        if classLt (some l) u' then (∑ p, conj (F p) * Aop u' F p) else 0) = 0 := by
      have heq : (∑ u' : StepClass (2 * h), if classLt (some l) u' then (∑ p, conj (F p) * Aop u' F p) else 0) =
          ∑ p, conj (F p) * (∑ u' : StepClass (2 * h), if classLt (some l) u' then Aop u' F else 0) p := by
        simp_rw [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases hlt : classLt (some l) u' <;> simp [hlt]
      rw [heq, hsum_A]; simp
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum, Complex.zero_re] at hre
    simpa [apply_ite Complex.re] using hre
  have hterm_nn : ∀ u' : StepClass (2 * h),
      0 ≤ (if classLt (some l) u' then (∑ p, conj (F p) * Aop u' F p).re else 0) := by
    intro u'
    by_cases hlt : classLt (some l) u'
    · rw [ite_eq_left hlt]
      have hne : some l ≠ u' := by
        intro he; subst he; exact lt_irrefl l.val hlt
      exact (classInter_psd_bound hsum l u' hne).1 F
    · rw [ite_eq_right hlt]
  have hu_re0 : (∑ p, conj (F p) * Aop u F p).re = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => hterm_nn u').mp hsum_re0 u (Finset.mem_univ u)
    rwa [ite_eq_left hlu] at h0
  have hne_u : some l ≠ u := fun he => by subst he; exact lt_irrefl l.val hlu
  have hAu0 : Aop u F = 0 := (classInter_psd_bound hsum l u hne_u).2 F hu_re0
  -- Solve `Aop u F = 0` for `classInter hsum (some l) u F`!
  have hmul := congrArg (fun X => signFactor • X) hAu0
  simp only [Aop, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_sub,
    smul_smul, hsf_sq, one_smul, smul_zero, sub_eq_zero] at hmul
  rw [← hmul]
  congr 1
  dsimp only [signFactor]; push_cast; ring

end ClassInteractions

end SignedModel
end SecantCubic
