import SecantCubic.YoungIdempotents
import SecantCubic.YoungPieri
import SecantCubic.Residual

/-!
# Signed embeddings via saturated stars

We work in permutation coordinates. Each ordered assignment is represented
by its labellings, with the sign character on each removed column and the
trivial character on each removed row. A full first strip forces the star
sum for each individual remaining position, before summing over a class.
-/
noncomputable section
namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm YoungOrth YoungRep YoungIdem YoungPieri
open scoped Classical ComplexConjugate

namespace SignedModel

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
    rfl
  · rw [ite_eq_right hl, peelDiag_succ_even μ (not_lt.mp hl), peelPop, ite_eq_right hl, peelRow_contentSum]
    rfl

theorem peelDiag_card_add_sum (μ : YoungDiagram) (h : ℕ) (k : ℕ) (hk : k ≤ 2 * h) :
    (peelDiag μ h k).cells.card + ∑ l : Fin k, peelPop μ h ⟨l.val, by omega⟩ = μ.cells.card := by
  induction k with
  | zero => simp [peelDiag_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc, add_comm (peelDiag μ h (k + 1)).cells.card,
      add_assoc]
    have hstep := peelDiag_step_card μ h ⟨k, by omega⟩
    dsimp only at hstep
    simp only [Fin.val_last, Fin.val_castSucc]; rw [hstep, add_comm]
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
        Finset.sum_le_sum fun j hj => μ.colLen_anti _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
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
        Finset.sum_le_sum fun i hi => μ.rowLen_anti _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ ≤ ∑ i ∈ Finset.range (max (height μ) (h + 1)), μ.rowLen i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _)) (fun _ _ _ => Nat.zero_le _)
  calc
    width (peelDiag μ h (2 * h)) * (h + 1) = (h + 1) * width (peelDiag μ h (2 * h)) := mul_comm _ _
    _ ≤ (h + 1) * μ.rowLen h := Nat.mul_le_mul_left _ h1
    _ ≤ μ.cells.card := h2

end Peeling

variable {N r : ℕ}

private theorem no_extreme (μ : YDiag N) (R : Finset (Fin N)) (j : Fin N) (hj : j ∉ R)
    (e : ℂ) (he : (e = -1 ∧ R.card = height μ.1) ∨ (e = 1 ∧ R.card = width μ.1))
    (v : SYT μ.1 → ℂ)
    (hv : (∑ a ∈ R, yMatN μ (swap a j)) *ᵥ v = ((R.card : ℂ) * e) • v) : v = 0 := by
  obtain ⟨hl, σ, hc⟩ := subset_star_conj μ R j hj
  let U := yMatN μ σ
  have hh : U * Uᴴ = 1 := yMatN_unitary_right μ σ
  have hdiag : jmMat μ.1 R.card (by omega) *ᵥ (Uᴴ *ᵥ v) =
      ((R.card : ℂ) * e) • (Uᴴ *ᵥ v) := by
    rw [← hc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change Uᴴ *ᵥ (_ *ᵥ (U *ᵥ (Uᴴ *ᵥ v))) = _
    rw [Matrix.mulVec_mulVec v U Uᴴ, hh, one_mulVec, hv, mulVec_smul]
  rw [jmMat_eq_diagonal] at hdiag
  have hz : Uᴴ *ᵥ v = 0 := by
    funext T
    let k : Fin μ.1.cells.card := ⟨R.card, by omega⟩
    have hm := T.pos_mem k
    have ha : (T.pos k).1 < height μ.1 :=
      μ.1.mem_iff_lt_colLen.mp (μ.1.up_left_mem le_rfl (Nat.zero_le _) hm)
    have hb : (T.pos k).2 < width μ.1 :=
      μ.1.mem_iff_lt_rowLen.mp (μ.1.up_left_mem (Nat.zero_le _) le_rfl hm)
    have hn : (T.content k : ℂ) ≠ (R.card : ℂ) * e := by
      unfold SYT.content cellContent
      rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · rw [mul_neg_one]; exact_mod_cast (show ((T.pos k).2 : ℤ) - (T.pos k).1 ≠ -(R.card : ℤ) by omega)
      · rw [mul_one]; exact_mod_cast (show ((T.pos k).2 : ℤ) - (T.pos k).1 ≠ R.card by omega)
    have ht := congrFun hdiag T
    simp only [Matrix.mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Pi.smul_apply, smul_eq_mul] at ht
    exact (mul_eq_zero.mp (show ((T.content k : ℂ) - (R.card : ℂ) * e) * (Uᴴ *ᵥ v) T = 0
      by rw [sub_mul, sub_eq_zero]; exact ht)).resolve_left (sub_ne_zero.mpr hn)
  have := congrArg (fun x => U *ᵥ x) hz
  simpa only [mulVec_mulVec, hh, one_mulVec, mulVec_zero] using this

/-- A full first strip saturates each individual interaction with a remaining position. -/
theorem full_strip_star (μ : YDiag N) (R : Finset (Fin N)) (j : Fin N) (hj : j ∉ R)
    (e : ℂ) (he : (e = -1 ∧ R.card = height μ.1) ∨ (e = 1 ∧ R.card = width μ.1))
    (v : SYT μ.1 → ℂ)
    (hv : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → yMatN μ (swap a b) *ᵥ v = e • v) :
    ∑ a ∈ R, yMatN μ (swap a j) *ᵥ v = (-e) • v := by
  have he2 : e * e = 1 := by rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  let X := fun a => yMatN μ (swap a j)
  let D := e • v + ∑ a ∈ R, X a *ᵥ v
  have hd (a) (ha : a ∈ R) : X a *ᵥ D = e • D := by
    have haa : X a *ᵥ (X a *ᵥ v) = v := by
      unfold X
      rw [mulVec_mulVec, ← yMatN_mul, show swap a j * swap a j = (1 : Perm (Fin N)) from Equiv.ext (fun x => swap_apply_self _ _ x), yMatN_one, one_mulVec]
    have hab (b) (hb : b ∈ R.erase a) : X a *ᵥ (X b *ᵥ v) = e • X b *ᵥ v := by
      obtain ⟨hne,hbr⟩ := mem_erase.mp hb
      have haj : a ≠ j := by rintro rfl; contradiction
      have hbj : b ≠ j := by rintro rfl; contradiction
      have hg : swap a j * swap b j = swap b j * swap a b := by
        ext x
        by_cases h1 : x = a
        · simp [h1, swap_apply_of_ne_of_ne hne.symm haj]
        by_cases h2 : x = b
        · simp [h2, swap_apply_of_ne_of_ne hne.symm haj]
        by_cases h3 : x = j
        · simp [h3, swap_apply_of_ne_of_ne hne hbj, swap_apply_of_ne_of_ne haj.symm hbj.symm]
        simp [swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h2]
      unfold X
      rw [mulVec_mulVec, ← yMatN_mul, hg, yMatN_mul, ← mulVec_mulVec,
        hv a ha b hbr hne.symm, mulVec_smul]
    unfold D
    rw [← add_sum_erase R _ ha, mulVec_add, mulVec_smul, mulVec_add, haa, mulVec_sum,
      sum_congr rfl hab, ← Finset.smul_sum, smul_add, smul_smul, he2, one_smul, smul_add]
    abel
  have hz : D = 0 := by
    apply no_extreme μ R j hj e he
    rw [sum_mulVec, sum_congr rfl hd, sum_const, mul_smul, Nat.cast_smul_eq_nsmul]
  exact by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hz


open YoungPieri.SkewSYT
open scoped ComplexOrder
private theorem compression {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (U : Matrix β β ℂ) (hu : Uᴴ * U = 1)
    (x : α → ℂ) (e : ℂ) (he : star e * e = 1)
    (h : ∀ a, ∑ b, U (f a) (f b) * x b = e * x a) :
    U *ᵥ (∑ b, Pi.single (f b) (x b)) = e • (∑ b, Pi.single (f b) (x b)) := by
  let v : β → ℂ := ∑ b, Pi.single (f b) (x b)
  let w := U *ᵥ v - e • v
  have hw (a) : w (f a) = 0 := by
    simp only [w, v, mulVec_sum, mulVec_single, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      Pi.single_apply, smul_eq_mul, hf.eq_iff]
    simpa [mul_comm] using sub_eq_zero.mpr (h a)
  have hz : star v ⬝ᵥ w = 0 := by
    unfold dotProduct
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := hb; rw [hw, mul_zero]
    · simp [v,Finset.sum_apply,fun a => Ne.symm (show f a ≠ b from fun e => hb ⟨a,e⟩)]
  have hz' : star w ⬝ᵥ v = 0 := by
    simpa [dotProduct, mul_comm] using congrArg star hz
  have hn : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
  rw [show U *ᵥ v = w + e • v by unfold w; abel] at hn
  rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    hz', smul_dotProduct, hz, smul_dotProduct, dotProduct_smul, smul_smul, he] at hn
  have hw0 : w = 0 := dotProduct_star_self_eq_zero.mp (by simpa using hn)
  exact sub_eq_zero.mp hw0

variable {μ : YDiag N} {ν : YDiag r}

private theorem glue_injective (hr : r ≤ N) (hn : ν.1 ≤ μ.1) :
    Function.Injective (fun p : SYT ν.1 × SkewSYT ν.1 μ.1 => glue hn p.1 p.2) := by
  intro p q e
  have hi := (branchEquiv hr μ).symm.injective
    (a₁ := ⟨⟨ν,hn⟩,p⟩) (a₂ := ⟨⟨ν,hn⟩,q⟩) e
  exact eq_of_heq (Sigma.mk.inj hi).2

def liftStrip (hn : ν.1 ≤ μ.1) (c : SkewSYT ν.1 μ.1 → ℂ) :
    (SYT ν.1 → ℂ) →ₗ[ℂ] (SYT μ.1 → ℂ) where
  toFun x := ∑ T, ∑ S, Pi.single (glue hn T S) (x T * c S)
  map_add' x y := by simp [add_mul, Pi.single_add, sum_add_distrib]
  map_smul' z x := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply,Finset.mul_sum,mul_ite,mul_assoc]

theorem liftStrip_apply (hr : r ≤ N) (hn : ν.1 ≤ μ.1) (c : SkewSYT ν.1 μ.1 → ℂ)
    (x : SYT ν.1 → ℂ) (T : SYT ν.1) (S : SkewSYT ν.1 μ.1) :
    liftStrip hn c x (glue hn T S) = x T * c S := by
  have hi (A B) : glue hn T S = glue hn A B ↔ T = A ∧ S = B :=
    (glue_injective (μ := μ) (ν := ν) hr hn).eq_iff (a := (T,S)) (b := (A,B)) |>.trans (Prod.mk.injEq ..).to_iff
  simp [liftStrip, Finset.sum_apply, Pi.single_apply, hi, ite_and]

theorem liftStrip_prefix (hr : r ≤ N) (hn : ν.1 ≤ μ.1) (c : SkewSYT ν.1 μ.1 → ℂ)
    (x : SYT ν.1 → ℂ) (σ : Perm (Fin r)) :
    yMatN μ (embedLeft hr σ) *ᵥ liftStrip hn c x = liftStrip hn c (yMatN ν σ *ᵥ x) := by
  funext U
  obtain ⟨⟨⟨ρ,hρ⟩,T,S⟩,rfl⟩ := (branchEquiv hr μ).symm.surjective U
  change (yMatN μ (embedLeft hr σ) *ᵥ liftStrip hn c x) (glue hρ T S) = liftStrip hn c (yMatN ν σ *ᵥ x) (glue hρ T S)
  simp only [liftStrip, LinearMap.coe_mk, AddHom.coe_mk, mulVec_sum, mulVec_single,
    Finset.sum_apply, Pi.single_apply, Pi.smul_apply, Matrix.col_apply]

  simp only [yMatN_embedLeft_glue]
  by_cases h : ρ = ν
  · subst ρ
    have hi (A B) : glue hn T S = glue hn A B ↔ T = A ∧ S = B :=
      (glue_injective (μ := μ) (ν := ν) hr hn).eq_iff (a := (T,S)) (b := (A,B)) |>.trans (Prod.mk.injEq ..).to_iff
    simp [hi, ite_and, mulVec, dotProduct, mul_sum, mul_comm, mul_assoc]
  · have hi (A B) : glue hρ T S ≠ glue hn A B := fun eq => by
      have hi := (branchEquiv hr μ).symm.injective
        (a₁ := ⟨⟨ρ,hρ⟩,T,S⟩) (a₂ := ⟨⟨ν,hn⟩,A,B⟩) eq
      exact h (congrArg Subtype.val (Sigma.mk.inj hi).1)
    simp [h,hi]

variable {m : ℕ}

theorem liftStrip_suffix (h : r + m = N) (hn : ν.1 ≤ μ.1) (c : SkewSYT ν.1 μ.1 → ℂ)
    (x : SYT ν.1 → ℂ) (e : ℂ) (he : star e * e = 1)
    (hc : ∀ i hi, skewAdjMat i hi *ᵥ c = e • c) (i : ℕ) (hi : i + 1 < m) :
    yMatN μ (embedRight h (adjSwap i hi)) *ᵥ liftStrip hn c x = e • liftStrip hn c x := by
  let U := yMatN μ (embedRight h (adjSwap i hi))
  change U *ᵥ (∑ T, ∑ S, Pi.single (glue hn T S) (x T * c S)) = e • ∑ T, ∑ S, Pi.single (glue hn T S) (x T * c S)
  rw [mulVec_sum, Finset.smul_sum]
  refine sum_congr rfl fun T _ => ?_
  have hi' : i + 1 < (μ.1.cells \ ν.1.cells).card := by
    rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hn),μ.2,ν.2]; omega
  apply compression (glue hn T) (fun a b eq => congrArg Prod.snd
    (glue_injective (μ := μ) (ν := ν) (by omega) hn (a₁ := (T,a)) (a₂ := (T,b)) eq))
    U (yMatN_unitary_left _ _) (fun S => x T * c S) e he
  intro S
  simp only [U, yMatN_embedRight_adjSwap_glue]
  have hs := congrFun (hc i hi') S
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hs
  rw [mul_left_comm e, ← hs, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _


def segment (N a b : ℕ) := Finset.univ.filter (fun t : Fin N => a ≤ t.val ∧ t.val < b)

@[simp] theorem mem_segment {a b : ℕ} (t : Fin N) :
    t ∈ segment N a b ↔ a ≤ t.val ∧ t.val < b := by simp [segment]

theorem segment_card {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (segment N a b).card = b - a := by
  refine card_eq_of_bijective (fun i (_ : i < b-a) => (⟨a+i,by omega⟩ : Fin N)) ?_ ?_ ?_
  · intro t ht
    rw [mem_segment] at ht
    exact ⟨t.val-a,by omega,Fin.ext (by dsimp; omega)⟩
  · intro i hi; rw [mem_segment]; dsimp; omega
  · intro i j _ _ e; have := congrArg Fin.val e; dsimp at this; omega

theorem embedLeft_swap (hr : r ≤ N) (a b : Fin r) :
    embedLeft hr (swap a b) = swap (Fin.castLE hr a) (Fin.castLE hr b) := by
  apply Equiv.ext
  intro t
  by_cases ht : t.val < r
  · let f : Fin r ↪ Fin N := Fin.castLEEmb hr
    simp only [embedLeft,Equiv.coe_fn_mk,dite_eq_left ht]
    exact (f.injective.swap_apply a b ⟨t.val,ht⟩).symm
  · have h1 : t ≠ Fin.castLE hr a := by intro e; subst t; exact ht a.isLt
    have h2 : t ≠ Fin.castLE hr b := by intro e; subst t; exact ht b.isLt
    simp [embedLeft,ht,swap_apply_of_ne_of_ne h1 h2]

theorem liftStrip_swap (h : r + m = N) (hn : ν.1 ≤ μ.1) (c : SkewSYT ν.1 μ.1 → ℂ)
    (x : SYT ν.1 → ℂ) (odd : Prop) [Decidable odd]
    (hc : ∀ i hi, skewAdjMat i hi *ᵥ c = (if odd then (-1 : ℂ) else 1) • c)
    (a : Fin N) (ha : r ≤ a.val) (b : Fin N) (hb : r ≤ b.val) (hne : a ≠ b) :
    yMatN μ (swap a b) *ᵥ liftStrip hn c x = (if odd then (-1 : ℂ) else 1) • liftStrip hn c x := by
  let χ (σ : Perm (Fin m)) : ℂ := if odd then ((Perm.sign σ : ℤ) : ℂ) else 1
  have act (σ : Perm (Fin m)) :
      yMatN μ (embedRight h σ) *ᵥ liftStrip hn c x = χ σ • liftStrip hn c x := by
    refine perm_induction_adjSwap (P := fun σ =>
      yMatN μ (embedRight h σ) *ᵥ liftStrip hn c x = χ σ • liftStrip hn c x) ?_ ?_ σ
    · have h1 : embedRight h (1 : Perm (Fin m)) = 1 := by
        ext t; by_cases ht : r ≤ t.val <;> simp [embedRight,ht]
      simp [h1, yMatN_one, χ]
    · intro i hi π ih
      have hχ : χ (adjSwap i hi * π) = (if odd then (-1 : ℂ) else 1) * χ π := by
        unfold χ adjSwap
        rw [map_mul, Perm.sign_swap (by intro eq; have := congrArg Fin.val eq; dsimp at this; omega)]
        split <;> simp
      rw [embedRight_mul, yMatN_mul, ← mulVec_mulVec, ih, mulVec_smul,
        liftStrip_suffix h hn c x _ (by split <;> simp) hc, smul_smul, hχ, mul_comm]
  let f : Fin m → Fin N := fun t => ⟨r + t.val,by omega⟩
  have hf : Function.Injective f := by
    intro i j eq; have := congrArg Fin.val eq; simp [f] at this; exact Fin.ext this
  let i : Fin m := ⟨a.val-r,by omega⟩
  let k : Fin m := ⟨b.val-r,by omega⟩
  have hi : f i = a := Fin.ext (Nat.add_sub_of_le ha)
  have hk : f k = b := Fin.ext (Nat.add_sub_of_le hb)
  have hik : i ≠ k := fun he => hne (hi.symm.trans ((congrArg f he).trans hk))
  have hs : embedRight h (swap i k) = swap a b := by
    apply Equiv.ext
    intro t
    by_cases ht : r ≤ t.val
    · let j : Fin m := ⟨t.val-r,by omega⟩
      have hj : f j = t := Fin.ext (Nat.add_sub_of_le ht)
      have hh := hf.swap_apply i k j
      rw [hi,hk,hj] at hh
      simp only [embedRight, Equiv.coe_fn_mk, dite_eq_left ht]
      exact hh.symm
    · have h1 : t ≠ a := by rintro rfl; contradiction
      have h2 : t ≠ b := by rintro rfl; contradiction
      simp [embedRight,ht,swap_apply_of_ne_of_ne h1 h2]
  simpa [hs,χ,Perm.sign_swap hik] using act (swap i k)


def eps (h k : ℕ) : ℂ := if k < h then -1 else 1

/-- A single full row or column gives an injective map back to the parent
representation. It intertwines the remaining positions. -/
theorem one_strip (h : r + m = N) (hn : ν.1 ≤ μ.1) (p k : ℕ)
    (ht : if k < p then IsVertStrip ν.1 μ.1 else IsHorizStrip ν.1 μ.1)
    (hm : m = if k < p then height μ.1 else width μ.1) :
    ∃ L : (SYT ν.1 → ℂ) →ₗ[ℂ] (SYT μ.1 → ℂ), Function.Injective L ∧
      (∀ x (a b : Fin r), yMatN μ (swap (Fin.castLE (by omega) a) (Fin.castLE (by omega) b))
          *ᵥ L x = L (yMatN ν (swap a b) *ᵥ x)) ∧
      (∀ x, ∀ a ∈ segment N r N, ∀ b ∈ segment N r N, a ≠ b →
        yMatN μ (swap a b) *ᵥ L x = eps p k • L x) ∧
      (∀ x (b : Fin N), b.val < r →
        ∑ a ∈ segment N r N, yMatN μ (swap a b) *ᵥ L x = (-eps p k) • L x) := by
  let c : SkewSYT ν.1 μ.1 → ℂ := if k < p then vAlt else vTriv
  have hc : ∀ i hi, skewAdjMat i hi *ᵥ c = eps p k • c := by
    intro i hi
    by_cases hk : k < p
    · rw [ite_eq_left hk] at ht
      simpa [c,eps,hk] using skewAdjMat_vAlt ht i hi
    · rw [ite_eq_right hk] at ht
      simpa [c,eps,hk] using skewAdjMat_vTriv ht i hi
  let L := liftStrip (μ := μ) (ν := ν) hn c
  have hr : r ≤ N := by omega
  have hs (x) (a) (ha : a ∈ segment N r N) (b) (hb : b ∈ segment N r N) (hne : a ≠ b) :
      yMatN μ (swap a b) *ᵥ L x = eps p k • L x :=
    liftStrip_swap h hn c x (k < p) hc a ((mem_segment _).mp ha).1 b ((mem_segment _).mp hb).1 hne
  refine ⟨L,?_,?_,hs,?_⟩
  · intro x y heq
    funext T
    let S := SkewSYT.rowMajor ν.1 μ.1
    have hz : c S ≠ 0 := by unfold c; split; exact vAlt_ne_zero _; exact vTriv_ne_zero _
    have := congrFun heq (glue hn T S)
    unfold L at this
    rw [liftStrip_apply hr,liftStrip_apply hr] at this
    exact mul_right_cancel₀ hz this
  · intro x a b
    rw [← embedLeft_swap]
    exact liftStrip_prefix hr hn c x _
  · intro x b hb
    refine full_strip_star μ _ _ (by simp [hb.not_ge]) _ ?_ _ (hs x)
    rw [segment_card hr le_rfl, show N-r = m by omega,hm]
    by_cases hk : k < p <;> simp [eps,hk]

def stage (μ : YoungDiagram) (h k : ℕ) : YDiag (peelDiag μ h k).cells.card :=
  ⟨peelDiag μ h k,rfl⟩

def sizeAt (μ : YoungDiagram) (h k : ℕ) := (peelDiag μ h k).cells.card

def block (μ : YDiag N) (h k : ℕ) :=
  segment N (sizeAt μ.1 h (k+1)) (sizeAt μ.1 h k)

theorem size_mono (μ : YoungDiagram) (h : ℕ) : Antitone (sizeAt μ h) := by
  apply antitone_nat_of_succ_le
  intro k
  exact card_le_card (YoungDiagram.cells_subset_iff.mpr (peelDiag_step_le _ _ _))

theorem size_le (μ : YDiag N) (h k : ℕ) : sizeAt μ.1 h k ≤ N := by
  simpa [sizeAt,peelDiag_zero,μ.2] using size_mono μ.1 h (Nat.zero_le k)

theorem block_card (μ : YDiag N) (h : ℕ) (l : Fin (2*h)) :
    (block μ h l.val).card = peelPop μ.1 h l := by
  unfold block
  rw [segment_card (size_mono μ.1 h (Nat.le_succ l.val)) (size_le μ h l.val)]
  unfold sizeAt
  have := peelDiag_step_card μ.1 h l
  rw [← this, Nat.add_sub_cancel_left]

/-- Sum of transpositions in an initial interval, enumerated by its larger endpoint. -/
def prefixSum (μ : YDiag N) {s : ℕ} (hs : s ≤ N) : Matrix (SYT μ.1) (SYT μ.1) ℂ :=
  ∑ b : Fin s, ∑ a : Fin b.val,
    yMatN μ (swap (Fin.castLE hs ⟨a.val,lt_trans a.isLt b.isLt⟩) (Fin.castLE hs b))

theorem prefixSum_adjoint (μ : YDiag N) {s : ℕ} (hs : s ≤ N) :
    (prefixSum μ hs)ᴴ = prefixSum μ hs := by
  simp only [prefixSum,conjTranspose_sum,← yMatN_inv]
  rfl

theorem prefix_type {τ : YoungDiagram}
    (E : (SYT τ → ℂ) →ₗ[ℂ] (SYT μ.1 → ℂ)) (hs : τ.cells.card ≤ N)
    (hr : ∀ x (a b : Fin τ.cells.card),
      yMatN μ (swap (Fin.castLE hs a) (Fin.castLE hs b)) *ᵥ E x =
        E (yMatN (⟨τ,rfl⟩ : YDiag τ.cells.card) (swap a b) *ᵥ x)) (x) :
    prefixSum μ hs *ᵥ E x = (contentSum τ : ℂ) • E x := by
  have he : prefixSum μ hs *ᵥ E x = E ((∑ b : Fin τ.cells.card, jmMat τ b.val b.isLt) *ᵥ x) := by
    simp only [prefixSum,sum_mulVec,hr,jmMat,map_sum]
    simp only [yMatN,permCongr_swap]
    rfl
  rw [he,totalTransp_eq_contentSum,smul_mulVec,one_mulVec,map_smul]

/-- At step k the residual diagram acts in the first positions. Every previously
removed strip retains its character and its individual star equations. -/
def Chain (μ : YDiag N) (h k : ℕ) (τ : YDiag r) : Prop :=
  ∃ E : (SYT τ.1 → ℂ) →ₗ[ℂ] (SYT μ.1 → ℂ), Function.Injective E ∧
    (∀ (hr : r ≤ N) x (a b : Fin r),
      yMatN μ (swap (Fin.castLE hr a) (Fin.castLE hr b)) *ᵥ E x = E (yMatN τ (swap a b) *ᵥ x)) ∧
    (∀ x l, l < k → ∀ a ∈ block μ h l, ∀ b ∈ block μ h l, a ≠ b →
      yMatN μ (swap a b) *ᵥ E x = eps h l • E x) ∧
    (∀ x l, l < k → ∀ b : Fin N, b.val < sizeAt μ.1 h (l+1) →
      ∑ a ∈ block μ h l, yMatN μ (swap a b) *ᵥ E x = (-eps h l) • E x) ∧
    (∀ x t, t < k → prefixSum μ (size_le μ h t) *ᵥ E x = (contentSum (peelDiag μ.1 h t) : ℂ) • E x)

private theorem chain_zero (μ : YDiag N) (h : ℕ) (τ : YDiag r) (ht : τ.1 = μ.1) :
    Chain μ h 0 τ := by
  rcases μ with ⟨μ,rfl⟩
  rcases τ with ⟨τ,rfl⟩
  change τ = μ at ht
  subst τ
  exact ⟨LinearMap.id,fun _ _ e => e,fun _ _ _ _ => rfl,
    fun _ _ hl => (Nat.not_lt_zero _ hl).elim,fun _ _ hl => (Nat.not_lt_zero _ hl).elim,
    fun _ _ ht => (Nat.not_lt_zero _ ht).elim⟩

theorem chain (μ : YDiag N) (h k : ℕ) (hk : k ≤ 2*h) :
    Chain μ h k (stage μ.1 h k) := by
  induction k with
  | zero => exact chain_zero μ h _ (peelDiag_zero μ.1 h)
  | succ k ih =>
    let l : Fin (2*h) := ⟨k,hk⟩
    let n := sizeAt μ.1 h k
    let s := sizeAt μ.1 h (k+1)
    have hn : n ≤ N := size_le μ h k
    have hs : s ≤ n := size_mono μ.1 h (Nat.le_succ k)
    obtain ⟨E,hi,hr,he,hb,hc⟩ := ih (by omega)
    have ht : if k < h then IsVertStrip (peelDiag μ.1 h (k+1)) (peelDiag μ.1 h k)
        else IsHorizStrip (peelDiag μ.1 h (k+1)) (peelDiag μ.1 h k) := by
      split
      · exact peelDiag_step_vert _ (by assumption)
      · exact peelDiag_step_horiz _ (by omega)
    obtain ⟨L,hli,hlr,hle,hlb⟩ := one_strip (μ := stage μ.1 h k) (ν := stage μ.1 h (k+1))
      (peelDiag_step_card μ.1 h l) (peelDiag_step_le μ.1 h k) h k ht rfl
    refine ⟨E.comp L,hi.comp hli,?_,?_,?_,?_⟩
    · intro hsn x a b
      exact (hr hn (L x) (Fin.castLE hs a) (Fin.castLE hs b)).trans (congrArg E (hlr x a b))
    · intro x j hj a ha b hb' hab
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact he (L x) j hj' a ha b hb' hab
      · rw [block,mem_segment] at ha hb'
        let u : Fin n := ⟨a.val,ha.2⟩
        let v : Fin n := ⟨b.val,hb'.2⟩
        have eq := hle x u ((mem_segment _).mpr ha) v ((mem_segment _).mpr hb')
          (fun e => hab (congrArg (Fin.castLE hn) e))
        exact (hr hn (L x) u v).trans (by rw [eq,map_smul]; rfl)
    · intro x j hj b hb'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hb (L x) j hj' b hb'
      · let v : Fin n := ⟨b.val,lt_of_lt_of_le hb' hs⟩
        have e := congrArg E (hlb x v hb')
        rw [map_sum,map_smul] at e
        refine Eq.trans ?_ e
        refine Finset.sum_bij (fun a ha => (⟨a.val,((mem_segment _).mp ha).2⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro a ha; exact (mem_segment _).mpr ((mem_segment a).mp ha)
        · intro a _ b _ eq; have e' := congrArg Fin.val eq; exact Fin.ext e'
        · intro a ha; exact ⟨Fin.castLE hn a,(mem_segment _).mpr ((mem_segment a).mp ha),rfl⟩
        · intro a ha
          exact hr hn (L x) ⟨a.val, ((mem_segment _).mp ha).2⟩ v
    · intro x j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hc (L x) j hj'
      · exact prefix_type (τ := peelDiag μ.1 h j) E hn (hr hn) (L x)


/-- The orbit map is an isometry after one common rescaling. -/
theorem normalize_orbit (μ : YDiag N) {ι : Type} [Fintype ι]
    (B : Matrix ι (SYT μ.1) ℂ) (hb : B ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧
      ∑ σ : Perm (Fin N), (z • (B * yMatN μ σ))ᴴ * (z • (B * yMatN μ σ)) = 1 := by
  let A (σ : Perm (Fin N)) := B * yMatN μ σ
  let G := ∑ σ, (A σ)ᴴ * A σ
  have hint (π) : yMatN μ π * G = G * yMatN μ π := by
    have hh : (yMatN μ π)ᴴ * G * yMatN μ π = G := by
      unfold G
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
      simp only [Equiv.coe_mulRight,A,yMatN_mul,conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = yMatN μ π * ((yMatN μ π)ᴴ * G * yMatN μ π) := by rw [hh]
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,yMatN_unitary_right,one_mul]
  obtain ⟨c,hc⟩ := intertwiner_eq_smul_one μ G hint
  obtain ⟨i,T,hT⟩ : ∃ i T, B i T ≠ 0 := by
    by_contra! h
    exact hb (Matrix.ext h)
  let d := ∑ σ, ∑ j, Complex.normSq (A σ j T)
  have he : c = (d : ℂ) := by
    have ht := congrArg (fun M => M T T) hc
    simp only [G,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
      Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at ht
    rw [← ht]
    simp only [d, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hd : 0 < d := by
    apply Finset.sum_pos' (fun σ _ => sum_nonneg fun j _ => Complex.normSq_nonneg _)
    refine ⟨1,mem_univ _,Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ?_⟩
    exact ⟨i,mem_univ _,Complex.normSq_pos.mpr (by simpa [A,yMatN_one] using hT)⟩
  let z : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  have hz : star z * z * c = 1 := by
    rw [he]
    simp only [z, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
  refine ⟨z,fun h => by simp [h] at hz,?_⟩
  simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,← Finset.smul_sum]
  change star z • z • G = 1
  rw [hc,smul_smul,smul_smul,hz,one_smul]

private theorem swap_adjoint (μ : YDiag N) (a b : Fin N) :
    (yMatN μ (swap a b))ᴴ = yMatN μ (swap a b) := by
  rw [← yMatN_inv]; rfl

/-- Position labels are in canonical block order, with the residual prefix first.
The permutation coordinate records the placement of these labels. -/
def orbit (μ : YDiag N) {ι : Type} (B : Matrix ι (SYT μ.1) ℂ)
    (x : SYT μ.1 → ℂ) (σ : Perm (Fin N)) := (B * yMatN μ σ) *ᵥ x

theorem orbit_equivariant (μ : YDiag N) {ι : Type} (B : Matrix ι (SYT μ.1) ℂ)
    (x : SYT μ.1 → ℂ) (σ π : Perm (Fin N)) :
    orbit μ B (yMatN μ π *ᵥ x) σ = orbit μ B x (σ * π) := by
  simp only [orbit, mulVec_mulVec, yMatN_mul, Matrix.mul_assoc]

theorem orbit_isometry (μ : YDiag N) {ι : Type} [Fintype ι] (B : Matrix ι (SYT μ.1) ℂ)
    (hb : ∑ σ, (B * yMatN μ σ)ᴴ * (B * yMatN μ σ) = 1) (u v : SYT μ.1 → ℂ) :
    ∑ σ, star (orbit μ B u σ) ⬝ᵥ orbit μ B v σ = star u ⬝ᵥ v := by
  simp only [orbit,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,← dotProduct_sum,
    ← sum_mulVec,hb,one_mulVec]


/-- Matrix coordinates for a normalized copy in the signed permutation model. -/
structure SignedFrame (μ : YDiag N) (h k : ℕ) (τ : YDiag r) where
  B : Matrix (SYT τ.1) (SYT μ.1) ℂ
  gram : ∑ σ, (B * yMatN μ σ)ᴴ * (B * yMatN μ σ) = 1
  residual : ∀ (hr : r ≤ N) (a b : Fin r),
    B * yMatN μ (swap (Fin.castLE hr a) (Fin.castLE hr b)) = yMatN τ (swap a b) * B
  character : ∀ l, l < k → ∀ a ∈ block μ h l, ∀ b ∈ block μ h l, a ≠ b →
    B * yMatN μ (swap a b) = eps h l • B
  star_sum : ∀ l, l < k → ∀ b : Fin N, b.val < sizeAt μ.1 h (l+1) →
    ∑ a ∈ block μ h l, B * yMatN μ (swap a b) = (-eps h l) • B
  prefix_casimir : ∀ t, t < k → B * prefixSum μ (size_le μ h t) = (contentSum (peelDiag μ.1 h t) : ℂ) • B
theorem signedFrame_of_chain {h k : ℕ} {τ : YDiag r} (hc : Chain μ h k τ) :
    Nonempty (SignedFrame μ h k τ) := by
  obtain ⟨E,hi,hr,he,hb,hp⟩ := hc
  let A := E.toMatrix'
  have ha : Aᴴ ≠ 0 := by
    intro hz
    have h0 : A = 0 := by simpa using congrArg Matrix.conjTranspose hz
    let x := fun _ : SYT τ.1 => (1 : ℂ)
    have hx : E x = E 0 := by rw [map_zero, ← LinearMap.toMatrix'_mulVec, show E.toMatrix' = 0 from h0, zero_mulVec]
    exact one_ne_zero (congrFun (hi hx) (rowMajorSYT τ.1))
  obtain ⟨z,_,hz⟩ := normalize_orbit μ Aᴴ ha
  refine ⟨⟨z • Aᴴ,by simpa only [Matrix.smul_mul] using hz,?_,?_,?_,?_⟩⟩
  · intro hn a b
    have eq : yMatN μ (swap (Fin.castLE hn a) (Fin.castLE hn b)) * A = A * yMatN τ (swap a b) := by
      apply Matrix.ext_of_mulVec_single
      intro i
      simp only [← mulVec_mulVec,A,LinearMap.toMatrix'_mulVec,hr]
    have := congrArg Matrix.conjTranspose eq
    rw [conjTranspose_mul,conjTranspose_mul,swap_adjoint,swap_adjoint] at this
    rw [Matrix.smul_mul, Matrix.mul_smul, this]
  · intro l hl a h1 b h2 hab
    have eq : yMatN μ (swap a b) * A = eps h l • A := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec,smul_mulVec]
      simp only [A,LinearMap.toMatrix'_mulVec,he _ l hl a h1 b h2 hab]
    have := congrArg Matrix.conjTranspose eq
    rw [conjTranspose_mul,swap_adjoint,conjTranspose_smul,show star (eps h l) = eps h l by
      unfold eps; split <;> simp] at this
    rw [Matrix.smul_mul, this, smul_comm]
  · intro l hl b h1
    have eq : (∑ a ∈ block μ h l, yMatN μ (swap a b) * A) = (-eps h l) • A := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [sum_mulVec,smul_mulVec]
      simp only [← mulVec_mulVec,A,LinearMap.toMatrix'_mulVec,hb _ l hl b h1]
    have := congrArg Matrix.conjTranspose eq
    simp only [conjTranspose_sum,conjTranspose_mul,swap_adjoint,conjTranspose_smul,
      show star (-eps h l) = -eps h l by unfold eps; split <;> simp] at this
    simp only [Matrix.smul_mul, ← Finset.smul_sum, this]
    exact smul_comm _ _ _
  · intro t ht
    have eq : prefixSum μ (size_le μ h t) * A = (contentSum (peelDiag μ.1 h t) : ℂ) • A := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec,smul_mulVec]
      simp only [A,LinearMap.toMatrix'_mulVec,hp _ t ht]
    have := congrArg Matrix.conjTranspose eq
    rw [conjTranspose_mul,prefixSum_adjoint,conjTranspose_smul,star_intCast] at this
    rw [Matrix.smul_mul,this,smul_comm]

abbrev StepClass (k : ℕ) := Option (Fin k)

variable {h : ℕ}

/-- The residual class follows the ordinary letters. -/
def classLt {k : ℕ} : StepClass k → StepClass k → Prop
  | some a, some b => a.val < b.val
  | some _, none => True
  | none, _ => False

def classPop (pop : Fin (2*h) → ℕ) (r : ℕ) : StepClass (2*h) → ℕ
  | some l => pop l
  | none => r

def labels (μ : YDiag N) (h : ℕ) : StepClass (2*h) → Finset (Fin N)
  | some l => block μ h l.val
  | none => segment N 0 (sizeAt μ.1 h (2*h))

def positions (μ : YDiag N) (h : ℕ) (σ : Perm (Fin N)) (l : StepClass (2*h)) :=
  (labels μ h l).map σ.symm.toEmbedding

theorem positions_card (μ : YDiag N) (h : ℕ) (σ : Perm (Fin N)) (l : StepClass (2*h)) :
    (positions μ h σ l).card = classPop (peelPop μ.1 h) (sizeAt μ.1 h (2*h)) l := by
  rw [positions, card_map]
  cases l with
  | some j => exact block_card μ h j
  | none => simp [labels,classPop,segment_card (Nat.zero_le _) (size_le μ h (2*h))]

theorem later_label (μ : YDiag N) {l : Fin (2*h)} {u : StepClass (2*h)}
    (hu : classLt (some l) u) {b : Fin N} (hb : b ∈ labels μ h u) :
    b.val < sizeAt μ.1 h (l.val+1) := by
  cases u with
  | some j => exact lt_of_lt_of_le ((mem_segment b).mp hb).2 (size_mono μ.1 h (show l.val+1 ≤ j.val from hu))
  | none => exact lt_of_lt_of_le ((mem_segment b).mp hb).2 (size_mono μ.1 h l.isLt)

private theorem move_swap (σ : Perm (Fin N)) (a b : Fin N) :
    σ * swap (σ.symm a) (σ.symm b) = swap a b * σ := by
  apply Equiv.ext
  intro t
  simpa only [Perm.mul_apply, Equiv.apply_symm_apply] using σ.injective.map_swap (σ.symm a) (σ.symm b) t

/-- Interaction between two classes in permutation coordinates. -/
def classInter (μ : YDiag N) (h : ℕ) (l u : StepClass (2*h)) {ι : Type}
    (F : Perm (Fin N) → ι → ℂ) (σ : Perm (Fin N)) : ι → ℂ :=
  ∑ a ∈ positions μ h σ l, ∑ b ∈ positions μ h σ u, F (σ * swap a b)

namespace SignedFrame
variable {τ : YDiag r} (P : SignedFrame μ h (2*h) τ)

theorem swap_character (x : SYT μ.1 → ℂ) (σ : Perm (Fin N)) (l : Fin (2*h))
    {a b : Fin N} (ha : a ∈ positions μ h σ (some l)) (hb : b ∈ positions μ h σ (some l))
    (hne : a ≠ b) :
    orbit μ P.B x (σ * swap a b) = eps h l.val • orbit μ P.B x σ := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  have hij : i ≠ j := by rintro rfl; contradiction
  change orbit μ P.B x (σ * swap (σ.symm i) (σ.symm j)) = _
  rw [move_swap,orbit,yMatN_mul,← Matrix.mul_assoc,P.character _ l.isLt _ hi _ hj hij,
    Matrix.smul_mul,smul_mulVec]
  rfl

theorem swap_residual (x : SYT μ.1 → ℂ) (σ : Perm (Fin N)) (hr : r ≤ N) (i j : Fin r) :
    orbit μ P.B x (σ * swap (σ.symm (Fin.castLE hr i)) (σ.symm (Fin.castLE hr j))) =
      yMatN τ (swap i j) *ᵥ orbit μ P.B x σ := by
  rw [move_swap,orbit,orbit,yMatN_mul,← Matrix.mul_assoc,P.residual,Matrix.mul_assoc,mulVec_mulVec]

theorem one_position (x : SYT μ.1 → ℂ) (σ : Perm (Fin N)) (l : Fin (2*h))
    (u : StepClass (2*h)) (hu : classLt (some l) u)
    {b : Fin N} (hb : b ∈ positions μ h σ u) :
    ∑ a ∈ positions μ h σ (some l), orbit μ P.B x (σ * swap a b) =
      (-eps h l.val) • orbit μ P.B x σ := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  have ht := P.star_sum _ l.isLt j (later_label μ hu hj)
  rw [positions,sum_map]
  simp only [Equiv.toEmbedding_apply,move_swap,orbit,yMatN_mul,← Matrix.mul_assoc,
    ← sum_mulVec,← Matrix.sum_mul,labels,ht,Matrix.smul_mul,smul_mulVec]

/-- Equation (7) for any later class, including the residual representation. -/
theorem eq_seven (x : SYT μ.1 → ℂ) (l : Fin (2*h)) (u : StepClass (2*h))
    (hu : classLt (some l) u) :
    classInter μ h (some l) u (orbit μ P.B x) =
      ((-eps h l.val) * (classPop (peelPop μ.1 h) (sizeAt μ.1 h (2*h)) u : ℂ)) •
        orbit μ P.B x := by
  funext σ
  rw [classInter,sum_comm,sum_congr rfl (fun b hb => P.one_position x σ l u hu hb),
    sum_const,positions_card,Pi.smul_apply,mul_comm (-eps h l.val),mul_smul,Nat.cast_smul_eq_nsmul]

end SignedFrame

/-- A normalized equivariant embedding for every diagram and every cutoff.
The coordinates retain the permutation labels within each class. -/
theorem exists_signedColorEmbed_eq_seven (μ : YDiag N) (h : ℕ) :
    ∃ P : SignedFrame μ h (2*h) (stage μ.1 h (2*h)),
      (∀ u v, ∑ σ, star (orbit μ P.B u σ) ⬝ᵥ orbit μ P.B v σ = star u ⬝ᵥ v) ∧
      (∀ x σ π, orbit μ P.B (yMatN μ π *ᵥ x) σ = orbit μ P.B x (σ * π)) ∧
      (∀ x (l : Fin (2*h)) u, classLt (some l) u →
        classInter μ h (some l) u (orbit μ P.B x) =
          ((-eps h l.val) * (classPop (peelPop μ.1 h) (sizeAt μ.1 h (2*h)) u : ℂ)) •
            orbit μ P.B x) := by
  obtain ⟨P⟩ := signedFrame_of_chain (chain μ h (2*h) le_rfl)
  exact ⟨P, orbit_isometry μ P.B P.gram, orbit_equivariant μ P.B, P.eq_seven⟩

end SignedModel
end SecantCubic
