import SecantQuant.CrossBasic

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- The top-degree coefficient of `extExp (crossForm M)` is `(-1)^(r.choose 2) * det M`. -/
theorem extExp_crossForm_univ {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    extExp (crossForm M) Finset.univ = ((-1 : ℂ) ^ r.choose 2) * M.det := by
  let inL (i : Fin r) : Fin (r + r) := finSumFinEquiv (Sum.inl i)
  let inR (j : Fin r) : Fin (r + r) := finSumFinEquiv (Sum.inr j)
  let α (i : Fin r) : ExtAlg (r + r) :=
    fun C => ∑ j : Fin r, if C = {inL i, inR j} then M i j else 0
  have hlt_LR : ∀ i j : Fin r, inL i < inR j := fun i j => by
    simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hdisj_LR : ∀ (i j : Fin r), inL i ≠ inR j := fun i j => (hlt_LR i j).ne
  have hcross_sum : crossForm M = ∑ i : Fin r, α i := by
    funext C
    simp only [Finset.sum_apply, crossForm, twoForm, α]
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp_rw [← Equiv.sum_comp finSumFinEquiv]
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hLL : ∑ i : Fin r, ∑ j : Fin r,
        (if inL i < inL j ∧ C = {inL i, inL j} then (0 : ℂ) else 0) = 0 := by simp
    have hRL : ∑ i : Fin r, ∑ j : Fin r,
        (if inR i < inL j ∧ C = {inR i, inL j} then (-Mᵀ) i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right]; rintro ⟨h, _⟩; exact lt_asymm (hlt_LR j i) h
    have hRR : ∑ i : Fin r, ∑ j : Fin r,
        (if inR i < inR j ∧ C = {inR i, inR j} then (0 : ℂ) else 0) = 0 := by simp
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Finset.sum_add_distrib]
    change (∑ i, ∑ j, if inL i < inL j ∧ C = {inL i, inL j} then (0 : ℂ) else 0) +
        (∑ i, ∑ j, if inL i < inR j ∧ C = {inL i, inR j} then M i j else 0) +
        ((∑ i, ∑ j, if inR i < inL j ∧ C = {inR i, inL j} then (-Mᵀ) i j else 0) +
         (∑ i, ∑ j, if inR i < inR j ∧ C = {inR i, inR j} then (0 : ℂ) else 0)) = _
    rw [hLL, hRL, hRR, zero_add, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [if_congr (and_iff_right (hlt_LR i j)) rfl rfl]
  have hα_even : ∀ i, IsEvenExt (α i) := by
    intro i C hodd; unfold α
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exfalso; rw [h, Finset.card_pair (hlt_LR i j).ne] at hodd
      exact Nat.not_even_iff_odd.mpr hodd even_two
    · rfl
  have hα0 : ∀ i, α i ∅ = 0 := by
    intro i; unfold α
    refine Finset.sum_eq_zero fun j _ => by
      have : (∅ : Finset (Fin (r + r))) ≠ {inL i, inR j} :=
        (Finset.insert_nonempty _ _).ne_empty.symm
      simp [this]
  have hα_sq : ∀ i, wedge (α i) (α i) = 0 := by
    intro i; funext C; unfold wedge α
    refine Finset.sum_eq_zero fun B _ => ?_
    by_cases hiB : inL i ∈ B
    · have h0 : (∑ j : Fin r, if C \ B = {inL i, inR j} then M i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso
          have : inL i ∈ C \ B := by rw [h]; simp
          exact (Finset.mem_sdiff.mp this).2 hiB
        · rfl
      rw [h0, mul_zero]
    · have h0 : (∑ j : Fin r, if B = {inL i, inR j} then M i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hiB (h ▸ by simp)
        · rfl
      rw [h0, mul_zero, zero_mul]
  have hexp_one : ∀ i, extExp (α i) = extOne + α i := by
    intro i; unfold extExp
    have hpow2 : ∀ k ≥ 2, extPow (α i) k = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm 2 m, extPow_add]
      have h2 : extPow (α i) 2 = 0 := by simp [extPow, wedge_one_left, hα_sq i]
      rw [h2, wedge_zero_right]
    cases r with
    | zero => exact i.elim0
    | succ m =>
      have hlen : 2 ≤ (m + 1) + (m + 1) + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hlen)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [extPow, wedge_one_left]
      · intro k _ hk
        have hk2 : 2 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
        rw [hpow2 k hk2, smul_zero]
  have hexp_even : ∀ (x : ExtAlg (r + r)), IsEvenExt x → IsEvenExt (extExp x) := by
    intro x hx D hodd
    unfold extExp; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hpow_even : ∀ (m : ℕ), IsEvenExt (extPow x m) := by
      intro m
      induction m with
      | zero =>
        intro E hE; simp only [extPow, extOne]; split_ifs with h0
        · subst h0; simp at hE
        · rfl
      | succ m ihm =>
        intro E hE; rw [extPow]; unfold wedge
        refine Finset.sum_eq_zero fun B hB => ?_
        have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hB)
        rcases Nat.even_or_odd B.card with hBe | hBo
        · have hrem : Odd (E \ B).card := by
            rcases hE with ⟨a, ha⟩; rcases hBe with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
          rw [hx (E \ B) hrem, mul_zero]
        · rw [ihm B hBo, mul_zero, zero_mul]
    exact Finset.sum_eq_zero fun m _ => by rw [hpow_even m D hodd, mul_zero]
  -- Support lemma: extExp (∑_{i < k} α i) D = 0 whenever D contains some inL i with k <= i.val
  have hprev_supp : ∀ (k : ℕ) (D : Finset (Fin (r + r))) (i : Fin r),
      inL i ∈ D → k ≤ i.val →
      extExp (∑ m ∈ Finset.univ.filter (fun m : Fin r => m.val < k), α m) D = 0 := by
    intro k D i hiD hki
    set S := ∑ m ∈ Finset.univ.filter (fun m : Fin r => m.val < k), α m
    have hS0 : ∀ E, inL i ∈ E → S E = 0 := by
      intro E hiE
      simp only [S, Finset.sum_apply, α]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hE
      · exfalso
        rw [hE] at hiE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiE
        rcases hiE with heq | heq
        · have hm_eq : i = m := Sum.inl.inj (finSumFinEquiv.injective heq)
          have hm_lt : m.val < k := (Finset.mem_filter.mp hm).2
          omega
        · exact hdisj_LR i j heq
      · rfl
    have hpow0 : ∀ (t : ℕ) (E : Finset (Fin (r + r))), inL i ∈ E → extPow S t E = 0 := by
      intro t
      induction t with
      | zero =>
        intro E hiE; simp only [extPow, extOne]; split_ifs with h0
        · subst h0; simp at hiE
        · rfl
      | succ t iht =>
        intro E hiE; rw [extPow]; unfold wedge
        refine Finset.sum_eq_zero fun B _ => ?_
        by_cases hiB : inL i ∈ B
        · rw [iht B hiB, mul_zero, zero_mul]
        · rw [hS0 (E \ B) (Finset.mem_sdiff.mpr ⟨hiE, hiB⟩), mul_zero]
    unfold extExp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun t _ => by rw [hpow0 t D hiD, mul_zero]
  -- Prefix induction on valid sets C = sL ∪ S_R with |S_R| = k
  have hprefix : ∀ (k : ℕ) (hk : k ≤ r) (C : Finset (Fin (r + r))),
      let sL : Finset (Fin (r + r)) := (Finset.univ.filter fun i : Fin r => i.val < k).image inL
      sL ⊆ C → (C \ sL).card = k → (∀ x ∈ C \ sL, ∃ j : Fin r, x = inR j) →
      extExp (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), α i) C =
        ∑ f : Fin k → Fin r,
          if Function.Injective f ∧ Finset.univ.image (fun a => inR (f a)) = C \ sL then
            ((-1 : ℂ) ^ k.choose 2) *
              ((-1 : ℂ) ^ ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ f p.2 < f p.1).card)) *
              ∏ a : Fin k, M ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ (f a)
          else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk C sL _ hcard _
      have hsL : sL = ∅ := by simp [sL]
      have hC : C = ∅ := by rw [hsL, Finset.sdiff_empty, Finset.card_eq_zero] at hcard; exact hcard
      subst hC
      have hfilt : (Finset.univ.filter fun i : Fin r => i.val < 0) = ∅ := by ext i; simp
      rw [hfilt, Finset.sum_empty]
      have hexp0 : extExp (0 : ExtAlg (r + r)) = extOne := by
        unfold extExp
        rw [Finset.sum_eq_single 0]
        · simp [extPow]
        · intro m _ hm
          cases m with
          | zero => exact (hm rfl).elim
          | succ m => simp [extPow, wedge_zero_right]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
      rw [hexp0]
      simp [extOne, hsL, Function.injective_of_subsingleton]
    | succ k ih =>
      intro hk C sL hsL_sub hcard hallR
      let iLast : Fin r := ⟨k, hk⟩
      have hfilt_eq : (Finset.univ.filter fun i : Fin r => i.val < k + 1) =
          insert iLast (Finset.univ.filter fun i : Fin r => i.val < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, iLast,
          Fin.ext_iff]; omega
      have hnotmem : iLast ∉ Finset.univ.filter (fun i : Fin r => i.val < k) := by simp [iLast]
      rw [hfilt_eq, Finset.sum_insert hnotmem]
      have hsum0 : (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), α i) ∅ = 0 := by
        simp only [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => hα0 i
      rw [extExp_add (hα0 iLast) hsum0 (wedge_comm_of_even (hα_even iLast) _),
        wedge_comm_of_even (hexp_even (α iLast) (hα_even iLast)) _,
        hexp_one iLast, wedge_add_right, wedge_one_right]
      simp only [Pi.add_apply]
      let prev := extExp (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), α i)
      let sL0 : Finset (Fin (r + r)) := (Finset.univ.filter fun i : Fin r => i.val < k).image inL
      have hsL_eq : sL = insert (inL iLast) sL0 := by
        simp only [sL, sL0, hfilt_eq, Finset.image_insert]
      have hinL_not0 : inL iLast ∉ sL0 := by
        simp only [sL0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro i hi heq
        have h1 : i = iLast := Sum.inl.inj (finSumFinEquiv.injective heq)
        subst h1; exact lt_irrefl _ hi
      have hinL_C : inL iLast ∈ C := hsL_sub (hsL_eq ▸ Finset.mem_insert_self _ _)
      have hprevC0 : prev C = 0 := hprev_supp k C iLast hinL_C (le_refl k)
      change prev C + wedge prev (α iLast) C = _
      rw [hprevC0, zero_add]
      have hwedge_eval : wedge prev (α iLast) C =
          ∑ j : Fin r,
            if inL iLast ∈ C ∧ inR j ∈ C then
              shuffleSign (C \ {inL iLast, inR j}) {inL iLast, inR j} *
                prev (C \ {inL iLast, inR j}) * M iLast j
            else 0 := by
        unfold wedge α
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hmem : inL iLast ∈ C ∧ inR j ∈ C
        · rw [ite_eq_left hmem]
          have hpair_sub : ({inL iLast, inR j} : Finset (Fin (r + r))) ⊆ C := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hmem.1; exact hmem.2
          rw [Finset.sum_eq_single (C \ {inL iLast, inR j})]
          · rw [Finset.sdiff_sdiff_eq_self hpair_sub, ite_eq_left rfl]
          · intro B hB hBne
            have hsub := Finset.mem_powerset.mp hB
            split_ifs with hCB
            · exfalso; apply hBne; rw [← Finset.sdiff_sdiff_eq_self hsub, hCB]
            · ring
          · intro hnot; exact (hnot (Finset.mem_powerset.mpr Finset.sdiff_subset)).elim
        · rw [ite_eq_right hmem]
          refine Finset.sum_eq_zero fun B _ => ?_
          split_ifs with hCB
          · exfalso; apply hmem
            have hsub : C \ B ⊆ C := Finset.sdiff_subset
            rw [hCB] at hsub
            exact ⟨hsub (by simp), hsub (by simp)⟩
          · ring
      rw [hwedge_eval]
      let eFn : (Fin (k + 1) → Fin r) ≃ (Fin r × (Fin k → Fin r)) :=
        { toFun := fun f => (f (Fin.last k), fun a => f a.castSucc)
          invFun := fun p => Fin.snoc p.2 p.1
          left_inv := fun f => by funext a; refine Fin.lastCases ?_ (fun i => ?_) a <;> simp
          right_inv := fun ⟨j, g⟩ => by ext a <;> simp }
      rw [← Equiv.sum_comp eFn.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hinR_C : inR j ∈ C
      · rw [ite_eq_left ⟨hinL_C, hinR_C⟩]
        set D := C \ {inL iLast, inR j}
        have hinR_not_sL : inR j ∉ sL := by
          simp only [sL, Finset.mem_image, not_exists, not_and]
          intro i _ heq; exact hdisj_LR i j heq
        have hinR_CsL : inR j ∈ C \ sL := Finset.mem_sdiff.mpr ⟨hinR_C, hinR_not_sL⟩
        have hDsL0 : D \ sL0 = (C \ sL).erase (inR j) := by
          ext x
          simp only [D, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase, hsL_eq, not_or]
          tauto
        have hsL0_D : sL0 ⊆ D := by
          intro x hx
          have hxC : x ∈ C := hsL_sub (hsL_eq ▸ Finset.mem_insert_of_mem hx)
          have hne1 : x ≠ inL iLast := fun h => hinL_not0 (h ▸ hx)
          have hne2 : x ≠ inR j := fun h => hinR_not_sL (hsL_eq ▸ Finset.mem_insert_of_mem (h ▸ hx))
          exact Finset.mem_sdiff.mpr ⟨hxC, by simp [hne1, hne2]⟩
        have hDcard : (D \ sL0).card = k := by
          rw [hDsL0, Finset.card_erase_of_mem hinR_CsL, hcard]; simp
        have hDallR : ∀ x ∈ D \ sL0, ∃ j' : Fin r, x = inR j' := fun x hx =>
          hallR x (by rw [hDsL0] at hx; exact Finset.mem_of_mem_erase hx)
        dsimp only [prev]
        rw [ih (Nat.le_of_succ_le hk) D hsL0_D hDcard hDallR, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        let f : Fin (k + 1) → Fin r := Fin.snoc g j
        have hinv_eFn : eFn.symm (j, g) = f := rfl
        rw [hinv_eFn]
        have hcond_iff :
            (Function.Injective f ∧ Finset.univ.image (fun a => inR (f a)) = C \ sL) ↔
            (Function.Injective g ∧ Finset.univ.image (fun a => inR (g a)) = D \ sL0) := by
          have himg_f : Finset.univ.image (fun a : Fin (k + 1) => inR (f a)) =
              insert (inR j) (Finset.univ.image (fun a : Fin k => inR (g a))) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨a, rfl⟩
              refine Fin.lastCases ?_ (fun i => ?_) a
              · left; simp [f]
              · right; exact ⟨i, by simp [f]⟩
            · rintro (rfl | ⟨i, rfl⟩)
              · exact ⟨Fin.last k, by simp [f]⟩
              · exact ⟨i.castSucc, by simp [f]⟩
          constructor
          · rintro ⟨hf_inj, hf_img⟩
            have hg_inj : Function.Injective g := fun a₁ a₂ h => by
              have := hf_inj (show f a₁.castSucc = f a₂.castSucc by simpa [f] using h)
              exact Fin.castSucc_injective k this
            have hnot_j : inR j ∉ Finset.univ.image (fun a : Fin k => inR (g a)) := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro a ha
              have hfa : f a.castSucc = f (Fin.last k) := by
                simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
                exact Sum.inr.inj (finSumFinEquiv.injective ha)
              exact (Fin.castSucc_lt_last a).ne (hf_inj hfa)
            refine ⟨hg_inj, ?_⟩
            rw [hDsL0, ← hf_img, himg_f, Finset.erase_insert hnot_j]
          · rintro ⟨hg_inj, hg_img⟩
            have hnot_j : inR j ∉ Finset.univ.image (fun a : Fin k => inR (g a)) := by
              rw [hg_img, hDsL0]; exact Finset.notMem_erase _ _
            have hf_inj : Function.Injective f := by
              intro a₁ a₂ h
              revert h
              refine Fin.lastCases ?_ (fun i₁ => ?_) a₁ <;>
                refine Fin.lastCases ?_ (fun i₂ => ?_) a₂ <;> intro h
              · rfl
              · exfalso
                have heq : g i₂ = j := by simpa [f] using h.symm
                exact hnot_j (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, congrArg inR heq⟩)
              · exfalso
                have heq : g i₁ = j := by simpa [f] using h
                exact hnot_j (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, congrArg inR heq⟩)
              · have heq : g i₁ = g i₂ := by simpa [f] using h
                exact congrArg Fin.castSucc (hg_inj heq)
            refine ⟨hf_inj, ?_⟩
            rw [himg_f, hg_img, hDsL0, Finset.insert_erase hinR_CsL]
        by_cases hg_ok : Function.Injective g ∧ Finset.univ.image (fun a => inR (g a)) = D \ sL0
        · rw [ite_eq_left hg_ok, ite_eq_left (hcond_iff.mpr hg_ok)]
          have hshuf : shuffleSign D {inL iLast, inR j} =
              ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ (Finset.univ.filter fun a : Fin k => j < g a).card) := by
            have hdisj_sing : Disjoint ({inL iLast} : Finset (Fin (r + r))) {inR j} :=
              Finset.disjoint_singleton.mpr (hdisj_LR iLast j)
            have hpair_u : ({inL iLast, inR j} : Finset (Fin (r + r))) = {inL iLast} ∪ {inR j} := rfl
            rw [hpair_u, shuffleSign_union_right hdisj_sing]
            congr 1
            · unfold shuffleSign
              congr 1
              have hfilt_L : ((D ×ˢ {inL iLast}).filter fun p => p.2 < p.1).card = (D \ sL0).card := by
                refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
                · intro ⟨x, y⟩ hxy
                  have h := Finset.mem_filter.mp hxy
                  have hprod := Finset.mem_product.mp h.1
                  have hy : y = inL iLast := Finset.mem_singleton.mp hprod.2
                  refine Finset.mem_sdiff.mpr ⟨hprod.1, fun hx0 => ?_⟩
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx0
                  have hilt : i.val < k := (Finset.mem_filter.mp hi).2
                  have hlt : inL iLast < inL i := hy ▸ h.2
                  simp only [inL, iLast, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] at hlt
                  omega
                · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hx
                  have hy1 : y₁ = inL iLast := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
                  have hy2 : y₂ = inL iLast := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
                  exact Prod.ext hx (hy1.trans hy2.symm)
                · intro x hx
                  obtain ⟨j', rfl⟩ := hDallR x hx
                  exact ⟨(inR j', inL iLast), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx).1, Finset.mem_singleton_self _⟩,
                     hlt_LR iLast j'⟩, rfl⟩
              rw [hfilt_L, hDcard]
            · unfold shuffleSign
              congr 1
              refine Finset.card_bij (fun p hp => ?_) ?_ ?_ ?_
              · have h := Finset.mem_filter.mp hp
                have hprod := Finset.mem_product.mp h.1
                have hy : p.2 = inR j := Finset.mem_singleton.mp hprod.2
                have hx_not0 : p.1 ∉ sL0 := by
                  intro hx0; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
                  exact lt_asymm (hlt_LR i j) (hi ▸ hy ▸ h.2)
                have hx_img : p.1 ∈ Finset.univ.image (fun a : Fin k => inR (g a)) := by
                  rw [hg_ok.2]; exact Finset.mem_sdiff.mpr ⟨hprod.1, hx_not0⟩
                exact (Finset.mem_image.mp hx_img).choose
              · intro p hp
                have h := Finset.mem_filter.mp hp
                have hprod := Finset.mem_product.mp h.1
                have hy : p.2 = inR j := Finset.mem_singleton.mp hprod.2
                have hx_not0 : p.1 ∉ sL0 := by
                  intro hx0; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
                  exact lt_asymm (hlt_LR i j) (hi ▸ hy ▸ h.2)
                have hx_img : p.1 ∈ Finset.univ.image (fun a : Fin k => inR (g a)) := by
                  rw [hg_ok.2]; exact Finset.mem_sdiff.mpr ⟨hprod.1, hx_not0⟩
                have hspec := (Finset.mem_image.mp hx_img).choose_spec
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hlt : inR j < inR (g (Finset.mem_image.mp hx_img).choose) := by
                  rw [hspec.2]; exact hy ▸ h.2
                simp only [inR, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] at hlt
                exact Fin.lt_def.mpr (by convert Nat.lt_of_add_lt_add_left hlt; simp [inR])
              · intro p₁ hp₁ p₂ hp₂ heq
                have h1 := Finset.mem_filter.mp hp₁
                have h2 := Finset.mem_filter.mp hp₂
                have hy1 : p₁.2 = inR j := Finset.mem_singleton.mp (Finset.mem_product.mp h1.1).2
                have hy2 : p₂.2 = inR j := Finset.mem_singleton.mp (Finset.mem_product.mp h2.1).2
                have hx1_not0 : p₁.1 ∉ sL0 := by
                  intro hx0; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
                  exact lt_asymm (hlt_LR i j) (hi ▸ hy1 ▸ h1.2)
                have hx2_not0 : p₂.1 ∉ sL0 := by
                  intro hx0; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0
                  exact lt_asymm (hlt_LR i j) (hi ▸ hy2 ▸ h2.2)
                have hsp1 := (Finset.mem_image.mp (hg_ok.2 ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp h1.1).1, hx1_not0⟩)).choose_spec
                have hsp2 := (Finset.mem_image.mp (hg_ok.2 ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp h2.1).1, hx2_not0⟩)).choose_spec
                have hx_eq : p₁.1 = p₂.1 := by rw [← hsp1.2, ← hsp2.2, heq]
                exact Prod.ext hx_eq (hy1.trans hy2.symm)
              · intro a ha
                have hjga : j < g a := (Finset.mem_filter.mp ha).2
                have hinD : inR (g a) ∈ D := by
                  have : inR (g a) ∈ D \ sL0 := hg_ok.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
                  exact (Finset.mem_sdiff.mp this).1
                refine ⟨(inR (g a), inR j), Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hinD, Finset.mem_singleton_self _⟩, by
                    simp only [inR, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
                    exact Nat.add_lt_add_left (Fin.lt_def.mp hjga) r⟩, ?_⟩
                have hx_not0 : inR (g a) ∉ sL0 := by
                  intro hx0; obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hx0
                  exact hdisj_LR i (g a) heq
                have hsp := (Finset.mem_image.mp (hg_ok.2 ▸ Finset.mem_sdiff.mpr ⟨hinD, hx_not0⟩)).choose_spec
                exact hg_ok.1 (Sum.inr.inj (finSumFinEquiv.injective hsp.2))
          have hinv_split :
              (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ f p.2 < f p.1).card =
              (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ g p.2 < g p.1).card +
              (Finset.univ.filter fun a : Fin k => j < g a).card := by
            let S1 := (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) =>
              p.1 < p.2 ∧ f p.2 < f p.1 ∧ p.2 ≠ Fin.last k)
            let S2 := (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) =>
              p.1 < p.2 ∧ f p.2 < f p.1 ∧ p.2 = Fin.last k)
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]; intro p h1 h2
              exact (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2
            have hunion : S1 ∪ S2 = Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) =>
                p.1 < p.2 ∧ f p.2 < f p.1 := by
              ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
            congr 1
            · refine Finset.card_bij (fun p hp =>
                  ((⟨p.1.val, by
                    have h := (Finset.mem_filter.mp hp).2
                    have hlt2 : p.2.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
                      (fun heq => h.2.2 (Fin.ext heq))
                    exact lt_trans (Fin.lt_def.mp h.1) hlt2⟩ : Fin k),
                   (⟨p.2.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
                     (fun heq => (Finset.mem_filter.mp hp).2.2.2 (Fin.ext heq))⟩ : Fin k))) ?_ ?_ ?_
              · intro p hp
                have h := (Finset.mem_filter.mp hp).2
                have hlt2 : p.2.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
                  (fun heq => h.2.2 (Fin.ext heq))
                have hlt1 : p.1.val < k := lt_trans (Fin.lt_def.mp h.1) hlt2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨h.1, ?_⟩
                have hf1 : f p.1 = g ⟨p.1.val, hlt1⟩ :=
                  Fin.snoc_castSucc (α := fun _ => Fin r) j g ⟨p.1.val, hlt1⟩
                have hf2 : f p.2 = g ⟨p.2.val, hlt2⟩ :=
                  Fin.snoc_castSucc (α := fun _ => Fin r) j g ⟨p.2.val, hlt2⟩
                rw [← hf1, ← hf2]; exact h.2.1
              · intro p₁ _ p₂ _ h
                exact Prod.ext (Fin.ext (by simpa using congrArg (fun x => x.1.val) h))
                  (Fin.ext (by simpa using congrArg (fun x => x.2.val) h))
              · intro ⟨a, b⟩ hab
                have h := (Finset.mem_filter.mp hab).2
                refine ⟨(a.castSucc, b.castSucc), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr h.1,
                   by simpa [f] using h.2, (Fin.castSucc_lt_last b).ne⟩, by ext <;> rfl⟩
            · refine Finset.card_bij (fun p hp =>
                  (⟨p.1.val, Fin.lt_def.mp ((Finset.mem_filter.mp hp).2.2.2 ▸ (Finset.mem_filter.mp hp).2.1)⟩ : Fin k)) ?_ ?_ ?_
              · intro p hp
                have h := (Finset.mem_filter.mp hp).2
                have hlt1 : p.1.val < k := Fin.lt_def.mp (h.2.2 ▸ h.1)
                have hf1 : f p.1 = g ⟨p.1.val, hlt1⟩ :=
                  Fin.snoc_castSucc (α := fun _ => Fin r) j g ⟨p.1.val, hlt1⟩
                have hf2 : f p.2 = j := by rw [h.2.2]; simp [f]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hf1, ← hf2]; exact h.2.1
              · intro p₁ hp₁ p₂ hp₂ h
                have h2₁ := (Finset.mem_filter.mp hp₁).2.2.2
                have h2₂ := (Finset.mem_filter.mp hp₂).2.2.2
                exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h)) (h2₁.trans h2₂.symm)
              · intro a ha
                have hjga : j < g a := (Finset.mem_filter.mp ha).2
                refine ⟨(a.castSucc, Fin.last k), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Fin.castSucc_lt_last a,
                   by simpa [f] using hjga, rfl⟩, by ext; rfl⟩
          have hprod_split : ∏ a : Fin (k + 1), M ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ (f a) =
              (∏ a : Fin k, M ⟨a.val, lt_of_lt_of_le a.isLt (Nat.le_of_succ_le hk)⟩ (g a)) *
                M iLast j := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun a _ => by simp [f]
            · simp [f, iLast]
          rw [hshuf, hinv_split, hprod_split, Nat.choose_succ_succ, Nat.choose_one_right,
            pow_add, pow_add]
          ring
        · rw [ite_eq_right hg_ok, ite_eq_right (mt hcond_iff.mp hg_ok)]
          ring
      · rw [ite_eq_right (by tauto)]
        symm
        refine Finset.sum_eq_zero fun g _ => ?_
        split_ifs with hf_ok
        · exfalso
          have : inR j ∈ C \ sL := by
            rw [← hf_ok.2]
            exact Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, by simp [eFn]⟩
          exact hinR_C (Finset.mem_sdiff.mp this).1
        · rfl
  -- Specialize hprefix to k = r and C = Finset.univ!
  have hfilt_univ : (Finset.univ.filter fun i : Fin r => i.val < r) = Finset.univ := by
    ext i; simp
  have hsL_compl : (Finset.univ : Finset (Fin (r + r))) \ (Finset.univ.image inL) =
      Finset.univ.image inR := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    rcases h : finSumFinEquiv.symm x with i | j
    · have hx : x = inL i := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hx
      constructor
      · intro hnot; exact (hnot ⟨i, rfl⟩).elim
      · rintro ⟨j, hj⟩; exact (hdisj_LR i j hj.symm).elim
    · have hx : x = inR j := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hx
      constructor
      · intro _; exact ⟨j, rfl⟩
      · intro _ ⟨i, hi⟩; exact hdisj_LR i j hi
  have hR_card : (Finset.univ.image inR).card = r := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hspec := hprefix r (le_refl r) Finset.univ (Finset.subset_univ _)
    (by rw [hfilt_univ, hsL_compl, hR_card])
    (fun x hx => by
      rw [hfilt_univ, hsL_compl] at hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩)
  rw [hcross_sum, ← hfilt_univ, hspec, hfilt_univ, hsL_compl]
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  have hsum_inj : ∑ f : Fin r → Fin r,
      (if Function.Injective f ∧ Finset.univ.image (fun a => inR (f a)) = Finset.univ.image inR then
        ((-1 : ℂ) ^ (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ f p.2 < f p.1).card) *
          ∏ a : Fin r, M ⟨a.val, lt_of_lt_of_le a.isLt (le_refl r)⟩ (f a)
      else 0) =
      ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin r)),
        ((-1 : ℂ) ^ (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ f p.2 < f p.1).card) *
          ∏ a : Fin r, M a (f a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hf).2
      have himg : Finset.univ.image (fun a => inR (f a)) = Finset.univ.image inR := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ => ⟨f a, ha⟩, fun ⟨j, hj⟩ => by obtain ⟨a, rfl⟩ := hsurj j; exact ⟨a, hj⟩⟩
      rw [ite_eq_left ⟨hf, himg⟩, ite_eq_left hf]
    · rw [ite_eq_right (fun h => hf h.1), ite_eq_right hf]
  have hpull : (∑ f : Fin r → Fin r,
      if Function.Injective f ∧ Finset.univ.image (fun a => inR (f a)) = Finset.univ.image inR then
        ((-1 : ℂ) ^ r.choose 2) *
          ((-1 : ℂ) ^ (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ f p.2 < f p.1).card) *
          ∏ a : Fin r, M ⟨a.val, lt_of_lt_of_le a.isLt (le_refl r)⟩ (f a)
      else 0) =
      ((-1 : ℂ) ^ r.choose 2) * ∑ f : Fin r → Fin r,
        if Function.Injective f ∧ Finset.univ.image (fun a => inR (f a)) = Finset.univ.image inR then
          ((-1 : ℂ) ^ (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ f p.2 < f p.1).card) *
            ∏ a : Fin r, M ⟨a.val, lt_of_lt_of_le a.isLt (le_refl r)⟩ (f a)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  rw [hpull, hsum_inj, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin r)) _ => (σ : Fin r → Fin r))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun f hf => by
      have hbij := Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2
      exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩)
    (fun σ _ => ?_)
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  rw [perm_sign_eq_neg_one_pow_inv σ]

end SecantQuant
