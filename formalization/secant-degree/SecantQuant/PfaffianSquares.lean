import SecantQuant.PfaffianCayley
import SecantQuant.CrossOne

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Exact sum-of-squares Pfaffian identity (unconditional for all skew-symmetric `S`):
`(sum_{A ⊆ univ} ‖pfaffian S A‖^2)^2 = (det (1 + Sᴴ * S)).re`. -/
theorem sum_sq_pfaffian_sq_eq_det {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S) :
    (∑ A : Finset (Fin N), ‖pfaffian S A‖ ^ 2) ^ 2 = (1 + Sᴴ * S).det.re := by
  let inL (a : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inl a)
  let inR (b : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inr b)
  let Lall : Finset (Fin (N + N)) := Finset.univ.image inL
  let Rall : Finset (Fin (N + N)) := Finset.univ.image inR
  have hlt_LR : ∀ a b : Fin N, inL a < inR b := fun a b => by
    simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  have hdisj_LR : Disjoint Lall Rall := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    exact (hlt_LR a b).ne hb.symm
  let M_blk := Matrix.fromBlocks S (1 : Matrix (Fin N) (Fin N) ℂ) (-1) (-S.map star)
  let M : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
    M_blk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hM_skew : Mᵀ = -M := by
    have hS_skew : ∀ x y : Fin N, S y x = -S x y := fun x y => by
      have := congrFun (congrFun hS x) y
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    ext u v
    simp only [M, M_blk, Matrix.transpose_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.neg_apply, Matrix.map_apply, neg_neg]
    · exact hS_skew a b
    · by_cases h : a = b <;> simp [h, eq_comm]
    · by_cases h : a = b <;> simp [h, eq_comm]
    · rw [hS_skew a b, star_neg, neg_neg]
  have hdetM : M.det = (1 + Sᴴ * S).det := by
    have heq : M.det = M_blk.det := Matrix.det_submatrix_equiv_self finSumFinEquiv.symm M_blk
    rw [heq, det_double_block_eq hS]
  -- Evaluate pfaffian M univ = (-1)^(N.choose 2) * ∑ A, ‖pfaffian S A‖^2
  let M_L : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
    (Matrix.fromBlocks S 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let M_R : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
    (Matrix.fromBlocks 0 0 0 (-S.map star)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have htwo_M : twoForm M = twoForm M_L + twoForm M_R + crossForm (1 : Matrix (Fin N) (Fin N) ℂ) := by
    unfold crossForm
    rw [← twoForm_add, ← twoForm_add]
    congr 1; ext u v
    simp only [M, M_blk, M_L, M_R, Matrix.add_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
      simp [Matrix.one_apply]
  have hML_supp : ∀ k C, extPow (twoForm M_L) k C ≠ 0 → C ⊆ Lall := by
    intro k; induction k with
    | zero =>
      intro C hC; simp only [extPow, extOne] at hC
      by_cases h : C = ∅
      · subst h; exact Finset.empty_subset _
      · exact (hC (ite_eq_right h)).elim
    | succ k ih =>
      intro C hC; simp only [extPow, wedge] at hC
      have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
          extPow (twoForm M_L) k B * twoForm M_L (C \ B) ≠ 0 := by
        by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
      obtain ⟨B, hB, hterm⟩ := hex
      have hB_sub := ih B (fun h => hterm (by simp [h]))
      have hCB_ne : twoForm M_L (C \ B) ≠ 0 := fun h => hterm (by simp [h])
      have hCB_sub : C \ B ⊆ Lall := by
        unfold twoForm at hCB_ne
        have hex2 : ∃ u v, (if u < v ∧ C \ B = {u, v} then M_L u v else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
        obtain ⟨u, v, huv⟩ := hex2
        split_ifs at huv with hcond
        · rcases hcond with ⟨_, hEq⟩
          rw [hEq]
          have hu : u ∈ Lall := by
            rcases hu' : finSumFinEquiv.symm u with a | a
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hu').symm⟩
            · exfalso; apply huv; simp only [M_L, Matrix.submatrix_apply, hu']
              rcases finSumFinEquiv.symm v with b | b <;> simp
          have hv : v ∈ Lall := by
            rcases hv' : finSumFinEquiv.symm v with b | b
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
                by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hv').symm⟩
            · exfalso; apply huv; simp only [M_L, Matrix.submatrix_apply, hv']
              rcases finSumFinEquiv.symm u with a | a <;> simp
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact (huv rfl).elim
      rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
      exact Finset.union_subset hB_sub hCB_sub
  have hMR_supp : ∀ k C, extPow (twoForm M_R) k C ≠ 0 → C ⊆ Rall := by
    intro k; induction k with
    | zero =>
      intro C hC; simp only [extPow, extOne] at hC
      by_cases h : C = ∅
      · subst h; exact Finset.empty_subset _
      · exact (hC (ite_eq_right h)).elim
    | succ k ih =>
      intro C hC; simp only [extPow, wedge] at hC
      have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
          extPow (twoForm M_R) k B * twoForm M_R (C \ B) ≠ 0 := by
        by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
      obtain ⟨B, hB, hterm⟩ := hex
      have hB_sub := ih B (fun h => hterm (by simp [h]))
      have hCB_ne : twoForm M_R (C \ B) ≠ 0 := fun h => hterm (by simp [h])
      have hCB_sub : C \ B ⊆ Rall := by
        unfold twoForm at hCB_ne
        have hex2 : ∃ u v, (if u < v ∧ C \ B = {u, v} then M_R u v else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
        obtain ⟨u, v, huv⟩ := hex2
        split_ifs at huv with hcond
        · rcases hcond with ⟨_, hEq⟩
          rw [hEq]
          have hu : u ∈ Rall := by
            rcases hu' : finSumFinEquiv.symm u with a | a
            · exfalso; apply huv; simp only [M_R, Matrix.submatrix_apply, hu']
              rcases finSumFinEquiv.symm v with b | b <;> simp
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hu').symm⟩
          have hv : v ∈ Rall := by
            rcases hv' : finSumFinEquiv.symm v with b | b
            · exfalso; apply huv; simp only [M_R, Matrix.submatrix_apply, hv']
              rcases finSumFinEquiv.symm u with a | a <;> simp
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
                by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hv').symm⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact (huv rfl).elim
      rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
      exact Finset.union_subset hB_sub hCB_sub
  have hpfM : pfaffian M Finset.univ =
      ((-1 : ℂ) ^ N.choose 2) * ((∑ A : Finset (Fin N), ‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by
    unfold pfaffian
    rw [htwo_M]
    have hMLR_even : IsEvenExt (twoForm M_L + twoForm M_R) := fun C hodd => by
      simp only [Pi.add_apply, twoForm_isEven M_L C hodd, twoForm_isEven M_R C hodd, add_zero]
    have hMLR_0 : (twoForm M_L + twoForm M_R) ∅ = 0 := by
      simp only [Pi.add_apply, twoForm_empty, add_zero]
    have hcross0 : crossForm (1 : Matrix (Fin N) (Fin N) ℂ) ∅ = 0 := twoForm_empty _
    rw [extExp_add hMLR_0 hcross0 (wedge_comm_of_even hMLR_even _)]
    unfold wedge
    simp_rw [extExp_crossForm_one]
    -- Swap sums: ∑ B, ∑ K, if univ \ B = K.image inL ∪ K.image inR then ... else 0
    have hswap : ∑ B ∈ (Finset.univ : Finset (Fin (N + N))).powerset,
        shuffleSign B (Finset.univ \ B) *
          extExp (twoForm M_L + twoForm M_R) B *
          (∑ K ∈ (Finset.univ : Finset (Fin N)).powerset,
            if Finset.univ \ B = K.image inL ∪ K.image inR then ((-1 : ℂ) ^ K.card.choose 2) else 0) =
        ∑ K ∈ (Finset.univ : Finset (Fin N)).powerset,
          let A := Finset.univ \ K
          shuffleSign (A.image inL ∪ A.image inR) (K.image inL ∪ K.image inR) *
            extExp (twoForm M_L + twoForm M_R) (A.image inL ∪ A.image inR) *
            ((-1 : ℂ) ^ K.card.choose 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      set A := Finset.univ \ K
      have htarget : Finset.univ \ (A.image inL ∪ A.image inR) = K.image inL ∪ K.image inR := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, A]
        rcases h : finSumFinEquiv.symm x with a | b
        · have hx : x = inL a := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
          subst hx
          have hinj : Function.Injective inL := fun x y h => Sum.inl.inj (finSumFinEquiv.injective h)
          have hnoR : ∀ c, inR c ≠ inL a := fun c h => (hlt_LR a c).ne h.symm
          simp [hinj.eq_iff, hnoR]
        · have hx : x = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
          subst hx
          have hinj : Function.Injective inR := fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)
          have hnoL : ∀ c, inL c ≠ inR b := fun c h => (hlt_LR c b).ne h
          simp [hinj.eq_iff, hnoL]
      rw [Finset.sum_eq_single (A.image inL ∪ A.image inR)]
      · rw [ite_eq_left htarget, htarget]
      · intro B _ hBne
        have hneq : Finset.univ \ B ≠ K.image inL ∪ K.image inR := by
          intro hEq; apply hBne
          rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ B), hEq, ← htarget,
            Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
        rw [ite_eq_right hneq, mul_zero]
      · intro h; exact (h (Finset.mem_powerset.mpr (Finset.subset_univ _))).elim
    rw [hswap]
    -- Reindex K ↦ A = Finset.univ \ K and evaluate each term
    have hsumA : ((∑ A : Finset (Fin N), ‖extExp (twoForm S) A‖ ^ 2 : ℝ) : ℂ) =
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; rfl
    rw [hsumA, Finset.mul_sum]
    refine Finset.sum_bij (fun K _ => Finset.univ \ K)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun K₁ _ K₂ _ h => by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ K₁), h,
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ K₂)])
      (fun A _ => ⟨Finset.univ \ A, Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)⟩)
      (fun K _ => ?_)
    set A := Finset.univ \ K
    -- Evaluate extExp (twoForm M_L + twoForm M_R) (A.image inL ∪ A.image inR)
    have hLR_eval : extExp (twoForm M_L + twoForm M_R) (A.image inL ∪ A.image inR) =
        ((-1 : ℂ) ^ (A.card / 2)) * ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by
      rw [extExp_add (twoForm_empty M_L) (twoForm_empty M_R) (wedge_comm_of_even (twoForm_isEven M_L) _)]
      unfold wedge
      have hdisjA : Disjoint (A.image inL) (A.image inR) :=
        hdisj_LR.mono (Finset.image_subset_image (Finset.subset_univ _))
          (Finset.image_subset_image (Finset.subset_univ _))
      rw [Finset.sum_eq_single (A.image inL)]
      · rw [Finset.union_sdiff_cancel_left hdisjA]
        have hshuf1 : shuffleSign (A.image inL) (A.image inR) = 1 := by
          unfold shuffleSign
          have h0 : ((A.image inL ×ˢ A.image inR).filter fun p => p.2 < p.1).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ hxy hlt
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
            exact lt_asymm (hlt_LR a b) hlt
          rw [h0, pow_zero]
        have hinL_mono : StrictMono inL := fun a b hab => by
          simp only [inL, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]; exact hab
        have hinR_mono : StrictMono inR := fun a b hab => by
          simp only [inR, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]; exact Nat.add_lt_add_left hab N
        have hL_val : extExp (twoForm M_L) (A.image inL) = pfaffian S A := by
          change pfaffian M_L (A.image inL) = _
          rw [← pfaffian_submatrix_strictMono M_L hinL_mono A]
          congr 1; ext a b
          simp only [M_L, inL, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁]
        have hR_val : extExp (twoForm M_R) (A.image inR) =
            ((-1 : ℂ) ^ (A.card / 2)) * star (pfaffian S A) := by
          change pfaffian M_R (A.image inR) = _
          rw [← pfaffian_submatrix_strictMono M_R hinR_mono A]
          have hsub : M_R.submatrix inR inR = -(S.map star) := by
            ext a b
            simp only [M_R, inR, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₂₂]
          rw [hsub, pfaffian_neg, pfaffian_conj]
        rw [hshuf1, one_mul, hL_val, hR_val]
        calc
          pfaffian S A * (((-1 : ℂ) ^ (A.card / 2)) * star (pfaffian S A))
              = ((-1 : ℂ) ^ (A.card / 2)) * (pfaffian S A * star (pfaffian S A)) := by ring
          _ = ((-1 : ℂ) ^ (A.card / 2)) * ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro B hB hBne
        have hBsub := Finset.mem_powerset.mp hB
        by_cases h1 : B ⊆ Lall
        · by_cases h2 : (A.image inL ∪ A.image inR) \ B ⊆ Rall
          · exfalso; apply hBne
            ext x
            constructor
            · intro hxB
              rcases Finset.mem_union.mp (hBsub hxB) with hL | hR
              · exact hL
              · exact (Finset.disjoint_left.mp hdisj_LR (h1 hxB)
                  (Finset.image_subset_image (Finset.subset_univ _) hR)).elim
            · intro hxL
              by_contra hnot
              have hm : x ∈ (A.image inL ∪ A.image inR) \ B :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxL, hnot⟩
              exact Finset.disjoint_left.mp hdisj_LR
                (Finset.image_subset_image (Finset.subset_univ _) hxL) (h2 hm)
          · have h0 : extExp (twoForm M_R) ((A.image inL ∪ A.image inR) \ B) = 0 := by
              unfold extExp
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hk : extPow (twoForm M_R) k ((A.image inL ∪ A.image inR) \ B) = 0
              · simp [hk]
              · exact (h2 (hMR_supp k _ hk)).elim
            simp [h0]
        · have h0 : extExp (twoForm M_L) B = 0 := by
            unfold extExp
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : extPow (twoForm M_L) k B = 0
            · simp [hk]
            · exact (h1 (hML_supp k B hk)).elim
          simp [h0]
      · intro h; exact (h (Finset.mem_powerset.mpr Finset.subset_union_left)).elim
    dsimp only
    rw [hLR_eval]
    by_cases hoddA : Odd A.card
    · rw [pfaffian_odd S hoddA]; simp
    · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hoddA
      -- Show shuffleSign (A.image inL ∪ A.image inR) (K.image inL ∪ K.image inR) = 1
      have hshuf_AK : shuffleSign (A.image inL ∪ A.image inR) (K.image inL ∪ K.image inR) = 1 := by
        have hd1 : Disjoint (A.image inL) (A.image inR) :=
          hdisj_LR.mono (Finset.image_subset_image (Finset.subset_univ _))
            (Finset.image_subset_image (Finset.subset_univ _))
        have hd2 : Disjoint (K.image inL) (K.image inR) :=
          hdisj_LR.mono (Finset.image_subset_image (Finset.subset_univ _))
            (Finset.image_subset_image (Finset.subset_univ _))
        rw [shuffleSign_union_left hd1, shuffleSign_union_right hd2, shuffleSign_union_right hd2]
        have hsLR : shuffleSign (A.image inL) (K.image inR) = 1 := by
          unfold shuffleSign
          have h0 : ((A.image inL ×ˢ K.image inR).filter fun p => p.2 < p.1).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ hxy hlt
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
            exact lt_asymm (hlt_LR a b) hlt
          rw [h0, pow_zero]
        have hsRL : shuffleSign (A.image inR) (K.image inL) = 1 := by
          unfold shuffleSign
          have hcard : ((A.image inR ×ˢ K.image inL).filter fun p => p.2 < p.1).card = A.card * K.card := by
            have hall : ((A.image inR ×ˢ K.image inL).filter fun p => p.2 < p.1) =
                A.image inR ×ˢ K.image inL := Finset.filter_eq_self.mpr fun ⟨x, y⟩ hxy => by
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
              exact hlt_LR b a
            rw [hall, Finset.card_product,
              Finset.card_image_of_injective _ (fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)),
              Finset.card_image_of_injective _ (fun x y h => Sum.inl.inj (finSumFinEquiv.injective h))]
          rw [hcard, hm, show (m + m) * K.card = 2 * (m * K.card) by ring, pow_mul]; norm_num
        have hsEq : shuffleSign (A.image inL) (K.image inL) = shuffleSign (A.image inR) (K.image inR) := by
          unfold shuffleSign; congr 1
          refine Finset.card_bij (fun p hp =>
              (inR (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).choose,
               inR (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).choose)) ?_ ?_ ?_
          · intro p hp
            have h := Finset.mem_filter.mp hp
            have hpr := Finset.mem_product.mp h.1
            have hsp1 := (Finset.mem_image.mp hpr.1).choose_spec
            have hsp2 := (Finset.mem_image.mp hpr.2).choose_spec
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ hsp1.1, Finset.mem_image_of_mem _ hsp2.1⟩, ?_⟩
            have hlt : inL (Finset.mem_image.mp hpr.2).choose <
                inL (Finset.mem_image.mp hpr.1).choose := by
              rw [hsp1.2, hsp2.2]; exact h.2
            simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hlt ⊢; omega
          · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
            have hsp1x := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).choose_spec.2
            have hsp2x := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).choose_spec.2
            have hsp1y := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).choose_spec.2
            have hsp2y := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).choose_spec.2
            have hx := Sum.inr.inj (finSumFinEquiv.injective (congrArg Prod.fst heq))
            have hy := Sum.inr.inj (finSumFinEquiv.injective (congrArg Prod.snd heq))
            exact Prod.ext (by rw [← hsp1x, ← hsp2x, hx]) (by rw [← hsp1y, ← hsp2y, hy])
          · intro ⟨x, y⟩ hxy
            have h := Finset.mem_filter.mp hxy
            have hpr := Finset.mem_product.mp h.1
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpr.1
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpr.2
            have hlt : inL b < inL a := by
              have hltR : inR b < inR a := h.2
              simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hltR ⊢; omega
            refine ⟨(inL a, inL b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, hlt⟩, ?_⟩
            have hspa := (Finset.mem_image.mp (Finset.mem_image_of_mem inL ha)).choose_spec.2
            have hspb := (Finset.mem_image.mp (Finset.mem_image_of_mem inL hb)).choose_spec.2
            exact Prod.ext (congrArg inR (Sum.inl.inj (finSumFinEquiv.injective hspa)))
              (congrArg inR (Sum.inl.inj (finSumFinEquiv.injective hspb)))
        rw [hsLR, hsRL, hsEq, mul_one, one_mul, shuffleSign_sq]
      -- Parity identity: (-1)^(A.card / 2) * (-1)^(K.card.choose 2) = (-1)^(N.choose 2)
      have hcard_sum : A.card + K.card = N := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
        simpa [A] using this
      have hparity : ((-1 : ℂ) ^ (A.card / 2)) * ((-1 : ℂ) ^ K.card.choose 2) =
          (-1 : ℂ) ^ N.choose 2 := by
        have hdiv : A.card / 2 = m := by omega
        have hN : N = K.card + 2 * m := by omega
        rw [hdiv, ← pow_add, show N.choose 2 = (K.card + 2 * m).choose 2 from congrArg (·.choose 2) hN]
        have hch : (K.card + 2 * m).choose 2 = (m + K.card.choose 2) + 2 * (m * K.card + m * (m - 1)) := by
          have h1 : ∀ a b : ℕ, (a + 2 * b).choose 2 = (b + a.choose 2) + 2 * (b * a + b * (b - 1)) := by
            intro a b
            induction b with
            | zero => simp
            | succ b ih =>
              have hstep : a + 2 * (b + 1) = (a + 2 * b) + 1 + 1 := by omega
              rw [hstep, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_succ_succ,
                Nat.choose_one_right, ih]
              cases b with
              | zero => simp; ring
              | succ b' =>
                simp only [Nat.add_sub_cancel]
                ring
          exact h1 K.card m
        rw [hch]
        conv_rhs => rw [pow_add, pow_mul]
        norm_num
      rw [hshuf_AK, one_mul]
      calc
        ((-1 : ℂ) ^ (A.card / 2)) * ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ K.card.choose 2)
            = (((-1 : ℂ) ^ (A.card / 2)) * ((-1 : ℂ) ^ K.card.choose 2)) * ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((-1 : ℂ) ^ N.choose 2) * ((‖pfaffian S A‖ ^ 2 : ℝ) : ℂ) := by rw [hparity]
  -- Square hpfM and apply det_eq_pfaffian_sq!
  have hsq_M := det_eq_pfaffian_sq hM_skew
  rw [hdetM, hpfM, mul_pow, ← pow_mul, mul_comm (N.choose 2) 2, pow_mul] at hsq_M
  have hneg : ((-1 : ℂ) ^ 2) ^ N.choose 2 = 1 := by norm_num
  rw [hneg, one_mul, ← Complex.ofReal_pow] at hsq_M
  have hre := congrArg Complex.re hsq_M
  simpa only [Complex.ofReal_re] using hre.symm

end SecantQuant
