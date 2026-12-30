import SecantQuant.CrossBasic

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-! ## Exterior exponential volume bound `sum_A |Pf S[A]|^2 <= exp (||S||_F^2 / 2)` -/

/-- Exact determinant identity for the `2N × 2N` block matrix `[[S, 1], [-1, -S̄]]`:
when `Sᵀ = -S`, `det (fromBlocks S 1 (-1) (-S.map star)) = det (1 + Sᴴ * S)`. -/
lemma det_double_block_eq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S) :
    (Matrix.fromBlocks S (1 : Matrix (Fin N) (Fin N) ℂ) (-1) (-S.map star)).det =
      (1 + Sᴴ * S).det := by
  have hSbar : S.map star = -Sᴴ := by
    ext i j
    have h1 := congrFun (congrFun hS j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply, h1, star_neg]
  have hprod : Matrix.fromBlocks S (1 : Matrix (Fin N) (Fin N) ℂ) (-1) (-S.map star) *
      Matrix.fromBlocks 1 0 (-S) 1 * Matrix.fromBlocks 0 (-1) 1 0 =
      Matrix.fromBlocks 1 0 (-S.map star) (1 + Sᴴ * S) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add,
      Matrix.mul_neg, neg_neg, hSbar]
    congr 1
    · simp
    · simp [add_comm]
  have hdet1 : (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 (-S) 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdet2 : (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℂ) (-1 : Matrix (Fin N) (Fin N) ℂ)
      (1 : Matrix (Fin N) (Fin N) ℂ) 0).det = 1 := by
    have hfac : Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℂ) (-1 : Matrix (Fin N) (Fin N) ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ) 0 =
        Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (-1) 0 1 *
          Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 1 1 *
          Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (-1) 0 1 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]
    ring
  have hdet3 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hdet1, hdet2, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet3
  exact hdet3

/-- Exact evaluation of `extExp (crossForm 1)` on every subset `C ⊆ Fin (N + N)`:
nonzero only when `C = K.image inL ∪ K.image inR`, where its value is `(-1)^(|K|.choose 2)`. -/
lemma extExp_crossForm_one {N : ℕ} (C : Finset (Fin (N + N))) :
    let inL (a : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inl a)
    let inR (b : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inr b)
    extExp (crossForm (1 : Matrix (Fin N) (Fin N) ℂ)) C =
      ∑ K ∈ (Finset.univ : Finset (Fin N)).powerset,
        if C = K.image inL ∪ K.image inR then ((-1 : ℂ) ^ K.card.choose 2) else 0 := by
  intro inL inR
  have hlt_LR : ∀ a b : Fin N, inL a < inR b := fun a b => by
    simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  let β (i : Fin N) : ExtAlg (N + N) := fun D => if D = {inL i, inR i} then 1 else 0
  have hβ_even : ∀ i, IsEvenExt (β i) := by
    intro i D hodd; unfold β; split_ifs with h
    · exfalso; rw [h, Finset.card_pair (hlt_LR i i).ne] at hodd
      exact Nat.not_even_iff_odd.mpr hodd even_two
    · rfl
  have hβ0 : ∀ i, β i ∅ = 0 := fun i => by
    unfold β; exact ite_eq_right (Finset.insert_nonempty _ _).ne_empty.symm
  have hβ_sq : ∀ i, wedge (β i) (β i) = 0 := by
    intro i; funext D; unfold wedge β
    refine Finset.sum_eq_zero fun B hB => ?_
    by_cases h1 : B = {inL i, inR i}
    · subst h1
      have h2 : D \ {inL i, inR i} ≠ {inL i, inR i} := fun heq => by
        have hm : inL i ∈ D \ {inL i, inR i} := heq.symm ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, mul_zero, zero_mul]
  have hcross1 : crossForm (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ i : Fin N, β i := by
    funext D
    simp only [Finset.sum_apply, crossForm, twoForm, β]
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp_rw [← Equiv.sum_comp finSumFinEquiv]
    rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type]
    have hLL : ∑ i : Fin N, ∑ j : Fin N,
        (if inL i < inL j ∧ D = {inL i, inL j} then (0 : ℂ) else 0) = 0 := by simp
    have hRL : ∑ i : Fin N, ∑ j : Fin N,
        (if inR i < inL j ∧ D = {inR i, inL j} then (-(1 : Matrix (Fin N) (Fin N) ℂ)ᵀ) i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h => lt_asymm (hlt_LR j i) h.1
    have hRR : ∑ i : Fin N, ∑ j : Fin N,
        (if inR i < inR j ∧ D = {inR i, inR j} then (0 : ℂ) else 0) = 0 := by simp
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Finset.sum_add_distrib]
    change (∑ i, ∑ j, if inL i < inL j ∧ D = {inL i, inL j} then (0 : ℂ) else 0) +
        (∑ i, ∑ j, if inL i < inR j ∧ D = {inL i, inR j} then (1 : Matrix (Fin N) (Fin N) ℂ) i j else 0) +
        ((∑ i, ∑ j, if inR i < inL j ∧ D = {inR i, inL j} then (-(1 : Matrix (Fin N) (Fin N) ℂ)ᵀ) i j else 0) +
         (∑ i, ∑ j, if inR i < inR j ∧ D = {inR i, inR j} then (0 : ℂ) else 0)) = _
    rw [hLL, hRL, hRR, zero_add, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hlt_LR i i]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  -- By induction on S : Finset (Fin N), extExp (∑ i ∈ S, β i) D = ∑ K ∈ S.powerset, if D = K.image inL ∪ K.image inR then (-1)^(|K|.choose 2) else 0
  have hind : ∀ (S : Finset (Fin N)) (D : Finset (Fin (N + N))),
      extExp (∑ i ∈ S, β i) D =
        ∑ K ∈ S.powerset, if D = K.image inL ∪ K.image inR then ((-1 : ℂ) ^ K.card.choose 2) else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro D
      have h0 : extExp (0 : ExtAlg (N + N)) D = extOne D := by
        unfold extExp extOne
        rw [Finset.sum_eq_single 0]
        · simp [extPow, extOne]
        · intro k _ hk0
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp [extPow, wedge_zero_right]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
      simp only [Finset.sum_empty, h0, Finset.powerset_empty, Finset.sum_singleton,
        Finset.image_empty, Finset.union_empty, Finset.card_empty, Nat.choose_zero_succ,
        pow_zero, extOne]
    | @insert a S haS ih =>
      intro D
      have hS_even : IsEvenExt (∑ i ∈ S, β i) := by
        intro E hodd; simp only [Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => hβ_even i E hodd
      have hS0 : (∑ i ∈ S, β i) ∅ = 0 := by
        simp only [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => hβ0 i
      have hexp_β : extExp (β a) = extOne + β a := by
        unfold extExp
        have hgt : ∀ k ≥ 2, extPow (β a) k = 0 := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          induction m with
          | zero => simp [extPow, wedge_one_left, hβ_sq a]
          | succ m ihm =>
            rw [show 2 + (m + 1) = (2 + m) + 1 by omega, extPow, ihm (by omega), wedge_zero_left]
        have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a)
        have hlen : 2 ≤ N + N + 1 := by omega
        rw [← Finset.sum_subset (Finset.range_mono hlen)]
        · rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp [extPow, wedge_one_left]
        · intro k _ hk
          have hk2 : 2 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
          rw [hgt k hk2, smul_zero]
      rw [Finset.sum_insert haS, extExp_add (hβ0 a) hS0 (wedge_comm_of_even (hβ_even a) _),
        hexp_β, wedge_add_left, wedge_one_left]
      simp only [Pi.add_apply]
      rw [ih D]
      -- Compute wedge (β a) (extExp (∑ i ∈ S, β i)) D
      have hwedge_β : wedge (β a) (extExp (∑ i ∈ S, β i)) D =
          ∑ K ∈ S.powerset, if D = (insert a K).image inL ∪ (insert a K).image inR then
            ((-1 : ℂ) ^ (insert a K).card.choose 2) else 0 := by
        unfold wedge
        by_cases hmem : {inL a, inR a} ⊆ D
        · rw [Finset.sum_eq_single ({inL a, inR a} : Finset (Fin (N + N)))]
          · rw [show β a {inL a, inR a} = 1 from ite_eq_left rfl, mul_one, ih (D \ {inL a, inR a}),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun K hK => ?_
            have hKS : K ⊆ S := Finset.mem_powerset.mp hK
            have haK : a ∉ K := fun h => haS (hKS h)
            have hiff : (D \ {inL a, inR a} = K.image inL ∪ K.image inR) ↔
                (D = (insert a K).image inL ∪ (insert a K).image inR) := by
              have hnot_in : inL a ∉ K.image inL ∪ K.image inR ∧ inR a ∉ K.image inL ∪ K.image inR := by
                constructor
                · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
                  exact ⟨fun b hb h => haK ((Sum.inl.inj (finSumFinEquiv.injective h)) ▸ hb),
                    fun b _ h => (hlt_LR a b).ne h.symm⟩
                · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
                  exact ⟨fun b _ h => (hlt_LR b a).ne h,
                    fun b hb h => haK ((Sum.inr.inj (finSumFinEquiv.injective h)) ▸ hb)⟩
              have hunion_ins : (insert a K).image inL ∪ (insert a K).image inR =
                  {inL a, inR a} ∪ (K.image inL ∪ K.image inR) := by
                rw [Finset.image_insert, Finset.image_insert]
                ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
              rw [hunion_ins]
              constructor
              · intro heq; rw [← heq, Finset.union_sdiff_of_subset hmem]
              · intro heq; rw [heq, Finset.union_sdiff_cancel_left]
                rw [Finset.disjoint_left]; intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hnot_in.1; exact hnot_in.2
            by_cases hcond : D \ {inL a, inR a} = K.image inL ∪ K.image inR
            · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), hcond]
              -- Compute shuffleSign {inL a, inR a} (K.image inL ∪ K.image inR) = (-1)^(|K|)
              have hdisj_p : Disjoint ({inL a} : Finset (Fin (N + N))) {inR a} :=
                Finset.disjoint_singleton.mpr (hlt_LR a a).ne
              have hdisj_LRK : Disjoint (K.image inL) (K.image inR) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
                exact (hlt_LR i j).ne hj.symm
              rw [show ({inL a, inR a} : Finset (Fin (N + N))) = {inL a} ∪ {inR a} from rfl,
                shuffleSign_union_left hdisj_p, shuffleSign_union_right hdisj_LRK,
                shuffleSign_union_right hdisj_LRK]
              -- Count pairs: {inL a} vs K.image inL = #{b ∈ K : b < a}; {inL a} vs K.image inR = 0;
              -- {inR a} vs K.image inL = |K|; {inR a} vs K.image inR = #{b ∈ K : b < a} (cancels first!)
              have hs1 : shuffleSign {inL a} (K.image inR) = 1 := by
                unfold shuffleSign
                have h0 : (({inL a} ×ˢ K.image inR).filter fun p => p.2 < p.1).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro ⟨x, y⟩ hxy hlt
                  have hx : x = inL a := Finset.mem_singleton.mp (Finset.mem_product.mp hxy).1
                  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
                  exact lt_asymm (hlt_LR a b) (hx ▸ hlt)
                rw [h0, pow_zero]
              have hs2 : shuffleSign {inR a} (K.image inL) = (-1 : ℂ) ^ K.card := by
                unfold shuffleSign
                have hcard : (({inR a} ×ˢ K.image inL).filter fun p => p.2 < p.1).card = K.card := by
                  refine Finset.card_bij (fun p hp => ?_) ?_ ?_ ?_
                  · exact (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).choose
                  · intro p hp
                    exact (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).choose_spec.1
                  · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
                    have hx1 : x₁ = inR a := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
                    have hx2 : x₂ = inR a := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
                    have hy1 := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).choose_spec.2
                    have hy2 := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).choose_spec.2
                    exact Prod.ext (hx1.trans hx2.symm) (by rw [← hy1, ← hy2, heq])
                  · intro b hb
                    refine ⟨(inR a, inL b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                      ⟨Finset.mem_singleton_self _, Finset.mem_image_of_mem _ hb⟩, hlt_LR b a⟩, ?_⟩
                    have hsp := (Finset.mem_image.mp (Finset.mem_image_of_mem inL hb)).choose_spec.2
                    exact Sum.inl.inj (finSumFinEquiv.injective hsp)
                rw [hcard]
              have hs3 : shuffleSign {inL a} (K.image inL) = shuffleSign {inR a} (K.image inR) := by
                unfold shuffleSign; congr 1
                refine Finset.card_bij (fun p hp => (inR a, inR (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).choose)) ?_ ?_ ?_
                · intro p hp
                  have h := Finset.mem_filter.mp hp
                  have hpr := Finset.mem_product.mp h.1
                  have hx : p.1 = inL a := Finset.mem_singleton.mp hpr.1
                  have hsp := (Finset.mem_image.mp hpr.2).choose_spec
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_singleton_self _, Finset.mem_image_of_mem _ hsp.1⟩, ?_⟩
                  have hlt : inL (Finset.mem_image.mp hpr.2).choose < inL a := by rw [hsp.2, ← hx]; exact h.2
                  simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                    Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hlt ⊢
                  omega
                · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
                  have hx1 : x₁ = inL a := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
                  have hx2 : x₂ = inL a := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
                  have hsp1 := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).choose_spec.2
                  have hsp2 := (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).choose_spec.2
                  have hch : _ = _ := Sum.inr.inj (finSumFinEquiv.injective (congrArg Prod.snd heq))
                  exact Prod.ext (hx1.trans hx2.symm) (by rw [← hsp1, ← hsp2, hch])
                · intro ⟨x, y⟩ hxy
                  have h := Finset.mem_filter.mp hxy
                  have hpr := Finset.mem_product.mp h.1
                  have hx : x = inR a := Finset.mem_singleton.mp hpr.1
                  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpr.2
                  have hlt : inL b < inL a := by
                    have hltR : inR b < inR a := hx ▸ h.2
                    simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                      Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hltR ⊢; omega
                  refine ⟨(inL a, inL b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_singleton_self _, Finset.mem_image_of_mem _ hb⟩, hlt⟩, ?_⟩
                  have hsp := (Finset.mem_image.mp (Finset.mem_image_of_mem inL hb)).choose_spec.2
                  have hbe : _ = b := Sum.inl.inj (finSumFinEquiv.injective hsp)
                  exact Prod.ext hx.symm (congrArg inR hbe)
              rw [hs1, hs2, hs3, mul_one, Finset.card_insert_of_notMem haK,
                Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
              have hsq := shuffleSign_sq {inR a} (K.image inR)
              calc
                shuffleSign {inR a} (K.image inR) * ((-1 : ℂ) ^ K.card * shuffleSign {inR a} (K.image inR)) *
                    ((-1 : ℂ) ^ K.card.choose 2)
                    = (shuffleSign {inR a} (K.image inR) * shuffleSign {inR a} (K.image inR)) *
                        ((-1 : ℂ) ^ K.card * (-1 : ℂ) ^ K.card.choose 2) := by ring
                _ = (-1 : ℂ) ^ K.card * (-1 : ℂ) ^ K.card.choose 2 := by rw [hsq, one_mul]
                _ = (-1 : ℂ) ^ K.card * (-1 : ℂ) ^ K.card.choose (Nat.succ 1) := rfl
            · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond), mul_zero]
          · intro B _ hBne; dsimp only [β]; rw [ite_eq_right hBne, mul_zero, zero_mul]
          · intro h; exact (h (Finset.mem_powerset.mpr hmem)).elim
        · have hLHS0 : ∑ B ∈ D.powerset, shuffleSign B (D \ B) * β a B * extExp (∑ i ∈ S, β i) (D \ B) = 0 := by
            refine Finset.sum_eq_zero fun B hB => ?_
            have hne : B ≠ {inL a, inR a} := fun heq => hmem (heq ▸ Finset.mem_powerset.mp hB)
            dsimp only [β]
            rw [ite_eq_right hne, mul_zero, zero_mul]
          rw [hLHS0]
          symm
          refine Finset.sum_eq_zero fun K _ => ite_eq_right fun heq => hmem ?_
          rw [heq]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      rw [hwedge_β, Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        intro K₁ hK₁ K₂ hK₂ hEq
        have ha1 : a ∉ K₁ := fun h => haS (Finset.mem_powerset.mp hK₁ h)
        have ha2 : a ∉ K₂ := fun h => haS (Finset.mem_powerset.mp hK₂ h)
        have := congrArg (fun s => s.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]; intro K hK1 hK2
        obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK2
        exact haS (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self _ _))
  rw [hcross1]
  exact hind Finset.univ C

end SecantQuant
