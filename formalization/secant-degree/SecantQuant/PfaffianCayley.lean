import SecantQuant.PfaffianBorder

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Cayley's Pfaffian theorem (unconditional for ALL `N` and skew-symmetric `S`):
`S.det = (pfaffian S Finset.univ)^2`. -/
theorem det_eq_pfaffian_sq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S) :
    S.det = (pfaffian S Finset.univ) ^ 2 := by
  by_cases hodd : Odd N
  · -- Odd N: both S.det and pfaffian S univ vanish
    have hpf0 : pfaffian S Finset.univ = 0 := pfaffian_odd S (by simpa using hodd)
    have hdet0 : S.det = 0 := by
      have h1 : S.det = (-S).det := by rw [← Matrix.det_transpose, hS]
      rw [Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow, neg_one_mul] at h1
      have h2 : (2 : ℂ) * S.det = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hdet0, hpf0, zero_pow (by norm_num)]
  · -- Even N: specialize the bordered identity proof at J = I = univ (direct 20-line proof!)
    have heven : Even N := Nat.not_odd_iff_even.mp hodd
    let inL (a : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inl a)
    let inR (b : Fin N) : Fin (N + N) := finSumFinEquiv (Sum.inr b)
    let Lall : Finset (Fin (N + N)) := Finset.univ.image inL
    let Rall : Finset (Fin (N + N)) := Finset.univ.image inR
    have hlt_LR : ∀ a b : Fin N, inL a < inR b := fun a b => by
      simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd]; omega
    let S_full : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
      (Matrix.fromBlocks S S S S).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let M_L : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
      (Matrix.fromBlocks S 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let M_R : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
      (Matrix.fromBlocks 0 0 0 S).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hS_full_skew : S_fullᵀ = -S_full := by
      ext u v
      have hS_skew : ∀ x y : Fin N, S y x = -S x y := fun x y => by
        have := congrFun (congrFun hS x) y
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      simp only [S_full, Matrix.transpose_apply, Matrix.neg_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂] <;> exact hS_skew a b
    have htwo_eq : twoForm M_L + crossForm S = twoForm S_full + (-twoForm M_R) := by
      rw [← neg_one_smul ℂ (twoForm M_R), ← twoForm_neg, ← twoForm_add]
      unfold crossForm
      rw [← twoForm_add]
      congr 1
      ext u v
      simp only [M_L, M_R, S_full, Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply, hS, neg_neg]
      rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
        simp
    have hexp_eq := congrFun (congrArg extExp htwo_eq) Finset.univ
    have hdisj_LR : Disjoint Lall Rall := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxR
      exact (hlt_LR a b).ne hb.symm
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
    have hMR_supp : ∀ k C, extPow (twoForm (-M_R)) k C ≠ 0 → C ⊆ Rall := by
      intro k; induction k with
      | zero =>
        intro C hC; simp only [extPow, extOne] at hC
        by_cases h : C = ∅
        · subst h; exact Finset.empty_subset _
        · exact (hC (ite_eq_right h)).elim
      | succ k ih =>
        intro C hC; simp only [extPow, wedge] at hC
        have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
            extPow (twoForm (-M_R)) k B * twoForm (-M_R) (C \ B) ≠ 0 := by
          by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
        obtain ⟨B, hB, hterm⟩ := hex
        have hB_sub := ih B (fun h => hterm (by simp [h]))
        have hCB_ne : twoForm (-M_R) (C \ B) ≠ 0 := fun h => hterm (by simp [h])
        have hCB_sub : C \ B ⊆ Rall := by
          unfold twoForm at hCB_ne
          have hex2 : ∃ u v, (if u < v ∧ C \ B = {u, v} then (-M_R) u v else 0) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
          obtain ⟨u, v, huv⟩ := hex2
          split_ifs at huv with hcond
          · rcases hcond with ⟨_, hEq⟩
            rw [hEq]
            have hu : u ∈ Rall := by
              rcases hu' : finSumFinEquiv.symm u with a | a
              · exfalso; apply huv; simp only [M_R, Matrix.neg_apply, Matrix.submatrix_apply, hu']
                rcases finSumFinEquiv.symm v with b | b <;> simp
              · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                  by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hu').symm⟩
            have hv : v ∈ Rall := by
              rcases hv' : finSumFinEquiv.symm v with b | b
              · exfalso; apply huv; simp only [M_R, Matrix.neg_apply, Matrix.submatrix_apply, hv']
                rcases finSumFinEquiv.symm u with a | a <;> simp
              · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
                  by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hv').symm⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · exact (huv rfl).elim
        rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
        exact Finset.union_subset hB_sub hCB_sub
    have hcross_bal : ∀ k C, extPow (crossForm S) k C ≠ 0 →
        (C ∩ Lall).card = k ∧ (C ∩ Rall).card = k := by
      intro k; induction k with
      | zero =>
        intro C hC; simp only [extPow, extOne] at hC
        by_cases h : C = ∅
        · subst h; simp
        · exact (hC (ite_eq_right h)).elim
      | succ k ih =>
        intro C hC; simp only [extPow, wedge] at hC
        have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
            extPow (crossForm S) k B * crossForm S (C \ B) ≠ 0 := by
          by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
        obtain ⟨B, hB, hterm⟩ := hex
        obtain ⟨hBL_ih, hBR_ih⟩ := ih B (fun h => hterm (by simp [h]))
        have hCB_ne : crossForm S (C \ B) ≠ 0 := fun h => hterm (by simp [h])
        have hCB_pair : ∃ a b : Fin N, C \ B = {inL a, inR b} := by
          unfold crossForm twoForm at hCB_ne
          have hex2 : ∃ u v : Fin (N + N), (if u < v ∧ C \ B = {u, v} then
              (Matrix.fromBlocks 0 S (-Sᵀ) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm u v
            else 0) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
          obtain ⟨u, v, huv⟩ := hex2
          split_ifs at huv with hcond
          · rcases hcond with ⟨hlt, hEq⟩
            rcases hu : finSumFinEquiv.symm u with a | a <;>
              rcases hv : finSumFinEquiv.symm v with b | b
            · exfalso; apply huv; simp [Matrix.submatrix_apply, hu, hv]
            · exact ⟨a, b, by
                have hu' : u = inL a := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp hu
                have hv' : v = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp hv
                rw [hEq, hu', hv']⟩
            · exfalso
              have hu' : u = inR a := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp hu
              have hv' : v = inL b := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp hv
              exact lt_asymm (hlt_LR b a) (hu' ▸ hv' ▸ hlt)
            · exfalso; apply huv; simp [Matrix.submatrix_apply, hu, hv]
          · exact (huv rfl).elim
        obtain ⟨a, b, hCB_eq⟩ := hCB_pair
        have hBL : ({inL a, inR b} ∩ Lall) = {inL a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdisj_LR hx (Finset.mem_image_of_mem _ (Finset.mem_univ b))).elim
          · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        have hBR : ({inL a, inR b} ∩ Rall) = {inR b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact (Finset.disjoint_left.mp hdisj_LR (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hx).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
        have hC_eq : C = B ∪ {inL a, inR b} := by
          rw [← hCB_eq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
        have hdisj_B : Disjoint B {inL a, inR b} := hCB_eq ▸ Finset.disjoint_sdiff
        constructor
        · rw [hC_eq, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
            (hdisj_B.mono Finset.inter_subset_left Finset.inter_subset_left), hBL,
            Finset.card_singleton, hBL_ih]
        · rw [hC_eq, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
            (hdisj_B.mono Finset.inter_subset_left Finset.inter_subset_left), hBR,
            Finset.card_singleton, hBR_ih]
    have hLHS : extExp (twoForm M_L + crossForm S) Finset.univ =
        ((-1 : ℂ) ^ N.choose 2) * S.det := by
      have hcross0 : crossForm S ∅ = 0 := twoForm_empty _
      rw [extExp_add (twoForm_empty M_L) hcross0 (wedge_comm_of_even (twoForm_isEven M_L) _)]
      unfold wedge
      rw [Finset.sum_eq_single ∅]
      · simp only [shuffleSign_empty_left, one_mul, Finset.sdiff_empty]
        have h0 : extExp (twoForm M_L) ∅ = 1 := pfaffian_empty M_L
        rw [h0, one_mul, extExp_crossForm_univ S]
      · intro B _ hBne
        by_cases h1 : extExp (twoForm M_L) B = 0
        · simp [h1]
        · have hB_sub : B ⊆ Lall := by
            unfold extExp at h1
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
            have hex : ∃ k ∈ Finset.range (N + N + 1),
                ((k.factorial : ℕ) : ℂ)⁻¹ * extPow (twoForm M_L) k B ≠ 0 := by
              by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero hall)
            obtain ⟨k, _, hk⟩ := hex
            exact hML_supp k B (fun h => hk (by simp [h]))
          have h2 : extExp (crossForm S) (Finset.univ \ B) = 0 := by
            unfold extExp
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : extPow (crossForm S) k (Finset.univ \ B) = 0
            · simp [hk]
            · exfalso
              obtain ⟨hL, hR⟩ := hcross_bal k (Finset.univ \ B) hk
              have hR_eq : (Finset.univ \ B) ∩ Rall = Rall := by
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun hx => ⟨fun hxB => Finset.disjoint_left.mp hdisj_LR (hB_sub hxB) hx, hx⟩⟩
              have hL_eq : (Finset.univ \ B) ∩ Lall = Lall \ B := by
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
              have hLcard : Lall.card = N := by
                rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
                  Finset.card_univ, Fintype.card_fin]
              have hRcard : Rall.card = N := by
                rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h)),
                  Finset.card_univ, Fintype.card_fin]
              rw [hR_eq, hRcard] at hR
              rw [hL_eq, Finset.card_sdiff_of_subset hB_sub, hLcard] at hL
              have hBle : B.card ≤ N := (Finset.card_le_card hB_sub).trans_eq hLcard
              have hBpos : 0 < B.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hBne)
              omega
          simp [h2]
      · intro h; exact (h (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
    have hRHS : extExp (twoForm S_full + (-twoForm M_R)) Finset.univ =
        ((-1 : ℂ) ^ (N / 2)) * (pfaffian S Finset.univ) ^ 2 := by
      rw [← neg_one_smul ℂ (twoForm M_R), ← twoForm_neg, extExp_add (twoForm_empty S_full)
        (twoForm_empty (-M_R)) (wedge_comm_of_even (twoForm_isEven S_full) _)]
      unfold wedge
      rw [Finset.sum_eq_single Lall]
      · have hcompl : Finset.univ \ Lall = Rall := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Lall, Rall, Finset.mem_image]
          rcases h : finSumFinEquiv.symm x with a | b
          · have hx : x = inL a := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
            subst hx
            exact ⟨fun hnot => (hnot ⟨a, rfl⟩).elim, fun ⟨b, hb⟩ => ((hlt_LR a b).ne hb.symm).elim⟩
          · have hx : x = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
            subst hx
            exact ⟨fun _ => ⟨b, rfl⟩, fun _ ⟨a, ha⟩ => (hlt_LR a b).ne ha⟩
        rw [hcompl]
        have hshuf1 : shuffleSign Lall Rall = 1 := by
          unfold shuffleSign
          have h0 : ((Lall ×ˢ Rall).filter fun p => p.2 < p.1).card = 0 := by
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
        have hpfL : extExp (twoForm S_full) Lall = pfaffian S Finset.univ := by
          change pfaffian S_full (Finset.univ.image inL) = _
          rw [← pfaffian_submatrix_strictMono S_full hinL_mono Finset.univ]
          congr 1; ext a b
          simp only [S_full, inL, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁]
        have hpfR : extExp (twoForm (-M_R)) Rall = ((-1 : ℂ) ^ (N / 2)) * pfaffian S Finset.univ := by
          change pfaffian (-M_R) Rall = _
          rw [pfaffian_neg]
          have hRcard : Rall.card = N := by
            rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h)),
              Finset.card_univ, Fintype.card_fin]
          rw [hRcard]
          congr 1
          change pfaffian M_R (Finset.univ.image inR) = _
          rw [← pfaffian_submatrix_strictMono M_R hinR_mono Finset.univ]
          congr 1; ext a b
          simp only [M_R, inR, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₂]
        rw [hshuf1, hpfL, hpfR]
        ring
      · intro B _ hBne
        by_cases hsub : Finset.univ \ B ⊆ Rall
        · have hLB : Lall ⊆ B := by
            intro x hxL
            by_contra hxB
            exact Finset.disjoint_left.mp hdisj_LR hxL (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩))
          have hnot_sub : ¬ (B ⊆ Lall) := fun h => hBne (Finset.Subset.antisymm h hLB)
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨x, hxB, hxnotL⟩ := hnot_sub
          rcases hx : finSumFinEquiv.symm x with a | b
          · exact (hxnotL (Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
              by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hx).symm⟩)).elim
          · have hxb : x = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp hx
            subst hxb
            have hdiag0 : S_full (inL b) (inR b) = 0 := by
              simp only [S_full, Matrix.submatrix_apply, inL, inR, Equiv.symm_apply_apply,
                Matrix.fromBlocks_apply₁₂]
              have hss : S b b = -S b b := by
                have := congrFun (congrFun hS b) b
                simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
              linear_combination hss / 2
            have h0 : pfaffian S_full B = 0 := by
              refine pfaffian_eq_zero_of_duplicate_row hS_full_skew (hlt_LR b b) hdiag0 ?_
                (hLB (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hxB
              intro w
              simp only [S_full, Matrix.submatrix_apply, inL, inR, Equiv.symm_apply_apply]
              rcases finSumFinEquiv.symm w with c | c <;> simp
            change shuffleSign B (Finset.univ \ B) * pfaffian S_full B * _ = 0
            rw [h0, mul_zero, zero_mul]
        · have h0 : extExp (twoForm (-M_R)) (Finset.univ \ B) = 0 := by
            unfold extExp
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : extPow (twoForm (-M_R)) k (Finset.univ \ B) = 0
            · simp [hk]
            · exact (hsub (hMR_supp k _ hk)).elim
          simp [h0]
      · intro h; exact (h (Finset.mem_powerset.mpr (Finset.subset_univ _))).elim
    rw [hLHS, hRHS] at hexp_eq
    -- For even N = 2m, N.choose 2 = m * (2m - 1) has same parity as m = N / 2!
    obtain ⟨m, rfl⟩ := heven
    have hsign_eq : ((-1 : ℂ) ^ ((m + m).choose 2)) = (-1 : ℂ) ^ ((m + m) / 2) := by
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      cases m with
      | zero => simp
      | succ k =>
        have hch : (k + 1 + (k + 1)).choose 2 = (k + 1) * (2 * k + 1) := by
          have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
          have hmul : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
            rw [hsub]; ring
          rw [Nat.choose_two_right, hmul, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hch, show (k + 1) * (2 * k + 1) = (k + 1) + 2 * ((k + 1) * k) by ring,
          pow_add, pow_mul]
        norm_num
    rw [hsign_eq] at hexp_eq
    have hne : ((-1 : ℂ) ^ ((m + m) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne hexp_eq

end SecantQuant
