import SecantQuant.PfaffianDuplicate
import SecantQuant.Cross

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-! ## Section 4 bordered determinant-to-Pfaffian identity and Cayley `det = Pf^2` -/

/-- Exact bordered determinant-to-Pfaffian identity (Section 4):
for any skew-symmetric `S : Matrix (Fin N) (Fin N) ℂ` and any subsets `J, I : Finset (Fin N)` of
equal size `r`, there exist unit signs `sgn L` (`‖sgn L‖ = 1`) for `L ⊆ I \ J` such that
`det (S.submatrix (J.orderEmbOfFin hJ) (I.orderEmbOfFin hI)) =
  sum_{L ⊆ I \ J} sgn L * pfaffian S (J ∪ L) * pfaffian S (I \ L)`. -/
theorem bordered_det_pfaffian {N r : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    {J I : Finset (Fin N)} (hJ : J.card = r) (hI : I.card = r) :
    ∃ sgn : Finset (Fin N) → ℂ, (∀ L, ‖sgn L‖ = 1) ∧
      (S.submatrix (J.orderEmbOfFin hJ) (I.orderEmbOfFin hI)).det =
        ∑ L ∈ (I \ J).powerset, sgn L * pfaffian S (J ∪ L) * pfaffian S (I \ L) := by
  let eJ : Fin r ↪o Fin N := J.orderEmbOfFin hJ
  let eI : Fin r ↪o Fin N := I.orderEmbOfFin hI
  let inL (a : Fin r) : Fin (r + r) := finSumFinEquiv (Sum.inl a)
  let inR (b : Fin r) : Fin (r + r) := finSumFinEquiv (Sum.inr b)
  let Lall : Finset (Fin (r + r)) := Finset.univ.image inL
  let Rall : Finset (Fin (r + r)) := Finset.univ.image inR
  have hlt_LR : ∀ a b : Fin r, inL a < inR b := fun a b => by
    simp only [inL, inR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  have hdisj_LR : Disjoint Lall Rall := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxR
    exact (hlt_LR a b).ne hb.symm
  have hunion_LR : Lall ∪ Rall = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Lall, Rall, Finset.mem_image, true_and]
    rcases h : finSumFinEquiv.symm x with a | b
    · left; exact ⟨a, by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm⟩
    · right; exact ⟨b, by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm⟩
  -- Define block matrices on Fin (r + r)
  let S_JJ : Matrix (Fin r) (Fin r) ℂ := S.submatrix eJ eJ
  let S_JI : Matrix (Fin r) (Fin r) ℂ := S.submatrix eJ eI
  let S_II : Matrix (Fin r) (Fin r) ℂ := S.submatrix eI eI
  let S_full : Matrix (Fin (r + r)) (Fin (r + r)) ℂ :=
    (Matrix.fromBlocks S_JJ S_JI (-S_JIᵀ) S_II).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let M_JJ : Matrix (Fin (r + r)) (Fin (r + r)) ℂ :=
    (Matrix.fromBlocks S_JJ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let M_II : Matrix (Fin (r + r)) (Fin (r + r)) ℂ :=
    (Matrix.fromBlocks 0 0 0 S_II).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hS_skew : ∀ x y : Fin N, S y x = -S x y := fun x y => by
    have := congrFun (congrFun hS x) y
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hS_full_skew : S_fullᵀ = -S_full := by
    ext u v
    simp only [S_full, Matrix.transpose_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, neg_neg, S_JJ, S_JI,
        S_II, Matrix.submatrix_apply]
    · exact hS_skew (eJ a) (eJ b)
    · exact hS_skew (eI a) (eI b)
  have htwo_add : twoForm M_JJ + crossForm S_JI = twoForm S_full + (-twoForm M_II) := by
    rw [← neg_one_smul ℂ (twoForm M_II), ← twoForm_neg, ← twoForm_add]
    unfold crossForm
    rw [← twoForm_add]
    congr 1
    ext u v
    simp only [M_JJ, M_II, S_full, Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
      simp
  -- Support lemmas for extExp of M_JJ, -M_II, and crossForm S_JI
  have hM_JJ_supp : ∀ k C, extPow (twoForm M_JJ) k C ≠ 0 → C ⊆ Lall := by
    intro k
    induction k with
    | zero =>
      intro C hC; simp only [extPow, extOne] at hC
      by_cases h : C = ∅
      · subst h; exact Finset.empty_subset _
      · exact (hC (ite_eq_right h)).elim
    | succ k ih =>
      intro C hC
      simp only [extPow, wedge] at hC
      have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
          extPow (twoForm M_JJ) k B * twoForm M_JJ (C \ B) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hC (Finset.sum_eq_zero hall)
      obtain ⟨B, hB, hterm⟩ := hex
      have hB_ne : extPow (twoForm M_JJ) k B ≠ 0 := fun h => hterm (by simp [h])
      have hCB_ne : twoForm M_JJ (C \ B) ≠ 0 := fun h => hterm (by simp [h])
      have hB_sub : B ⊆ Lall := ih B hB_ne
      have hCB_sub : C \ B ⊆ Lall := by
        unfold twoForm at hCB_ne
        have hex2 : ∃ u : Fin (r + r), ∃ v : Fin (r + r),
            (if u < v ∧ C \ B = {u, v} then M_JJ u v else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
        obtain ⟨u, v, huv⟩ := hex2
        split_ifs at huv with hcond
        · rcases hcond with ⟨_, hEq⟩
          rw [hEq]
          have huL : u ∈ Lall := by
            rcases hu : finSumFinEquiv.symm u with a | a
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hu).symm⟩
            · exfalso; apply huv
              simp only [M_JJ, Matrix.submatrix_apply, hu]
              rcases finSumFinEquiv.symm v with b | b <;> simp
          have hvL : v ∈ Lall := by
            rcases hv : finSumFinEquiv.symm v with b | b
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
                by simpa [inL] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hv).symm⟩
            · exfalso; apply huv
              simp only [M_JJ, Matrix.submatrix_apply, hv]
              rcases finSumFinEquiv.symm u with a | a <;> simp
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact (huv rfl).elim
      rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
      exact Finset.union_subset hB_sub hCB_sub
  have hM_II_supp : ∀ k C, extPow (twoForm (-M_II)) k C ≠ 0 → C ⊆ Rall := by
    intro k
    induction k with
    | zero =>
      intro C hC; simp only [extPow, extOne] at hC
      by_cases h : C = ∅
      · subst h; exact Finset.empty_subset _
      · exact (hC (ite_eq_right h)).elim
    | succ k ih =>
      intro C hC
      simp only [extPow, wedge] at hC
      have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
          extPow (twoForm (-M_II)) k B * twoForm (-M_II) (C \ B) ≠ 0 := by
        by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
      obtain ⟨B, hB, hterm⟩ := hex
      have hB_ne : extPow (twoForm (-M_II)) k B ≠ 0 := fun h => hterm (by simp [h])
      have hCB_ne : twoForm (-M_II) (C \ B) ≠ 0 := fun h => hterm (by simp [h])
      have hB_sub : B ⊆ Rall := ih B hB_ne
      have hCB_sub : C \ B ⊆ Rall := by
        unfold twoForm at hCB_ne
        have hex2 : ∃ u : Fin (r + r), ∃ v : Fin (r + r),
            (if u < v ∧ C \ B = {u, v} then (-M_II) u v else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hCB_ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hall u v)
        obtain ⟨u, v, huv⟩ := hex2
        split_ifs at huv with hcond
        · rcases hcond with ⟨_, hEq⟩
          rw [hEq]
          have huR : u ∈ Rall := by
            rcases hu : finSumFinEquiv.symm u with a | a
            · exfalso; apply huv
              simp only [M_II, Matrix.neg_apply, Matrix.submatrix_apply, hu]
              rcases finSumFinEquiv.symm v with b | b <;> simp
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hu).symm⟩
          have hvR : v ∈ Rall := by
            rcases hv : finSumFinEquiv.symm v with b | b
            · exfalso; apply huv
              simp only [M_II, Matrix.neg_apply, Matrix.submatrix_apply, hv]
              rcases finSumFinEquiv.symm u with a | a <;> simp
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
                by simpa [inR] using ((Equiv.symm_apply_eq finSumFinEquiv).mp hv).symm⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact (huv rfl).elim
      rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)]
      exact Finset.union_subset hB_sub hCB_sub
  have hcross_bal : ∀ k C, extPow (crossForm S_JI) k C ≠ 0 →
      (C ∩ Lall).card = k ∧ (C ∩ Rall).card = k := by
    intro k
    induction k with
    | zero =>
      intro C hC; simp only [extPow, extOne] at hC
      by_cases h : C = ∅
      · subst h; simp
      · exact (hC (ite_eq_right h)).elim
    | succ k ih =>
      intro C hC
      simp only [extPow, wedge] at hC
      have hex : ∃ B ∈ C.powerset, shuffleSign B (C \ B) *
          extPow (crossForm S_JI) k B * crossForm S_JI (C \ B) ≠ 0 := by
        by_contra hall; push Not at hall; exact hC (Finset.sum_eq_zero hall)
      obtain ⟨B, hB, hterm⟩ := hex
      have hB_ne : extPow (crossForm S_JI) k B ≠ 0 := fun h => hterm (by simp [h])
      have hCB_ne : crossForm S_JI (C \ B) ≠ 0 := fun h => hterm (by simp [h])
      obtain ⟨hBL_ih, hBR_ih⟩ := ih B hB_ne
      have hCB_pair : ∃ a b : Fin r, C \ B = {inL a, inR b} := by
        unfold crossForm twoForm at hCB_ne
        have hex2 : ∃ u v : Fin (r + r), (if u < v ∧ C \ B = {u, v} then
            (Matrix.fromBlocks 0 S_JI (-S_JIᵀ) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm u v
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
  -- Take extExp of both sides of htwo_add at Finset.univ
  have hexp_eq := congrFun (congrArg extExp htwo_add) Finset.univ
  have hLHS_exp : extExp (twoForm M_JJ + crossForm S_JI) Finset.univ =
      ((-1 : ℂ) ^ r.choose 2) * S_JI.det := by
    have hcross0 : crossForm S_JI ∅ = 0 := twoForm_empty _
    rw [extExp_add (twoForm_empty M_JJ) hcross0 (wedge_comm_of_even (twoForm_isEven M_JJ) _)]
    unfold wedge
    rw [Finset.sum_eq_single ∅]
    · simp only [shuffleSign_empty_left, one_mul, Finset.sdiff_empty]
      have h0 : extExp (twoForm M_JJ) ∅ = 1 := pfaffian_empty M_JJ
      rw [h0, one_mul, extExp_crossForm_univ S_JI]
    · intro B _ hBne
      by_cases h1 : extExp (twoForm M_JJ) B = 0
      · simp [h1]
      · have hB_sub : B ⊆ Lall := by
          unfold extExp at h1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hex : ∃ k ∈ Finset.range (r + r + 1),
              ((k.factorial : ℕ) : ℂ)⁻¹ * extPow (twoForm M_JJ) k B ≠ 0 := by
            by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero hall)
          obtain ⟨k, _, hk⟩ := hex
          exact hM_JJ_supp k B (fun h => hk (by simp [h]))
        have h2 : extExp (crossForm S_JI) (Finset.univ \ B) = 0 := by
          unfold extExp
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : extPow (crossForm S_JI) k (Finset.univ \ B) = 0
          · simp [hk]
          · exfalso
            obtain ⟨hL, hR⟩ := hcross_bal k (Finset.univ \ B) hk
            have hR_eq : (Finset.univ \ B) ∩ Rall = Rall := by
              ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun hx => ⟨fun hxB => Finset.disjoint_left.mp hdisj_LR (hB_sub hxB) hx, hx⟩⟩
            have hL_eq : (Finset.univ \ B) ∩ Lall = Lall \ B := by
              ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              tauto
            have hLcard : Lall.card = r := by
              rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
                Finset.card_univ, Fintype.card_fin]
            have hRcard : Rall.card = r := by
              rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h)),
                Finset.card_univ, Fintype.card_fin]
            rw [hR_eq, hRcard] at hR
            rw [hL_eq, Finset.card_sdiff_of_subset hB_sub, hLcard] at hL
            have hBle : B.card ≤ r := (Finset.card_le_card hB_sub).trans_eq hLcard
            have hBpos : 0 < B.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hBne)
            omega
        simp [h2]
    · intro h; exact (h (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
  have hRHS_exp : extExp (twoForm S_full + (-twoForm M_II)) Finset.univ =
      ∑ K ∈ (Finset.univ : Finset (Fin r)).powerset,
        shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
          (pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) *
            (((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI))) := by
    rw [← neg_one_smul ℂ (twoForm M_II), ← twoForm_neg, extExp_add (twoForm_empty S_full)
      (twoForm_empty (-M_II)) (wedge_comm_of_even (twoForm_isEven S_full) _)]
    unfold wedge
    -- Restrict sum over B ⊆ univ to B whose complement C = univ \ B lies in Rall
    have hrestrict : ∑ B ∈ (Finset.univ : Finset (Fin (r + r))).powerset,
        shuffleSign B (Finset.univ \ B) *
          extExp (twoForm S_full) B * extExp (twoForm (-M_II)) (Finset.univ \ B) =
        ∑ B ∈ (Finset.univ : Finset (Fin (r + r))).powerset.filter (fun B => Finset.univ \ B ⊆ Rall),
        shuffleSign B (Finset.univ \ B) *
          extExp (twoForm S_full) B * extExp (twoForm (-M_II)) (Finset.univ \ B) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun B _ hnot => ?_
      have hnsub : ¬ (Finset.univ \ B ⊆ Rall) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)
      have h0 : extExp (twoForm (-M_II)) (Finset.univ \ B) = 0 := by
        unfold extExp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : extPow (twoForm (-M_II)) k (Finset.univ \ B) = 0
        · simp [hk]
        · exact (hnsub (hM_II_supp k _ hk)).elim
      simp [h0]
    rw [hrestrict]
    symm
    refine Finset.sum_bij (fun K _ => Lall ∪ (Finset.univ \ K).image inR) ?_ ?_ ?_ ?_
    · intro K _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx
      have hnot : x ∉ Lall ∪ (Finset.univ \ K).image inR := (Finset.mem_sdiff.mp hx).2
      have hx_or : x ∈ Lall ∪ Rall := hunion_LR ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx_or with hxL | hxR
      · exact (hnot (Finset.mem_union_left _ hxL)).elim
      · exact hxR
    · intro K₁ _ K₂ _ hEq
      ext b
      have hiff : inR b ∈ Lall ∪ (Finset.univ \ K₁).image inR ↔
          inR b ∈ Lall ∪ (Finset.univ \ K₂).image inR := by rw [hEq]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
      have hnotL : inR b ∉ Lall := fun h =>
        Finset.disjoint_left.mp hdisj_LR h (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      have hinjR : Function.Injective inR := fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)
      simp only [hnotL, false_or, hinjR.eq_iff, exists_eq_right] at hiff
      tauto
    · intro B hB
      have hsubR : Finset.univ \ B ⊆ Rall := (Finset.mem_filter.mp hB).2
      let K : Finset (Fin r) := Finset.univ.filter fun b => inR b ∈ Finset.univ \ B
      refine ⟨K, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        K, Finset.mem_filter]
      rcases h : finSumFinEquiv.symm x with a | b
      · have hx : x = inL a := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hx
        have hxL : inL a ∈ Lall := Finset.mem_image_of_mem _ (Finset.mem_univ a)
        have hxB : inL a ∈ B := by
          by_contra hnot
          have hmem : inL a ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          exact Finset.disjoint_left.mp hdisj_LR hxL (hsubR hmem)
        simp [hxL, hxB]
      · have hx : x = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hx
        have hnotL : inR b ∉ Lall := fun hL =>
          Finset.disjoint_left.mp hdisj_LR hL (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        have hinjR : Function.Injective inR := fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)
        simp only [hnotL, false_or, hinjR.eq_iff, exists_eq_right, not_not]
    · intro K _
      have hcompl : Finset.univ \ (Lall ∪ (Finset.univ \ K).image inR) = K.image inR := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        rcases h : finSumFinEquiv.symm x with a | b
        · have hx : x = inL a := by simpa [inL] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
          subst hx
          have hxL : inL a ∈ Lall := Finset.mem_image_of_mem _ (Finset.mem_univ a)
          have hnotR : ¬ ∃ b ∈ K, inR b = inL a := fun ⟨b, _, hb⟩ => (hlt_LR a b).ne hb.symm
          simp [hxL, hnotR]
        · have hx : x = inR b := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
          subst hx
          have hnotL : inR b ∉ Lall := fun hL =>
            Finset.disjoint_left.mp hdisj_LR hL (Finset.mem_image_of_mem _ (Finset.mem_univ b))
          have hinjR : Function.Injective inR := fun x y h => Sum.inr.inj (finSumFinEquiv.injective h)
          simp only [hnotL, false_or, hinjR.eq_iff, exists_eq_right, not_not]
      rw [hcompl]
      have hpf_II : extExp (twoForm (-M_II)) (K.image inR) =
          ((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI) := by
        change pfaffian (-M_II) (K.image inR) = _
        rw [pfaffian_neg]
        have hcardK : (K.image inR).card = K.card :=
          Finset.card_image_of_injective K (fun x y h => Sum.inr.inj (finSumFinEquiv.injective h))
        rw [hcardK]
        congr 1
        have hinR_mono : StrictMono inR := fun a b hab => by
          simp only [inR, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]; exact Nat.add_lt_add_left hab r
        have hsub : M_II.submatrix inR inR = S_II := by
          ext a b
          simp only [M_II, inR, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₂]
        rw [← pfaffian_submatrix_strictMono M_II hinR_mono K, hsub]
        exact pfaffian_submatrix_strictMono S eI.strictMono K
      rw [hpf_II]
      change _ = shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
        pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) *
        (((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI))
      ring
  -- Now relate each surviving K (via L := (univ \ K).image eI) to L ⊆ I \ J!
  -- First, for any K where (univ \ K).image eI intersects J, pfaffian S_full (...) = 0 by duplicate row!
  have hdup_zero : ∀ K : Finset (Fin r), ¬ Disjoint J ((Finset.univ \ K).image eI) →
      pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) = 0 := by
    intro K hndisj
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨x, hxJ, hxL⟩ := hndisj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxL
    have hmem_range : eI b ∈ Set.range eJ := by rw [Finset.range_orderEmbOfFin]; exact hxJ
    obtain ⟨a, ha⟩ := hmem_range
    have hdiag0 : S_full (inL a) (inR b) = 0 := by
      simp only [S_full, Matrix.submatrix_apply, inL, inR, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, S_JI, ha]
      have hss := hS_skew (eI b) (eI b)
      linear_combination hss / 2
    refine pfaffian_eq_zero_of_duplicate_row hS_full_skew (hlt_LR a b) hdiag0 ?_
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    intro w
    simp only [S_full, Matrix.submatrix_apply, inL, inR, Equiv.symm_apply_apply]
    rcases finSumFinEquiv.symm w with c | c
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        Matrix.transpose_apply, S_JJ, S_JI, Matrix.submatrix_apply, ha]
      rw [hS_skew (eJ c) (eI b)]
    · simp [S_JI, S_II, Matrix.submatrix_apply, ha]
  -- For every K with Disjoint J ((univ \ K).image eI), compute pfaffian S_full as unit sign * pfaffian S (J ∪ L)
  have hdisj_sign : ∀ K : Finset (Fin r), Disjoint J ((Finset.univ \ K).image eI) →
      ∃ u : ℂ, ‖u‖ = 1 ∧
        pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) =
          u * pfaffian S (J ∪ (Finset.univ \ K).image eI) := by
    intro K hdisj
    set Lidx : Finset (Fin r) := Finset.univ \ K
    set B : Finset (Fin (r + r)) := Lall ∪ Lidx.image inR
    let eB : Fin B.card ↪o Fin (r + r) := B.orderEmbOfFin rfl
    let proj : Fin (r + r) → Fin N := fun z =>
      match finSumFinEquiv.symm z with
      | Sum.inl a => eJ a
      | Sum.inr b => eI b
    have hSfull_eq : S_full = S.submatrix proj proj := by
      ext u v
      simp only [S_full, proj, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm u with a | a <;> rcases finSumFinEquiv.symm v with b | b <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, S_JJ, S_JI, S_II,
          Matrix.submatrix_apply]
      rw [hS_skew (eI a) (eJ b), neg_neg]
    have hproj_inj : Function.Injective (proj ∘ eB) := by
      intro i₁ i₂ heq
      have h1 : eB i₁ ∈ B := by
        have := Set.mem_range_self (f := eB) i₁; rwa [Finset.range_orderEmbOfFin] at this
      have h2 : eB i₂ ∈ B := by
        have := Set.mem_range_self (f := eB) i₂; rwa [Finset.range_orderEmbOfFin] at this
      apply eB.injective
      rcases hu1 : finSumFinEquiv.symm (eB i₁) with a₁ | b₁ <;>
        rcases hu2 : finSumFinEquiv.symm (eB i₂) with a₂ | b₂
      · simp only [Function.comp_apply, proj, hu1, hu2] at heq
        have ha : a₁ = a₂ := eJ.injective heq
        exact finSumFinEquiv.symm.injective (hu1.trans (by rw [ha, ← hu2]))
      · exfalso
        simp only [Function.comp_apply, proj, hu1, hu2] at heq
        have hx1 : eJ a₁ ∈ J := by
          have := Set.mem_range_self (f := eJ) a₁; rwa [Finset.range_orderEmbOfFin] at this
        have hx2 : eI b₂ ∈ Lidx.image eI := by
          have h2' : inR b₂ ∈ B := by
            have : eB i₂ = inR b₂ := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp hu2
            rwa [← this]
          rcases Finset.mem_union.mp h2' with hL | hR
          · exact (Finset.disjoint_left.mp hdisj_LR hL (Finset.mem_image_of_mem _ (Finset.mem_univ b₂))).elim
          · obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hR
            have : b' = b₂ := Sum.inr.inj (finSumFinEquiv.injective hb'eq)
            subst this; exact Finset.mem_image_of_mem _ hb'
        exact Finset.disjoint_left.mp hdisj hx1 (heq ▸ hx2)
      · exfalso
        simp only [Function.comp_apply, proj, hu1, hu2] at heq
        have hx2 : eJ a₂ ∈ J := by
          have := Set.mem_range_self (f := eJ) a₂; rwa [Finset.range_orderEmbOfFin] at this
        have hx1 : eI b₁ ∈ Lidx.image eI := by
          have h1' : inR b₁ ∈ B := by
            have : eB i₁ = inR b₁ := by simpa [inR] using (Equiv.symm_apply_eq finSumFinEquiv).mp hu1
            rwa [← this]
          rcases Finset.mem_union.mp h1' with hL | hR
          · exact (Finset.disjoint_left.mp hdisj_LR hL (Finset.mem_image_of_mem _ (Finset.mem_univ b₁))).elim
          · obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hR
            have : b' = b₁ := Sum.inr.inj (finSumFinEquiv.injective hb'eq)
            subst this; exact Finset.mem_image_of_mem _ hb'
        exact Finset.disjoint_left.mp hdisj hx2 (heq.symm ▸ hx1)
      · simp only [Function.comp_apply, proj, hu1, hu2] at heq
        have hb : b₁ = b₂ := eI.injective heq
        exact finSumFinEquiv.symm.injective (hu1.trans (by rw [hb, ← hu2]))
    have himg_proj : Finset.univ.image (proj ∘ eB) = J ∪ Lidx.image eI := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : eB i ∈ B := by
          have := Set.mem_range_self (f := eB) i; rwa [Finset.range_orderEmbOfFin] at this
        rcases Finset.mem_union.mp hi with hL | hR
        · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hL
          left
          rw [← ha]
          simp only [proj, inL, Equiv.symm_apply_apply]
          have := Set.mem_range_self (f := eJ) a; rwa [Finset.range_orderEmbOfFin] at this
        · obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp hR
          right
          rw [← hb_eq]
          simp only [proj, inR, Equiv.symm_apply_apply]
          exact ⟨b, hb, rfl⟩
      · rintro (hxJ | hxL)
        · have : x ∈ Set.range eJ := by rw [Finset.range_orderEmbOfFin]; exact hxJ
          obtain ⟨a, rfl⟩ := this
          have hm : inL a ∈ Set.range eB := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
          obtain ⟨i, hi⟩ := hm
          exact ⟨i, by rw [hi]; simp only [proj, inL, Equiv.symm_apply_apply]⟩
        · obtain ⟨b, hb, rfl⟩ := hxL
          have hm : inR b ∈ Set.range eB := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
          obtain ⟨i, hi⟩ := hm
          exact ⟨i, by rw [hi]; simp only [proj, inR, Equiv.symm_apply_apply]⟩
    obtain ⟨u, hu_norm, hu_eq⟩ := pfaffian_submatrix_inj hS (proj ∘ eB) hproj_inj
    refine ⟨u, hu_norm, ?_⟩
    have hpf_B : pfaffian S_full B = pfaffian (S.submatrix (proj ∘ eB) (proj ∘ eB)) Finset.univ := by
      have himg_eB : Finset.univ.image (eB : Fin B.card → Fin (r + r)) = B := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        change z ∈ Set.range eB ↔ z ∈ B; rw [Finset.range_orderEmbOfFin]; rfl
      have h1 := pfaffian_submatrix_strictMono S_full eB.strictMono Finset.univ
      rw [himg_eB] at h1
      rw [← h1]
      congr 1
      ext i j; simp [hSfull_eq, Matrix.submatrix_apply]
    rw [hpf_B, hu_eq, himg_proj]
  -- Assemble the sign function sgn L on L ∈ (I \ J).powerset
  have hI_img : Finset.univ.image (eI : Fin r → Fin N) = I := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change x ∈ Set.range eI ↔ x ∈ I; rw [Finset.range_orderEmbOfFin]; rfl
  let Kof (L : Finset (Fin N)) : Finset (Fin r) := Finset.univ.filter fun b => eI b ∉ L
  let rawSign (K : Finset (Fin r)) : ℂ :=
    if h : Disjoint J ((Finset.univ \ K).image eI) then
      ((-1 : ℂ) ^ r.choose 2) *
        shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
        ((-1 : ℂ) ^ (K.card / 2)) * (hdisj_sign K h).choose
    else 1
  refine ⟨fun L => rawSign (Kof L), ?_, ?_⟩
  · intro L
    dsimp only
    unfold rawSign
    split_ifs with h
    · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        shuffleSign, (hdisj_sign _ h).choose_spec.1]
    · simp
  · -- Multiply hexp_eq by (-1)^(r.choose 2) and match surviving terms K <-> L ∈ (I \ J).powerset
    rw [hLHS_exp, hRHS_exp] at hexp_eq
    have hdet_eq : S_JI.det = ((-1 : ℂ) ^ r.choose 2) *
        ∑ K ∈ (Finset.univ : Finset (Fin r)).powerset,
          shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
            (pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) *
              (((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI))) := by
      have hsq : ((-1 : ℂ) ^ r.choose 2) * ((-1 : ℂ) ^ r.choose 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        S_JI.det = ((-1 : ℂ) ^ r.choose 2) * (((-1 : ℂ) ^ r.choose 2) * S_JI.det) := by
          rw [← mul_assoc, hsq, one_mul]
        _ = _ := by rw [hexp_eq]
    rw [hdet_eq, Finset.mul_sum]
    -- Restrict sum over K to those with Disjoint J ((univ \ K).image eI)
    have hfilt : ∑ K ∈ (Finset.univ : Finset (Fin r)).powerset,
        ((-1 : ℂ) ^ r.choose 2) *
          (shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
            (pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) *
              (((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI)))) =
        ∑ K ∈ (Finset.univ : Finset (Fin r)).powerset.filter
          (fun K => Disjoint J ((Finset.univ \ K).image eI)),
        ((-1 : ℂ) ^ r.choose 2) *
          (shuffleSign (Lall ∪ (Finset.univ \ K).image inR) (K.image inR) *
            (pfaffian S_full (Lall ∪ (Finset.univ \ K).image inR) *
              (((-1 : ℂ) ^ (K.card / 2)) * pfaffian S (K.image eI)))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun K hK hnot => ?_
      have hnd : ¬ Disjoint J ((Finset.univ \ K).image eI) := fun hd =>
        hnot (Finset.mem_filter.mpr ⟨hK, hd⟩)
      rw [hdup_zero K hnd]; ring
    rw [hfilt]
    refine Finset.sum_bij (fun K _ => (Finset.univ \ K).image eI) ?_ ?_ ?_ ?_
    · intro K hK
      have hd := (Finset.mem_filter.mp hK).2
      refine Finset.mem_powerset.mpr ?_
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨?_, fun hxJ => Finset.disjoint_left.mp hd hxJ hx⟩
      have := Set.mem_range_self (f := eI) b; rwa [Finset.range_orderEmbOfFin] at this
    · intro K₁ _ K₂ _ hEq
      have hdiff : Finset.univ \ K₁ = Finset.univ \ K₂ := Finset.image_injective eI.injective hEq
      ext b
      have hiff : b ∈ Finset.univ \ K₁ ↔ b ∈ Finset.univ \ K₂ := by rw [hdiff]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
      tauto
    · intro L hL
      have hLsub : L ⊆ I \ J := Finset.mem_powerset.mp hL
      have hKof_diff : (Finset.univ \ Kof L).image eI = L := by
        ext x
        simp only [Kof, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_filter, not_not]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hx
          have hxI : x ∈ I := (Finset.mem_sdiff.mp (hLsub hx)).1
          have : x ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hxI
          obtain ⟨b, rfl⟩ := this
          exact ⟨b, hx, rfl⟩
      have hdisj : Disjoint J L := by
        rw [Finset.disjoint_left]; intro x hxJ hxL
        exact (Finset.mem_sdiff.mp (hLsub hxL)).2 hxJ
      exact ⟨Kof L, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hKof_diff.symm ▸ hdisj⟩, hKof_diff⟩
    · intro K hK
      have hd := (Finset.mem_filter.mp hK).2
      have hKof : Kof ((Finset.univ \ K).image eI) = K := by
        ext b
        simp only [Kof, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_sdiff, eI.injective.eq_iff, exists_eq_right, not_not]
      have hI_sdiff : I \ (Finset.univ \ K).image eI = K.image eI := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxI, hnot⟩
          have : x ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hxI
          obtain ⟨b, rfl⟩ := this
          refine ⟨b, ?_, rfl⟩
          by_contra hbK
          exact hnot ⟨b, hbK, rfl⟩
        · rintro ⟨b, hbK, rfl⟩
          refine ⟨?_, fun ⟨b', hb', hEq⟩ => hb' (eI.injective hEq ▸ hbK)⟩
          have := Set.mem_range_self (f := eI) b; rwa [Finset.range_orderEmbOfFin] at this
      dsimp only
      rw [hKof, hI_sdiff]
      simp only [rawSign, dite_eq_left hd]
      conv_lhs => rw [(hdisj_sign K hd).choose_spec.2]
      ring

end SecantQuant
