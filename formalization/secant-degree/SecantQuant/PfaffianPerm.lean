import SecantQuant.Inversions
import SecantQuant.PfaffianEmbedding

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-! ## Permutation equivariance of the exterior algebra and Pfaffian -/

/-- Inversion sign of a permutation `σ` restricted to a subset `C ⊆ Fin N`. -/
def permSignSet {N : ℕ} (σ : Equiv.Perm (Fin N)) (C : Finset (Fin N)) : ℂ :=
  (-1 : ℂ) ^ ((C ×ˢ C).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

lemma permSignSet_empty {N : ℕ} (σ : Equiv.Perm (Fin N)) : permSignSet σ ∅ = 1 := by
  simp [permSignSet]

lemma permSignSet_union {N : ℕ} (σ : Equiv.Perm (Fin N)) {A B : Finset (Fin N)}
    (hAB : Disjoint A B) :
    permSignSet σ (A ∪ B) * shuffleSign (A.image σ) (B.image σ) =
      shuffleSign A B * permSignSet σ A * permSignSet σ B := by
  have hne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
    (Finset.disjoint_left.mp hAB ha) (h ▸ hb)
  -- Express shuffleSign (A.image σ) (B.image σ) as count over A ×ˢ B
  have hshuf_img : ((A.image σ ×ˢ B.image σ).filter fun p => p.2 < p.1).card =
      ((A ×ˢ B).filter fun p => σ p.2 < σ p.1).card := by
    refine Finset.card_bij (fun p _ => (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_
    · intro p hp
      have h := Finset.mem_filter.mp hp
      have hpr := Finset.mem_product.mp h.1
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hpr.1
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hpr.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩
      · exact ⟨by simpa [← hae] using ha, by simpa [← hbe] using hb⟩
      · simpa using h.2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.symm.injective (congrArg Prod.fst h)) (σ.symm.injective (congrArg Prod.snd h))
    · intro ⟨a, b⟩ hab
      have h := Finset.mem_filter.mp hab
      have hpr := Finset.mem_product.mp h.1
      exact ⟨(σ a, σ b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hpr.1, Finset.mem_image_of_mem _ hpr.2⟩, h.2⟩,
        by simp⟩
  -- Partition inversions of σ on (A ∪ B) ×ˢ (A ∪ B) into 4 disjoint blocks: AA, BB, AB, BA
  let inv (S : Finset (Fin N × Fin N)) := S.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
  have hpart_prod : (A ∪ B) ×ˢ (A ∪ B) = ((A ×ˢ A) ∪ (B ×ˢ B)) ∪ ((A ×ˢ B) ∪ (B ×ˢ A)) := by
    ext ⟨x, y⟩; simp only [Finset.mem_product, Finset.mem_union]; tauto
  have hd1 : Disjoint (A ×ˢ A) (B ×ˢ B) := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hd2 : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hd3 : Disjoint ((A ×ˢ A) ∪ (B ×ˢ B)) ((A ×ˢ B) ∪ (B ×ˢ A)) := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product] at h1 h2
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact Finset.disjoint_left.mp hAB hy hy'
    · exact Finset.disjoint_left.mp hAB hx hx'
    · exact Finset.disjoint_left.mp hAB hx' hx
    · exact Finset.disjoint_left.mp hAB hy' hy
  have hinv_union : (inv ((A ∪ B) ×ˢ (A ∪ B))).card =
      (inv (A ×ˢ A)).card + (inv (B ×ˢ B)).card + (inv (A ×ˢ B)).card + (inv (B ×ˢ A)).card := by
    unfold inv
    rw [hpart_prod, filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd3),
      filter_union, filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
    omega
  -- Compare inv(A×B) + inv(B×A) with S1 := {(a,b) ∈ A×B : b < a} and S2 := {(a,b) ∈ A×B : σ b < σ a}
  let S1 : Finset (Fin N × Fin N) := (A ×ˢ B).filter fun p => p.2 < p.1
  let S2 : Finset (Fin N × Fin N) := (A ×ˢ B).filter fun p => σ p.2 < σ p.1
  have hBA_eq : (inv (B ×ˢ A)).card = (S1 \ S2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨b, a⟩ hba
      have h := Finset.mem_filter.mp hba
      have hpr := Finset.mem_product.mp h.1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpr.2, hpr.1⟩, h.2.1⟩, ?_⟩
      intro hmem
      exact lt_asymm h.2.2 (Finset.mem_filter.mp hmem).2
    · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨a, b⟩ hab
      have hs := Finset.mem_sdiff.mp hab
      have h1 := Finset.mem_filter.mp hs.1
      have hpr := Finset.mem_product.mp h1.1
      have hσlt : σ a < σ b := by
        rcases lt_trichotomy (σ a) (σ b) with h | h | h
        · exact h
        · exact (hne a hpr.1 b hpr.2 (σ.injective h)).elim
        · exact (hs.2 (Finset.mem_filter.mpr ⟨h1.1, h⟩)).elim
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpr.2, hpr.1⟩, h1.2, hσlt⟩, rfl⟩
  have hAB_eq : (inv (A ×ˢ B)).card = (S2 \ S1).card := by
    congr 1
    ext ⟨a, b⟩
    simp only [inv, S1, S2, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hσ⟩
      exact ⟨⟨⟨ha, hb⟩, hσ⟩, fun h => lt_asymm hlt h.2⟩
    · rintro ⟨⟨⟨ha, hb⟩, hσ⟩, hnot⟩
      have hlt : a < b := by
        rcases lt_trichotomy a b with h | h | h
        · exact h
        · exact (hne a ha b hb h).elim
        · exact (hnot ⟨⟨ha, hb⟩, h⟩).elim
      exact ⟨⟨ha, hb⟩, hlt, hσ⟩
  -- Parity identity: |S1| + |S2| = |S1 \ S2| + |S2 \ S1| + 2 * |S1 ∩ S2|
  have hparity : S1.card + S2.card = (S1 \ S2).card + (S2 \ S1).card + 2 * (S1 ∩ S2).card := by
    have h1 := Finset.card_sdiff_add_card_inter S1 S2
    have h2 := Finset.card_sdiff_add_card_inter S2 S1
    rw [Finset.inter_comm] at h2
    omega
  unfold permSignSet shuffleSign
  rw [hshuf_img, hinv_union, hAB_eq, hBA_eq]
  change ((-1 : ℂ) ^ ((inv (A ×ˢ A)).card + (inv (B ×ˢ B)).card + (S2 \ S1).card + (S1 \ S2).card)) *
      ((-1 : ℂ) ^ S2.card) =
    ((-1 : ℂ) ^ S1.card) * ((-1 : ℂ) ^ (inv (A ×ˢ A)).card) * ((-1 : ℂ) ^ (inv (B ×ˢ B)).card)
  have hneg_parity : ((-1 : ℂ) ^ ((S2 \ S1).card + (S1 \ S2).card)) * ((-1 : ℂ) ^ S2.card) =
      (-1 : ℂ) ^ S1.card := by
    have hpow2 : (-1 : ℂ) ^ (2 * (S1 ∩ S2).card) = 1 := by rw [pow_mul]; norm_num
    have hpow2S2 : (-1 : ℂ) ^ (2 * S2.card) = 1 := by rw [pow_mul]; norm_num
    calc
      ((-1 : ℂ) ^ ((S2 \ S1).card + (S1 \ S2).card)) * ((-1 : ℂ) ^ S2.card)
          = ((-1 : ℂ) ^ ((S2 \ S1).card + (S1 \ S2).card)) * ((-1 : ℂ) ^ (2 * (S1 ∩ S2).card)) *
              ((-1 : ℂ) ^ S2.card) := by rw [hpow2, mul_one]
      _ = (-1 : ℂ) ^ ((S1 \ S2).card + (S2 \ S1).card + 2 * (S1 ∩ S2).card + S2.card) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
      _ = (-1 : ℂ) ^ (S1.card + 2 * S2.card) := by rw [← hparity]; congr 1; omega
      _ = (-1 : ℂ) ^ S1.card := by rw [pow_add, hpow2S2, mul_one]
  calc
    ((-1 : ℂ) ^ ((inv (A ×ˢ A)).card + (inv (B ×ˢ B)).card + (S2 \ S1).card + (S1 \ S2).card)) *
        ((-1 : ℂ) ^ S2.card)
        = ((-1 : ℂ) ^ (inv (A ×ˢ A)).card) * ((-1 : ℂ) ^ (inv (B ×ˢ B)).card) *
            (((-1 : ℂ) ^ ((S2 \ S1).card + (S1 \ S2).card)) * ((-1 : ℂ) ^ S2.card)) := by
          rw [show (inv (A ×ˢ A)).card + (inv (B ×ˢ B)).card + (S2 \ S1).card + (S1 \ S2).card =
            (inv (A ×ˢ A)).card + (inv (B ×ˢ B)).card + ((S2 \ S1).card + (S1 \ S2).card) by omega,
            pow_add, pow_add]; ring
    _ = ((-1 : ℂ) ^ S1.card) * ((-1 : ℂ) ^ (inv (A ×ˢ A)).card) * ((-1 : ℂ) ^ (inv (B ×ˢ B)).card) := by
          rw [hneg_parity]; ring

/-- Algebra automorphism of `ExtAlg N` induced by pulling back along a permutation `σ`. -/
def mapPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : ExtAlg N) : ExtAlg N :=
  fun C => permSignSet σ C * x (C.image σ)

lemma mapPerm_one {N : ℕ} (σ : Equiv.Perm (Fin N)) : mapPerm σ extOne = extOne := by
  funext C
  unfold mapPerm extOne
  by_cases hC : C = ∅
  · subst hC; simp [permSignSet_empty]
  · have hne : C.image σ ≠ ∅ := by
      intro h; exact hC (Finset.image_eq_empty.mp h)
    rw [ite_eq_right hC, ite_eq_right hne, mul_zero]

lemma mapPerm_wedge {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : ExtAlg N) :
    mapPerm σ (wedge x y) = wedge (mapPerm σ x) (mapPerm σ y) := by
  funext C
  unfold mapPerm wedge
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun B _ => B.image σ) ?_ ?_ ?_ ?_
  · intro B hB
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hB))
  · intro B₁ _ B₂ _ h
    exact Finset.image_injective σ.injective h
  · intro D hD
    have hDsub : D ⊆ C.image σ := Finset.mem_powerset.mp hD
    refine ⟨D.image σ.symm, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp (hDsub hb)
      rw [← hce, Equiv.symm_apply_apply]
      exact hc
    · simp [Finset.image_image]
  · intro B hB
    have hBsub : B ⊆ C := Finset.mem_powerset.mp hB
    have hdisj : Disjoint B (C \ B) := Finset.disjoint_sdiff
    have hunion : B ∪ (C \ B) = C := Finset.union_sdiff_of_subset hBsub
    have hsign := permSignSet_union σ hdisj
    rw [hunion] at hsign
    rw [← Finset.image_sdiff C B σ.injective]
    linear_combination -(x (B.image σ) * y ((C \ B).image σ)) * hsign

lemma mapPerm_extPow {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : ExtAlg N) :
    ∀ k, mapPerm σ (extPow x k) = extPow (mapPerm σ x) k
  | 0 => mapPerm_one σ
  | k + 1 => by simp only [extPow, mapPerm_wedge, mapPerm_extPow σ x k]

lemma mapPerm_extExp {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : ExtAlg N) :
    mapPerm σ (extExp x) = extExp (mapPerm σ x) := by
  funext C
  simp only [mapPerm, extExp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := congrFun (mapPerm_extPow σ x k) C
  simp only [mapPerm] at hk
  rw [← hk]
  ring

theorem twoForm_eq_zero_of_card_ne {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {A : Finset (Fin N)} (h : A.card ≠ 2) : twoForm S A = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
  rintro ⟨hl, rfl⟩
  exact h (card_pair hl.ne)

theorem twoForm_pair {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {a b : Fin N} (h : a < b) : twoForm S {a,b} = S a b := by
  have he (i j : Fin N) : (i < j ∧ ({a,b} : Finset _) = {i,j}) ↔ (a = i ∧ b = j) := by
    constructor
    · rintro ⟨hl, he⟩
      have h₁ : i ∈ ({a,b} : Finset _) := he.symm ▸ mem_insert_self _ _
      have h₂ : j ∈ ({a,b} : Finset _) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h₁ h₂
      grind
    · rintro ⟨rfl, rfl⟩
      exact ⟨h, rfl⟩
  simp [twoForm, he, ite_and]

private theorem permSign_pair {N : ℕ} (σ : Equiv.Perm (Fin N)) {a b : Fin N} (h : a < b) :
    permSignSet σ {a, b} = if σ a < σ b then 1 else -1 := by
  have hp : (({a, b} : Finset _) ×ˢ ({a,b} : Finset _)).filter
      (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1) = if σ a < σ b then ∅ else {(a,b)} := by
    ext ⟨x, y⟩
    have := σ.injective.ne h.ne
    split <;> simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
      notMem_empty] <;> grind
  unfold permSignSet
  rw [hp]
  split <;> simp

lemma mapPerm_twoForm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    (σ : Equiv.Perm (Fin N)) :
    mapPerm σ (twoForm S) = twoForm (S.submatrix σ σ) := by
  funext C
  unfold mapPerm
  by_cases hc : C.card = 2
  · have hpair : ∃ a b, a < b ∧ C = {a,b} := by
      obtain ⟨a, b, h, rfl⟩ := card_eq_two.mp hc
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨a,b,h,rfl⟩
      · exact ⟨b,a,h,pair_comm _ _⟩
    obtain ⟨a, b, hab, rfl⟩ := hpair
    rw [permSign_pair σ hab, twoForm_pair _ hab, submatrix_apply, image_insert, image_singleton]
    rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with h | h
    · rw [ite_eq_left h, one_mul, twoForm_pair _ h]
    · have hflip : S (σ b) (σ a) = -S (σ a) (σ b) :=
        congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M (σ a) (σ b)) hS
      rw [ite_eq_right h.not_gt, pair_comm (σ a), twoForm_pair _ h, hflip, neg_one_mul, neg_neg]
  · have hci : (C.image σ).card ≠ 2 := by rwa [card_image_of_injective _ σ.injective]
    rw [twoForm_eq_zero_of_card_ne _ hc, twoForm_eq_zero_of_card_ne _ hci, mul_zero]
theorem pfaffian_submatrix_perm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    pfaffian (S.submatrix σ σ) A = permSignSet σ A * pfaffian S (A.image σ) := by
  unfold pfaffian
  rw [← mapPerm_twoForm hS σ, ← mapPerm_extExp σ (twoForm S)]
  rfl

/-- Top-level permutation sign of the Pfaffian:
`pfaffian (S.submatrix σ σ) univ = sign(σ) * pfaffian S univ`. -/
theorem pfaffian_submatrix_perm_univ {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    (σ : Equiv.Perm (Fin N)) :
    pfaffian (S.submatrix σ σ) Finset.univ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * pfaffian S Finset.univ := by
  rw [pfaffian_submatrix_perm hS σ Finset.univ]
  have himg : Finset.univ.image σ = Finset.univ := by
    exact image_univ_of_surjective σ.surjective
  have hsign : permSignSet σ Finset.univ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [perm_sign_eq_neg_one_pow_inv σ]
    unfold permSignSet
    congr 2
  rw [himg, hsign]

/-- General injective submatrix Pfaffian: for any skew-symmetric `S` and injective `f : Fin m -> Fin N`,
there is a unit sign `sgn` (`‖sgn‖ = 1`) such that
`pfaffian (S.submatrix f f) univ = sgn * pfaffian S (univ.image f)`. -/
theorem pfaffian_submatrix_inj {m N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    (f : Fin m → Fin N) (hf : Function.Injective f) :
    ∃ sgn : ℂ, ‖sgn‖ = 1 ∧
      pfaffian (S.submatrix f f) Finset.univ = sgn * pfaffian S (Finset.univ.image f) := by
  let A : Finset (Fin N) := Finset.univ.image f
  have hAcard : A.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let eA : Fin m ↪o Fin N := A.orderEmbOfFin hAcard
  have hrange : ∀ i : Fin m, ∃ j : Fin m, eA j = f i := fun i => by
    have hmem : f i ∈ A := Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hmem_range : f i ∈ Set.range eA := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hmem_range
  let g : Fin m → Fin m := fun i => (hrange i).choose
  have hg_spec : ∀ i, eA (g i) = f i := fun i => (hrange i).choose_spec
  have hg_inj : Function.Injective g := fun i₁ i₂ h => hf (by rw [← hg_spec i₁, ← hg_spec i₂, h])
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hf_eq : f = eA ∘ σ := funext fun i => (hg_spec i).symm
  have hSsub_skew : (S.submatrix eA eA)ᵀ = -(S.submatrix eA eA) := by
    ext i j
    have := congrFun (congrFun hS (eA i)) (eA j)
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply] using this
  have hsub_eq : S.submatrix f f = (S.submatrix eA eA).submatrix σ σ := by
    ext i j; simp [Matrix.submatrix_apply, hf_eq]
  rw [hsub_eq, pfaffian_submatrix_perm_univ hSsub_skew σ,
    pfaffian_submatrix_strictMono S eA.strictMono Finset.univ]
  have himg_eA : Finset.univ.image (eA : Fin m → Fin N) = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change x ∈ Set.range eA ↔ x ∈ A
    rw [Finset.range_orderEmbOfFin]; rfl
  rw [himg_eA]
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), ?_, rfl⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end SecantQuant
