import SecantThreshold.Compression

noncomputable section
namespace SecantThreshold
open Matrix Finset Module
open scoped Classical ComplexOrder MatrixOrder
variable {I E : Type} [Fintype I]

def rowSpace (A : Matrix I I ℂ) (s : Finset I) := Submodule.span ℂ (A.row '' (s : Set I))

theorem row_rank (A : Matrix I I ℂ) (s : Finset I) :
    (restrictRows A s).rank = finrank ℂ (rowSpace A s) := by
  rw [← finrank_span_range_row]
  have h : Set.range (restrictRows A s).row = A.row '' (s : Set I) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [h]
  rfl

omit [Fintype I] in
private theorem space_mono (A : Matrix I I ℂ) {s t : Finset I} (h : s ⊆ t) :
    rowSpace A s ≤ rowSpace A t :=
  Submodule.span_mono (Set.image_mono h)

private theorem step_basis (A : Matrix I I ℂ) (a : I) (s J : Finset I)
    (ha : a ∉ s) (hj : J ⊆ s) (he : rowSpace A J = rowSpace A s)
    (hc : J.card = finrank ℂ (rowSpace A s)) :
    ∃ K ⊆ insert a s, (K = J ∨ K = insert a J) ∧ rowSpace A K = rowSpace A (insert a s) ∧
      K.card = finrank ℂ (rowSpace A (insert a s)) := by
  have e : rowSpace A (insert a J) = rowSpace A (insert a s) := by
    simp only [rowSpace, coe_insert, Set.image_insert_eq, Submodule.span_insert] at he ⊢
    rw [he]
  by_cases eq : rowSpace A s = rowSpace A (insert a s)
  · exact ⟨J,hj.trans (subset_insert _ _), .inl rfl,he.trans eq,eq ▸ hc⟩
  refine ⟨insert a J,insert_subset_insert a hj,.inr rfl,e,?_⟩
  have hi : finrank ℂ (rowSpace A s) < finrank ℂ (rowSpace A (insert a s)) :=
    lt_of_not_ge (fun h => eq (Submodule.eq_of_le_of_finrank_le
      (space_mono A (subset_insert _ _)) h))
  have hl := (restrictRows A (insert a J)).rank_le_card_height
  rw [row_rank,e,Fintype.card_coe] at hl
  exact le_antisymm (by rw [card_insert_of_notMem (fun h => ha (hj h)),hc];exact hi) hl

/-- Greedy row basis, including all weight thresholds and an Abel summation
certificate. Removing the least weight leaves a nonnegative shifted weight. -/
theorem greedy_rows (A : Matrix I I ℂ) (D : I → ℝ) (M : ℝ)
    (bound : ∀ s, ∑ i ∈ s, D i ≤ M * (restrictRows A s).rank)
    (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ J ⊆ s, rowSpace A J = rowSpace A s ∧ J.card = finrank ℂ (rowSpace A s) ∧
      (∀ t, (J.filter fun i => t ≤ w i).card =
        (restrictRows A (s.filter fun i => t ≤ w i)).rank) ∧
      ∑ i ∈ s, w i * D i ≤ M * ∑ j ∈ J, w j := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · have empty : rowSpace A ∅ = ⊥ := by simp [rowSpace]
      refine ⟨∅,subset_rfl,rfl,by rw [empty]; simp,fun t => ?_,by simp⟩
      rw [filter_empty, row_rank, empty]
      simp
    obtain ⟨a,ha,hmin⟩ := s.exists_min_image w hn
    specialize ih (s.erase a) (erase_ssubset ha) (fun i => w i - w a)
      (fun i hi => sub_nonneg.mpr (hmin i (mem_of_mem_erase hi)))
    obtain ⟨J,hj,he,hc,ht,hs⟩ := ih
    obtain ⟨K,hk,alt,hke,hkc⟩ := step_basis A a _ J (notMem_erase _ _) hj he hc
    rw [insert_erase ha] at hk hke hkc
    refine ⟨K,hk,hke,hkc,?_,?_⟩
    · intro t
      by_cases h : t ≤ w a
      · have hall := fun i hi => h.trans (hmin i hi)
        rw [filter_eq_self.mpr hall,filter_eq_self.mpr (fun i hi => hall i (hk hi)),row_rank,hkc]
      · specialize ht (t - w a)
        rw [row_rank] at ht ⊢
        simp only [sub_le_sub_iff_right] at ht
        have hf : (s.erase a).filter (fun i => t - w a ≤ w i - w a) = s.filter (fun i => t ≤ w i) := by
          ext i
          by_cases hia : i = a <;> simp [hia,h]
        rw [hf] at ht
        rcases alt with rfl | rfl
        · exact ht
        · rw [filter_insert,ite_eq_right h]; exact ht
    · have h1 : ∑ i ∈ s.erase a, (w i - w a) * D i =
          ∑ i ∈ s, w i * D i - w a * ∑ i ∈ s, D i := by
        rw [sum_erase_eq_sub ha]
        simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,sub_self,zero_mul,sub_zero]
      have h2 : ∑ i ∈ J, (w i - w a) = ∑ i ∈ K, w i - K.card * w a := by
        rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
        rcases alt with rfl | rfl
        · rfl
        rw [sum_insert (show a ∉ J from fun h => (mem_erase.mp (hj h)).1 rfl),sub_self,zero_add]
      rw [h1,h2] at hs
      have hb := bound s
      rw [row_rank,← hkc] at hb
      linarith only [hs,mul_le_mul_of_nonneg_left hb (hw _ ha)]

def principal (A : Matrix I I ℂ) (J : Finset I) :=
  A.submatrix (fun i : J => i.val) (fun i : J => i.val)

/-- The selected coordinate vectors give a basis modulo the radical. -/
theorem principal_invertible [DecidableEq I] (A : Matrix I I ℂ) (h : Aᵀ = -A)
    (J : Finset I) (he : rowSpace A J = rowSpace A univ)
    (hc : J.card = finrank ℂ (rowSpace A univ)) :
    (principal A J).det ≠ 0 ∧ Even J.card := by
  let f : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun x j => -x j
      map_add' := by intros; ext; simp [add_comm]
      map_smul' := by intros; ext; simp }
  have eq (s : Finset I) :
      Submodule.map f (rowSpace A s) =
      Submodule.span ℂ ((restrictRows A J).col '' (s : Set I)) := by
    rw [rowSpace,← Submodule.span_image,Set.image_image]
    have em : (fun i => f (A.row i)) = (restrictRows A J).col := by
      funext i j
      exact (congrArg (fun M : Matrix I I ℂ => M i j) h).symm
    rw [em]
  have hm := congrArg (Submodule.map f) he
  rw [eq,eq,coe_univ,Set.image_univ] at hm
  have ec : Set.range (principal A J).col = (restrictRows A J).col '' (J : Set I) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have rk : (principal A J).rank = Fintype.card J := by
    rw [← finrank_span_range_col,ec,hm,finrank_span_range_col,row_rank,he,← hc,Fintype.card_coe]
  have det := isUnit_iff_ne_zero.mp (((principal A J).isUnit_iff_isUnit_det).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr rk)))
  refine ⟨det,(Nat.even_or_odd _).resolve_right (fun ho => ?_)⟩
  have sk : (principal A J)ᵀ = -principal A J := by
    ext i j
    exact congrArg (fun M : Matrix I I ℂ => M i j) h
  have e := det_transpose (principal A J)
  rw [sk,det_neg,Fintype.card_coe,ho.neg_one_pow,neg_one_mul] at e
  exact det (by linear_combination -e / 2)

theorem weighted_skew_rank [DecidableEq I] [Fintype E] (S : E → Matrix I I ℂ) (m : ℝ) (hm : 0 < m)
    (hs : ∀ l, (S l)ᵀ = -S l)
    (hd : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z J, (principal (pencil S z) J).det ≠ 0 ∧ Even J.card ∧
      (∑ i, w i * ((density S) i i).re) / (2*m) ≤ ∑ j ∈ J, w j := by
  obtain ⟨z,hz⟩ := generic_pencil S
  have skew : (pencil S z)ᵀ = -pencil S z := by
    simp [pencil,transpose_sum,hs,sum_neg_distrib]
  obtain ⟨J,_,he,hc,_,hb⟩ := greedy_rows (pencil S z) (fun i => ((density S) i i).re) (2*m)
    (fun s => prefix_bound S m hs hd s z (hz s)) univ w (fun i _ => hw i)
  obtain ⟨hn,hj⟩ := principal_invertible _ skew J he hc
  exact ⟨z,J,hn,hj,(div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ (2*m)])⟩
end SecantThreshold
