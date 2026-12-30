import SecantCubic.SignedEmbedding

/-!
# Exact energy identity for a signed class

For any signed assignment, expanding a square gives a sum of nonnegative
terms for the interaction bound. Only the character of the first class
is needed. No irreducibility condition is imposed on the other positions.
-/
noncomputable section
namespace SecantCubic.SignedModel
open Equiv Finset YD
open scoped Classical ComplexOrder

variable {N h : ℕ} {ι : Type} [Fintype ι]

abbrev Fibres (N : ℕ) (ι : Type) := Perm (Fin N) → ι → ℂ

def pairing (F G : Fibres N ι) := ∑ σ, star (F σ) ⬝ᵥ G σ

def exchange (a b : Fin N) (F : Fibres N ι) : Fibres N ι := fun σ => F (swap a b * σ)

def cross (R : Finset (Fin N)) (b : Fin N) (F : Fibres N ι) : Fibres N ι :=
  ∑ a ∈ R, exchange a b F

def gap (e : ℂ) (R : Finset (Fin N)) (b : Fin N) (F : Fibres N ι) :=
  F + e • cross R b F

theorem pairing_nonneg (F : Fibres N ι) : 0 ≤ (pairing F F).re := by
  simp only [pairing,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def]
  exact sum_nonneg fun σ _ => sum_nonneg fun i _ => by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]; exact Complex.normSq_nonneg _

theorem pairing_zero (F : Fibres N ι) (h0 : (pairing F F).re = 0) : F = 0 := by
  have hc : star (pairing F F) = pairing F F := by simp [pairing,dotProduct,mul_comm]
  have hi := congrArg Complex.im hc
  simp only [Complex.star_def,Complex.conj_im] at hi
  have hz : pairing F F = 0 := Complex.ext h0 (by simp; linarith)
  funext σ
  have hh : ∑ σ, star (F σ) ⬝ᵥ F σ = 0 := hz
  have he := (sum_eq_zero_iff_of_nonneg (fun σ _ => dotProduct_star_self_nonneg (F σ))).mp hh σ (mem_univ σ)
  exact dotProduct_star_self_eq_zero.mp he

theorem cross_adjoint (R : Finset (Fin N)) (b : Fin N) (F G : Fibres N ι) :
    pairing (cross R b F) G = pairing F (cross R b G) := by
  simp only [pairing,cross,Finset.sum_apply,star_sum,sum_dotProduct,dotProduct_sum]
  rw [sum_comm, sum_comm (f := fun σ a => star (F σ) ⬝ᵥ exchange a b G σ)]
  refine sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.mulLeft (swap a b)) _ _ fun σ => ?_
  have hh : swap a b * swap a b = (1 : Perm (Fin N)) := Equiv.ext fun x => swap_apply_self _ _ x
  simp [exchange,← mul_assoc,hh]

omit [Fintype ι] in
theorem gap_eigen (R : Finset (Fin N)) (b : Fin N) (hb : b ∉ R)
    (F : Fibres N ι) (e : ℂ) (he : e * e = 1)
    (hf : ∀ a ∈ R, ∀ c ∈ R, a ≠ c → exchange a c F = e • F)
    (a : Fin N) (ha : a ∈ R) :
    exchange a b (gap e R b F) = e • gap e R b F := by
  have hh : swap a b * swap a b = (1 : Perm (Fin N)) := Equiv.ext fun x => swap_apply_self _ _ x
  funext σ
  have hsum (c) (hc : c ∈ R.erase a) :
      F (swap c b * (swap a b * σ)) = e • F (swap c b * σ) := by
    obtain ⟨hne,hcr⟩ := mem_erase.mp hc
    have hab : a ≠ b := by rintro rfl; contradiction
    have hcb : c ≠ b := by rintro rfl; contradiction
    have hg : swap c b * swap a b = swap a c * swap c b := by
      ext t
      simp only [Perm.mul_apply,swap_apply_def]
      split_ifs <;> simp_all
    rw [← mul_assoc,hg,mul_assoc]
    exact congrFun (hf a ha c hcr hne.symm) _
  simp only [exchange,gap,cross,Finset.sum_apply,Pi.add_apply,Pi.smul_apply]
  rw [← add_sum_erase R _ ha, ← add_sum_erase R (fun a => F (swap a b * σ)) ha,
    ← mul_assoc,hh,one_mul,sum_congr rfl hsum,← Finset.smul_sum]
  simp only [smul_add,smul_smul,he,one_smul]
  abel

theorem gap_energy (R : Finset (Fin N)) (b : Fin N) (hb : b ∉ R)
    (F : Fibres N ι) (e : ℂ) (he : e * e = 1) (hs : star e = e)
    (hf : ∀ a ∈ R, ∀ c ∈ R, a ≠ c → exchange a c F = e • F) :
    pairing (gap e R b F) (gap e R b F) =
      ((R.card : ℂ) + 1) * pairing F (gap e R b F) := by
  let G := gap e R b F
  have hc : cross R b G = (R.card : ℂ) • e • G := by
    unfold cross
    rw [sum_congr rfl (gap_eigen R b hb F e he hf),sum_const,Nat.cast_smul_eq_nsmul]
  have hp : pairing (gap e R b F) G = pairing F G + e * pairing (cross R b F) G := by
    change pairing (F + e • cross R b F) G = _
    simp only [pairing,Pi.add_apply,Pi.smul_apply,star_add,star_smul,hs,
      add_dotProduct,smul_dotProduct,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
  change pairing (gap e R b F) G = _ * pairing F G
  rw [hp,cross_adjoint,hc]
  have hz : pairing F ((R.card : ℂ) • e • G) = (R.card : ℂ) * (e * pairing F G) := by
    simp only [pairing,Pi.smul_apply,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [hz, mul_left_comm e, ← mul_assoc e,he,one_mul]
  ring

omit [Fintype ι] in
theorem classInter_cross (μ : YDiag N) (l u : StepClass (2*h)) (F : Fibres N ι) :
    classInter μ h l u F = ∑ b ∈ labels μ h u, cross (labels μ h l) b F := by
  funext σ
  have move (a b : Fin N) : σ * swap (σ.symm a) (σ.symm b) = swap a b * σ := by
    apply Equiv.ext
    intro t
    simpa only [Perm.mul_apply, Equiv.apply_symm_apply] using σ.injective.map_swap (σ.symm a) (σ.symm b) t
  simp only [classInter, positions,sum_map,Equiv.toEmbedding_apply,move,Finset.sum_apply,cross,exchange]
  rw [sum_comm]

theorem classInter_selfAdjoint (μ : YDiag N) (l u : StepClass (2*h)) (F G : Fibres N ι) :
    pairing (classInter μ h l u F) G = pairing F (classInter μ h l u G) := by
  rw [classInter_cross,classInter_cross]
  simp only [pairing,Finset.sum_apply,star_sum,sum_dotProduct,dotProduct_sum]
  rw [sum_comm,sum_comm (f := fun σ b => star (F σ) ⬝ᵥ cross (labels μ h l) b G σ)]
  exact sum_congr rfl fun b _ => cross_adjoint _ _ _ _

theorem labels_disjoint (μ : YDiag N) (l : Fin (2*h)) (u : StepClass (2*h)) (hu : some l ≠ u) :
    Disjoint (labels μ h (some l)) (labels μ h u) := by
  rw [disjoint_left]
  intro b ha hb
  by_cases ht : classLt (some l) u
  · exact (later_label μ ht hb).not_ge ((mem_segment b).mp ha).1
  cases u with
  | none => exact ht trivial
  | some j =>
    have hj : j.val < l.val := by
      have hne : l.val ≠ j.val := fun eq => hu (congrArg some (Fin.ext eq))
      change ¬l.val < j.val at ht
      omega
    exact (later_label μ (l := j) (u := some l) hj ha).not_ge ((mem_segment b).mp hb).1

/-- The gap for a class interaction vanishes only if every individual
position in the other class saturates the bound. -/
theorem classInter_psd_bound (μ : YDiag N) (l : Fin (2*h)) (u : StepClass (2*h)) (hu : some l ≠ u)
    (F : Fibres N ι)
    (hf : ∀ a ∈ block μ h l.val, ∀ c ∈ block μ h l.val, a ≠ c → exchange a c F = eps h l.val • F) :
    let A := (labels μ h u).card • F + eps h l.val • classInter μ h (some l) u F
    0 ≤ (pairing F A).re ∧
      ((pairing F A).re = 0 → A = 0 ∧ ∀ b ∈ labels μ h u, gap (eps h l.val) (block μ h l.val) b F = 0) := by
  intro A
  let R := block μ h l.val
  let U := labels μ h u
  let e := eps h l.val
  have ha : A = ∑ b ∈ U, gap e R b F := by
    unfold A
    rw [classInter_cross]
    simp only [U,gap,sum_add_distrib,sum_const,Finset.smul_sum,labels]
    rfl
  have hg (b) (hb : b ∈ U) :
      (pairing (gap e R b F) (gap e R b F)).re =
        ((R.card : ℝ) + 1) * (pairing F (gap e R b F)).re := by
    have hbr : b ∉ R := fun hbr => (disjoint_left.mp (labels_disjoint μ l u hu)) hbr hb
    rw [gap_energy R b hbr F e (by unfold e eps; split <;> simp)
      (by unfold e eps; split <;> simp) hf]
    simp
  have hp : (0 : ℝ) < R.card + (1 : ℝ) := by positivity
  have hn (b) (hb : b ∈ U) : 0 ≤ (pairing F (gap e R b F)).re := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [← hg b hb]
    exact pairing_nonneg _
  have hs : (pairing F A).re = ∑ b ∈ U, (pairing F (gap e R b F)).re := by
    rw [ha]
    simp only [pairing,Finset.sum_apply,dotProduct_sum,Complex.re_sum]
    rw [sum_comm]
  rw [hs]
  refine ⟨sum_nonneg hn,fun hz => ?_⟩
  have hh (b) (hb : b ∈ U) : gap e R b F = 0 := by
    apply pairing_zero
    rw [hg b hb,(sum_eq_zero_iff_of_nonneg hn).mp hz b hb,mul_zero]
  exact ⟨ha.trans (sum_eq_zero hh), hh⟩

theorem pairing_add (F G H : Fibres N ι) :
    pairing F (G + H) = pairing F G + pairing F H := by
  simp only [pairing,Pi.add_apply,dotProduct_add,sum_add_distrib]

theorem pairing_scale (z : ℂ) (F G : Fibres N ι) :
    pairing F (z • G) = z * pairing F G := by
  simp only [pairing,Pi.smul_apply,dotProduct_smul,smul_eq_mul,Finset.mul_sum]

theorem pairing_sum {α : Type} (s : Finset α) (F : Fibres N ι) (G : α → Fibres N ι) :
    pairing F (∑ i ∈ s, G i) = ∑ i ∈ s, pairing F (G i) := by
  simp only [pairing,Finset.sum_apply,dotProduct_sum]
  rw [sum_comm]

/-- The diagonal and off-diagonal terms in the outgoing swap square. -/
theorem cross_energy (R : Finset (Fin N)) (b : Fin N) (hb : b ∉ R)
    (F : Fibres N ι) (e : ℂ) (he : e * e = 1) (hs : star e = e)
    (hf : ∀ a ∈ R, ∀ c ∈ R, a ≠ c → exchange a c F = e • F) :
    pairing (cross R b F) (cross R b F) =
      (R.card : ℂ) * pairing F F + e * (R.card - 1 : ℂ) * pairing F (cross R b F) := by
  have hh := gap_energy R b hb F e he hs hf
  have left (G H : Fibres N ι) : pairing (F + e • H) G = pairing F G + e * pairing H G := by
    simp only [pairing,Pi.add_apply,Pi.smul_apply,star_add,star_smul,hs,
      add_dotProduct,smul_dotProduct,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
  unfold gap at hh
  rw [left,pairing_add,pairing_scale,pairing_add,pairing_scale,
    cross_adjoint R b F F] at hh
  linear_combination hh - pairing (cross R b F) (cross R b F) * he

theorem class_energy (μ : YDiag N) (l : Fin (2*h)) (u : StepClass (2*h)) (hu : some l ≠ u)
    (F : Fibres N ι)
    (hf : ∀ a ∈ block μ h l.val, ∀ c ∈ block μ h l.val, a ≠ c → exchange a c F = eps h l.val • F) :
    let R := block μ h l.val
    ∑ b ∈ labels μ h u, pairing (cross R b F) (cross R b F) =
      (labels μ h u).card * (R.card : ℂ) * pairing F F +
      eps h l.val * (R.card - 1 : ℂ) * pairing F (classInter μ h (some l) u F) := by
  intro R
  rw [classInter_cross,pairing_sum,Finset.mul_sum,mul_assoc,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib]
  exact sum_congr rfl fun b hb => cross_energy R b
    (fun hbr => disjoint_left.mp (labels_disjoint μ l u hu) hbr hb)
    F _ (by unfold eps; split <;> simp) (by unfold eps; split <;> simp) hf

omit [Fintype ι] in
theorem interaction_symm (μ : YDiag N) (l u : StepClass (2*h)) (F : Fibres N ι) :
    classInter μ h l u F = classInter μ h u l F := by
  funext σ
  rw [classInter,classInter,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [swap_comm]

theorem labels_pairwise (μ : YDiag N) (h : ℕ) :
    (↑(univ : Finset (StepClass (2*h))) : Set _).PairwiseDisjoint (labels μ h) := by
    intro l _ u _ hne
    cases l with
    | some l => exact labels_disjoint μ _ _ hne
    | none =>
      cases u with
      | none => exact (hne rfl).elim
      | some j => exact (labels_disjoint μ j none hne.symm).symm

theorem labels_biUnion (μ : YDiag N) (h : ℕ) :
    (univ.biUnion (labels μ h)) = univ := by
  apply eq_univ_of_card
  rw [card_biUnion (labels_pairwise μ h),Fintype.sum_option,Fintype.card_fin]
  simp only [labels,segment_card (Nat.zero_le _) (size_le μ h (2*h)), Nat.sub_zero,block_card]
  exact (peelDiag_card_add_sum μ.1 h (2*h) le_rfl).trans μ.2

/-- The character and interaction laws permit arbitrary spectator coordinates. -/
structure SignedLaws (μ : YDiag N) (h : ℕ) (F : Fibres N ι) : Prop where
  character : ∀ l : Fin (2*h), ∀ a ∈ block μ h l.val, ∀ b ∈ block μ h l.val, a ≠ b →
    exchange a b F = eps h l.val • F
  interaction : ∀ (l : Fin (2*h)) u, classLt (some l) u →
    classInter μ h (some l) u F = (-eps h l.val * ((labels μ h u).card : ℂ)) • F

omit [Fintype ι] in
theorem SignedFrame.laws {μ : YDiag N} {r : ℕ} {τ : YDiag r}
    (P : SignedFrame μ h (2*h) τ) (x : YoungOrth.SYT μ.1 → ℂ) :
    SignedLaws μ h (orbit μ P.B x) := by
  constructor
  · intro l a ha b hb hab
    funext σ
    simp only [exchange,orbit,YoungRep.yMatN_mul,← Matrix.mul_assoc,
      P.character l.val l.isLt a ha b hb hab,Matrix.smul_mul,Matrix.smul_mulVec,Pi.smul_apply]
  · intro l u hu
    have hc := positions_card μ h 1 u
    rw [positions,card_map] at hc
    rw [hc]
    exact P.eq_seven x l u hu

variable {μ : YDiag N} {F : Fibres N ι}

omit [Fintype ι] in
theorem SignedLaws.scalar (H : SignedLaws μ h F) (l : Fin (2*h)) (u : StepClass (2*h))
    (hu : some l ≠ u) :
    ∃ z : ℝ, |z| ≤ N ∧ classInter μ h (some l) u F = (z : ℂ) • F := by
  have aux (i : Fin (2*h)) (v : StepClass (2*h)) (hi : classLt (some i) v) :
      ∃ z : ℝ, |z| ≤ N ∧ classInter μ h (some i) v F = (z : ℂ) • F := by
    have hc : ((labels μ h v).card : ℝ) ≤ N := by
      exact_mod_cast (show (labels μ h v).card ≤ N by simpa using card_le_univ (labels μ h v))
    rw [H.interaction i v hi]
    by_cases hp : i.val < h
    · exact ⟨(labels μ h v).card, by simpa using hc, by simp [eps,hp]⟩
    · exact ⟨-((labels μ h v).card : ℝ), by simpa using hc, by simp [eps,hp]⟩
  by_cases ht : classLt (some l) u
  · exact aux l u ht
  cases u with
  | none => exact (ht trivial).elim
  | some j =>
    have hne : l.val ≠ j.val := fun eq => hu (congrArg some (Fin.ext eq))
    change ¬l.val < j.val at ht
    rw [interaction_symm]
    exact aux j (some l) (show j.val < l.val by omega)

theorem SignedLaws.energy_le (H : SignedLaws μ h F) (hn : pairing F F = 1)
    (l : Fin (2*h)) (u : StepClass (2*h)) (hu : some l ≠ u) :
    let R := block μ h l.val
    ∑ b ∈ labels μ h u, (pairing (cross R b F) (cross R b F)).re ≤ 2 * (N : ℝ) * R.card := by
  intro R
  by_cases hr : R = ∅
  · simp [hr,cross,pairing]
  have hr' : (1 : ℝ) ≤ R.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hr))
  obtain ⟨z,hz,he⟩ := H.scalar l u hu
  rw [← Complex.re_sum, class_energy μ l u hu F (H.character l)]
  rw [he,pairing_scale,hn,mul_one,mul_one]
  have hcard (s : Finset (Fin N)) : (s.card : ℝ) ≤ N := by
    exact_mod_cast (show s.card ≤ N by simpa using card_le_univ s)
  have hc : ((labels μ h u).card : ℝ) * R.card ≤ (N : ℝ) * R.card :=
    mul_le_mul_of_nonneg_right (hcard _) (by positivity)
  have hd : |((R.card : ℝ) - 1) * z| ≤ (R.card : ℝ) * N := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hz (abs_nonneg _) (by positivity)
  rw [abs_le] at hd
  unfold R at hc hd
  by_cases hp : l.val < h <;> simp [eps,hp,Complex.mul_re] <;> nlinarith

/-- Project to the event that the position t carries the specified letter. -/
def testLetter (R : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) : Fibres N ι :=
  fun σ => if σ t ∈ R then F σ else 0

def starAction (t : Fin N) (F : Fibres N ι) : Fibres N ι :=
  fun σ => ∑ v ∈ univ.erase t, F (σ * swap v t)

def outgoing (R : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) : Fibres N ι :=
  fun σ => if σ t ∈ R then 0 else cross R (σ t) F σ

omit [Fintype ι] in
theorem star_test_all (R : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) (σ : Perm (Fin N)) :
    starAction t (testLetter R t F) σ = cross (R.erase (σ t)) (σ t) F σ := by
  have hg (v : Fin N) : σ * swap v t = swap (σ v) (σ t) * σ :=
    Equiv.ext fun j => σ.injective.map_swap v t j
  simp only [starAction,testLetter,Perm.mul_apply,swap_apply_right,← sum_filter,cross,Finset.sum_apply]
  refine sum_bij (fun v _ => σ v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hr⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hv).1,hr⟩
  · exact fun _ _ _ _ he => σ.injective he
  · intro a ha
    obtain ⟨ha,hR⟩ := mem_erase.mp ha
    obtain ⟨v,rfl⟩ := σ.surjective a
    exact ⟨v,mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => ha (congrArg σ eq),mem_univ _⟩,hR⟩,rfl⟩
  · intro v _
    rw [hg]; rfl

omit [Fintype ι] in
theorem star_test (R : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) (e : ℂ)
    (hf : ∀ a ∈ R, ∀ c ∈ R, a ≠ c → exchange a c F = e • F) :
    starAction t (testLetter R t F) - (e * ((R.card : ℂ) - 1)) • testLetter R t F =
      outgoing R t F := by
  funext σ
  rw [Pi.sub_apply,star_test_all,cross,Finset.sum_apply,Pi.smul_apply,outgoing,testLetter]
  by_cases ht : σ t ∈ R
  · have hc : ((R.erase (σ t)).card : ℂ) = (R.card : ℂ) - 1 := by
      rw [card_erase_of_mem ht, Nat.cast_sub (card_pos.mpr ⟨_,ht⟩),Nat.cast_one]
    rw [ite_eq_left ht,ite_eq_left ht,sub_eq_zero]
    rw [sum_congr rfl (fun a ha => congrFun (hf a (mem_erase.mp ha).2 _ ht (mem_erase.mp ha).1) σ),
      sum_const,Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℂ,hc,smul_smul,mul_comm]
  · simp [ht,cross,Finset.sum_apply]

theorem outgoing_total (R : Finset (Fin N)) (F : Fibres N ι) :
    ∑ t, (pairing (outgoing R t F) (outgoing R t F)).re =
      ∑ b : Fin N, if b ∈ R then 0 else (pairing (cross R b F) (cross R b F)).re := by
  simp only [pairing,Complex.re_sum]
  have hi (b : Fin N) (f : Perm (Fin N) → ℝ) :
      (if b ∈ R then 0 else ∑ σ, f σ) = ∑ σ, if b ∈ R then 0 else f σ := by
    by_cases h : b ∈ R <;> simp [h]
  simp_rw [hi]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => Fintype.sum_equiv σ _ _ fun t => ?_
  by_cases ht : σ t ∈ R <;> simp [outgoing,ht]

/-- The averaged, unnormalized error is controlled uniformly in the chosen letter. -/
theorem SignedLaws.total_le (H : SignedLaws μ h F) (hn : pairing F F = 1)
    (l : Fin (2*h)) :
    let R := block μ h l.val
    ∑ t, (pairing (outgoing R t F) (outgoing R t F)).re ≤
      (2 * (h : ℝ) + 1) * (2 * (N : ℝ) * R.card) := by
  intro R
  rw [outgoing_total]
  conv_lhs => arg 1; rw [← labels_biUnion μ h]
  rw [sum_biUnion (labels_pairwise μ h)]
  refine le_trans (sum_le_sum (g := fun _ => 2 * (N : ℝ) * R.card) fun u _ => ?_) ?_
  · by_cases hu : some l = u
    · subst u
      apply le_trans _ (show (0 : ℝ) ≤ 2 * (N : ℝ) * R.card by positivity)
      exact le_of_eq (sum_eq_zero fun b hb => ite_eq_left (show b ∈ R from hb))
    · refine le_trans ?_ (H.energy_le hn l u hu)
      exact sum_le_sum fun b hb => le_of_eq (ite_eq_right
        (show b ∉ R from fun hbr => disjoint_left.mp (labels_disjoint μ l u hu) hbr hb))
  · simp [StepClass]

def starError (μ : YDiag N) (h : ℕ) (l : Fin (2*h)) (F : Fibres N ι) (t : Fin N) : Fibres N ι :=
  let R := block μ h l.val
  starAction t (testLetter R t F) - (eps h l.val * ((R.card : ℂ) - 1)) • testLetter R t F

omit [Fintype ι] in
theorem SignedLaws.error_eq (H : SignedLaws μ h F) (l : Fin (2*h)) (t : Fin N) :
    starError μ h l F t = outgoing (block μ h l.val) t F :=
  star_test _ _ _ _ (H.character l)

/-- A finite form of (8) under equality of the position energies. -/
theorem SignedLaws.error_bound (H : SignedLaws μ h F) (hn : pairing F F = 1)
    (l : Fin (2*h)) (t : Fin N)
    (hs : ∀ j, (pairing (starError μ h l F j) (starError μ h l F j)).re =
      (pairing (starError μ h l F t) (starError μ h l F t)).re) :
    (pairing (starError μ h l F t) (starError μ h l F t)).re ≤
      (2 * (h : ℝ) + 1) * (2 * (block μ h l.val).card) := by
  have hp : 0 < N := Nat.zero_lt_of_lt t.isLt
  have hm := H.total_le hn l
  simp only [← H.error_eq l,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  exact hm.trans_eq (by ring)

/-- Position symmetries may simultaneously transform the other colors by an isometry. -/
def TransitiveAt (F : Fibres N ι) (t : Fin N) : Prop :=
  ∀ j : Fin N, ∃ (π : Perm (Fin N)) (U : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)),
    π t = j ∧ (∀ v, star (U v) ⬝ᵥ U v = star v ⬝ᵥ v) ∧ ∀ σ, F (σ * π) = U (F σ)

theorem TransitiveAt.outgoing_eq {t : Fin N} (ht : TransitiveAt F t) (R : Finset (Fin N))
    (j : Fin N) : pairing (outgoing R j F) (outgoing R j F) = pairing (outgoing R t F) (outgoing R t F) := by
  obtain ⟨π,U,hπ,hu,hf⟩ := ht j
  have he (σ) : outgoing R t F (σ * π) = U (outgoing R j F σ) := by
    simp only [outgoing,Perm.mul_apply,hπ]
    split
    · exact (map_zero U).symm
    · simp only [cross,Finset.sum_apply,exchange,← mul_assoc,hf,map_sum]
  exact Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => by
    simp only [Equiv.coe_mulRight,he,hu]

open Filter Topology

/-- Equation (8) in squared norm. The cutoff and the tested letter can both
vary along the sequence. The number of positions is at most three per slot. -/
theorem eq_eight {n p k : ℕ → ℕ} {I : ℕ → Type} [∀ j, Fintype (I j)]
    (μ : ∀ j, YDiag (n j)) (F : ∀ j, Fibres (n j) (I j))
    (l : ∀ j, Fin (2 * k j)) (t : ∀ j, Fin (n j))
    (hp : Tendsto p atTop atTop) (hn : ∀ j, n j ≤ 3 * p j)
    (hk : Tendsto (fun j => (k j : ℝ) / p j) atTop (𝓝 0))
    (H : ∀ j, SignedLaws (μ j) (k j) (F j))
    (hf : ∀ j, pairing (F j) (F j) = 1) (ht : ∀ j, TransitiveAt (F j) (t j)) :
    Tendsto (fun j =>
      let v := starError (μ j) (k j) (l j) (F j) (t j)
      (pairing v v).re / (p j : ℝ)^2) atTop (𝓝 0) := by
  have hi : Tendsto (fun j => 1 / (p j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  have hlim : Tendsto (fun j => (2 * ((k j : ℝ) / p j) + 1 / p j) * 6) atTop (𝓝 0) := by
    simpa using (((hk.const_mul 2).add hi).mul_const 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => div_nonneg (pairing_nonneg _) (sq_nonneg _)) ?_
  intro j
  have hs := (H j).error_bound (hf j) (l j) (t j) (fun u => by
    rw [(H j).error_eq,(H j).error_eq,(ht j).outgoing_eq])
  have hj : 0 < p j := by have := (t j).isLt; have := hn j; omega
  have hj' : 0 < (p j : ℝ) := by exact_mod_cast hj
  apply (div_le_iff₀ (by positivity : 0 < (p j : ℝ)^2)).mpr
  refine le_trans hs ?_
  calc
    _ ≤ (2 * (k j : ℝ) + 1) * (2 * (3 * p j)) := by
      gcongr
      have hh := card_le_univ (block (μ j) (k j) (l j).val)
      rw [Fintype.card_fin] at hh
      exact_mod_cast hh.trans (hn j)
    _ = _ := by field_simp; ring


namespace SignedFrame
open YoungOrth YoungRep Matrix
variable {r : ℕ} {τ : YDiag r} (P : SignedFrame μ h (2*h) τ)

/-- Apply the isometry to one color while retaining all spectator coordinates. -/
def bundle (x : ι → SYT μ.1 → ℂ) : Fibres N (ι × SYT τ.1) :=
  fun σ p => orbit μ P.B (x p.1) σ p.2

omit [Fintype ι] in
theorem bundle_laws (x : ι → SYT μ.1 → ℂ) : SignedLaws μ h (P.bundle x) := by
  constructor
  · intro l a ha b hb hab
    funext σ p
    exact congrFun (congrFun ((P.laws (x p.1)).character l a ha b hb hab) σ) p.2
  · intro l u hu
    funext σ p
    have hh := congrFun (congrFun ((P.laws (x p.1)).interaction l u hu) σ) p.2
    simpa only [classInter,Finset.sum_apply,Pi.smul_apply,bundle] using hh

theorem bundle_isometry (x y : ι → SYT μ.1 → ℂ) :
    pairing (P.bundle x) (P.bundle y) = ∑ i, star (x i) ⬝ᵥ y i := by
  unfold pairing
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,bundle]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => orbit_isometry μ P.B P.gram (x i) (y i)

theorem bundle_transitive (x : ι → SYT μ.1 → ℂ) (t : Fin N)
    (ht : ∀ j, ∃ (π : Perm (Fin N)) (ρ : Perm ι), π t = j ∧
      ∀ i, yMatN μ π *ᵥ x i = x (ρ i)) :
    TransitiveAt (P.bundle x) t := by
  intro j
  obtain ⟨π,ρ,hπ,hρ⟩ := ht j
  let e : Perm (ι × SYT τ.1) := Equiv.prodCongr ρ (Equiv.refl _)
  let U : (ι × SYT τ.1 → ℂ) →ₗ[ℂ] (ι × SYT τ.1 → ℂ) :=
    { toFun := fun v => v ∘ e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨π,U,hπ,fun v => Fintype.sum_equiv e _ _ fun _ => rfl,?_⟩
  intro σ
  funext p
  change orbit μ P.B (x p.1) (σ * π) p.2 = orbit μ P.B (x (ρ p.1)) σ p.2
  rw [← orbit_equivariant,hρ]

/-- On a unit vector with position symmetries, the finite bound requires no
separate interaction assumptions on the embedded vector. -/
theorem bundle_error_bound (x : ι → SYT μ.1 → ℂ) (t : Fin N) (l : Fin (2*h))
    (hn : ∑ i, star (x i) ⬝ᵥ x i = 1)
    (ht : ∀ j, ∃ (π : Perm (Fin N)) (ρ : Perm ι), π t = j ∧
      ∀ i, yMatN μ π *ᵥ x i = x (ρ i)) :
    let v := starError μ h l (P.bundle x) t
    (pairing v v).re ≤ (2 * (h : ℝ) + 1) * (2 * (block μ h l.val).card) := by
  have H := P.bundle_laws x
  apply H.error_bound ((P.bundle_isometry x x).trans hn) l t
  intro j
  rw [H.error_eq,H.error_eq,(P.bundle_transitive x t ht).outgoing_eq]

end SignedFrame
end SecantCubic.SignedModel
