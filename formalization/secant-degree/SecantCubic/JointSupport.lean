import SecantCubic.ResidualEnergy
import SecantCubic.SpectralTransfer

/-!
# Detecting support in a simultaneous content basis

Restricting to an ordered word in the head is compatible with every
exchange that does not hit another position in the head. All exceptional
exchanges can be estimated before changing basis. In a simultaneous
eigenbasis an overlap estimate then locates an actual supported coordinate.
-/
noncomputable section
namespace SecantCubic.SignedModel
open Finset Equiv
open scoped Classical

variable {N : ℕ} {ι : Type} [Fintype ι]

theorem energy_sq (F : Fibres N ι) : energy F = ∑ σ, ∑ i, ‖F σ i‖ ^ 2 := by
  simp only [energy,pairing,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def restrictTo (Q : Set (Perm (Fin N))) (F : Fibres N ι) : Fibres N ι :=
  fun σ => if σ ∈ Q then F σ else 0

def partialStar (s : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) : Fibres N ι :=
  fun σ => ∑ a ∈ s, F (σ * swap a t)

theorem partial_energy (s : Finset (Fin N)) (t : Fin N) (F : Fibres N ι) :
    energy (partialStar s t F) ≤ (s.card : ℝ)^2 * energy F := by
  rw [energy_sq,energy_sq]
  have hc (σ : Perm (Fin N)) (i : ι) :
      ‖partialStar s t F σ i‖^2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖F (σ * swap a t) i‖^2 := by
    simp only [partialStar,Finset.sum_apply]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => ‖F (σ * swap a t) i‖)
  refine (sum_le_sum fun σ _ => sum_le_sum fun i _ => hc σ i).trans ?_
  simp_rw [← Finset.mul_sum,sum_comm (s := (univ : Finset ι)) (t := s)]
  rw [sum_comm (t := s),sq,mul_assoc]
  have he (a : Fin N) : ∑ σ, ∑ i, ‖F (σ * swap a t) i‖^2 = ∑ σ, ∑ i, ‖F σ i‖^2 :=
    Fintype.sum_equiv (Equiv.mulRight (swap a t)) _ _ fun _ => rfl
  simp_rw [he,sum_const,nsmul_eq_mul]
  exact le_rfl

theorem energy_sub_le (F G : Fibres N ι) :
    energy (F-G) ≤ 2 * (energy F + energy G) := by
  simp only [energy_sq,← sum_add_distrib,Finset.mul_sum,Pi.sub_apply]
  refine sum_le_sum fun σ _ => sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F σ i) (G σ i)) 2
  nlinarith [sq_nonneg (‖F σ i‖ - ‖G σ i‖)]

theorem restrict_energy (Q : Set (Perm (Fin N))) (F : Fibres N ι) :
    energy (restrictTo Q F) ≤ energy F := by
  rw [energy_sq,energy_sq]
  refine sum_le_sum fun σ _ => sum_le_sum fun i _ => ?_
  by_cases h : σ ∈ Q
  · simp [restrictTo,h]
  · simp [restrictTo,h]

/-- Only exchanges with exceptional partners cost an error. The mask
need not commute with the full star. -/
theorem restrict_partial (Q : Set (Perm (Fin N))) (s : Finset (Fin N)) (t : Fin N)
    (ht : t ∉ s) (hq : ∀ a ∈ s, ∀ σ, σ * swap a t ∈ Q ↔ σ ∈ Q)
    (F : Fibres N ι) (c : ℂ) :
    energy (partialStar s t (restrictTo Q F) - c • restrictTo Q F) ≤
      2 * (energy (starAction t F - c • F) + (((univ.erase t) \ s).card : ℝ)^2 * energy F) := by
  let d := univ.erase t \ s
  have hd : s ⊆ univ.erase t :=
    fun a ha => mem_erase.mpr ⟨fun h => ht (h ▸ ha),mem_univ _⟩
  have eq : partialStar s t (restrictTo Q F) - c • restrictTo Q F =
      restrictTo Q ((starAction t F - c • F) - partialStar d t F) := by
    funext σ
    have hu : starAction t F σ = partialStar s t F σ + partialStar d t F σ := by
      unfold starAction partialStar d
      rw [add_comm, sum_sdiff hd]
    have hs : partialStar s t (restrictTo Q F) σ = restrictTo Q (partialStar s t F) σ := by
      unfold partialStar restrictTo
      by_cases h : σ ∈ Q
      · rw [ite_eq_left h]
        exact sum_congr rfl fun a ha => ite_eq_left ((hq a ha σ).mpr h)
      · rw [ite_eq_right h]
        exact sum_eq_zero fun a ha => ite_eq_right (mt (hq a ha σ).mp h)
    rw [Pi.sub_apply,hs,Pi.smul_apply]
    simp only [restrictTo,Pi.sub_apply,Pi.smul_apply,hu]
    split
    · abel
    · simp
  rw [eq]
  exact (restrict_energy _ _).trans ((energy_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (partial_energy _ _ _)) (by norm_num)))


/-- A nonzero overlap forces a joint coordinate in the target window when
the sum of the squared errors is smaller than the overlap threshold. -/
theorem joint_support {I B : Type} [Fintype I] [Fintype B]
    (x y : B → ℂ) (d : I → B → ℝ) {δ η : ℝ} (hη : 0 ≤ η)
    (hover : η ≤ ‖∑ b, star (x b) * y b‖) (hy : ∑ b, ‖y b‖^2 ≤ 1)
    (herr : ∑ i, ∑ b, |d i b|^2 * ‖x b‖^2 < δ^2 * η^2) :
    ∃ b, x b ≠ 0 ∧ y b ≠ 0 ∧ ∀ i, |d i b| < |δ| := by
  let u (b : B) : ℝ := if y b = 0 then 0 else ‖x b‖
  have hu : η ≤ ∑ b, u b * ‖y b‖ := by
    refine hover.trans ((norm_sum_le _ _).trans ?_)
    apply le_of_eq
    refine sum_congr rfl fun b _ => ?_
    by_cases h : y b = 0 <;> simp [u,h]
  have hmass : η^2 ≤ ∑ b, u b ^ 2 := by
    refine (pow_le_pow_left₀ hη hu 2).trans ?_
    refine (sum_mul_sq_le_sq_mul_sq univ u (fun b => ‖y b‖)).trans ?_
    exact mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hy
  by_contra! h
  apply herr.not_ge
  refine (mul_le_mul_of_nonneg_left hmass (sq_nonneg δ)).trans ?_
  rw [Finset.mul_sum,sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun b _ => ?_
  by_cases hx : x b = 0
  · simp [u,hx]
  by_cases hb : y b = 0
  · simp only [u,hb,ite_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero]
    exact sum_nonneg fun _ _ => by positivity
  obtain ⟨i,hi⟩ := h b hx hb
  refine le_trans ?_ (single_le_sum (f := fun i => |d i b|^2 * ‖x b‖^2)
    (fun _ _ => by positivity) (mem_univ i))
  simp only [u,ite_eq_right hb]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg δ) hi 2)
    (sq_nonneg _)

open Matrix YoungIdem YoungRep YD

/-- Fourier coordinates of the regular representation, retaining the spectator. -/
def coeff (F : Fibres N ι) (b : MatIdx N × ι) : ℂ :=
  (fourierMat N *ᵥ fun σ => F σ b.2) b.1

def boxContent (k : Fin N) (b : MatIdx N) : ℝ :=
  b.2.2.content (finCongr b.1.2.symm k)

def earlier (k : Fin N) := univ.filter (fun a : Fin N => a < k)

theorem coeff_pairing (F G : Fibres N ι) :
    ∑ b, star (coeff F b) * coeff G b = pairing F G := by
  have hu : (fourierMat N)ᴴ * fourierMat N = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_MatIdx N))).mp (fourierMat_mul_conjTranspose N)
  rw [Fintype.sum_prod_type, sum_comm]
  unfold pairing
  simp only [dotProduct, Pi.star_apply]
  rw [sum_comm (s := (univ : Finset (Perm (Fin N))))]
  refine sum_congr rfl fun i _ => ?_
  change star (fourierMat N *ᵥ fun σ => F σ i) ⬝ᵥ
      (fourierMat N *ᵥ fun σ => G σ i) = _
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]
  rfl

theorem coeff_energy (F : Fibres N ι) : ∑ b, ‖coeff F b‖^2 = energy F := by
  unfold energy
  rw [← coeff_pairing]
  simp only [Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem fourier_prefix (k : Fin N) (b : MatIdx N) (σ : Perm (Fin N)) :
    ∑ a ∈ earlier k, fourierMat N b (σ * swap a k) =
      (boxContent k b : ℂ) * fourierMat N b σ := by
  simp only [fourierMat,yMatN_mul,← Finset.mul_sum,earlier,← Matrix.sum_apply,
    prefix_star_diagonal, Matrix.mul_diagonal,boxContent]
  push_cast
  ring

omit [Fintype ι] in
theorem coeff_prefix (k : Fin N) (F : Fibres N ι) (b : MatIdx N × ι) :
    coeff (partialStar (earlier k) k F) b = (boxContent k b.1 : ℂ) * coeff F b := by
  simp only [coeff,mulVec,dotProduct,partialStar,Finset.sum_apply,Finset.mul_sum]
  rw [sum_comm]
  have hs (a : Fin N) :
      ∑ σ, fourierMat N b.1 σ * F (σ * swap a k) b.2 =
      ∑ σ, fourierMat N b.1 (σ * swap a k) * F σ b.2 := by
    refine Fintype.sum_equiv (Equiv.mulRight (swap a k)) _ _ fun σ => ?_
    simp [mul_assoc]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul,fourier_prefix,mul_assoc]


theorem coeff_error (k : Fin N) (F : Fibres N ι) (c : ℝ) :
    ∑ b : MatIdx N × ι, |boxContent k b.1 - c|^2 * ‖coeff F b‖^2 =
      energy (partialStar (earlier k) k F - (c : ℂ) • F) := by
  rw [← coeff_energy]
  refine sum_congr rfl fun b _ => ?_
  have h : coeff (partialStar (earlier k) k F - (c : ℂ) • F) b =
      ((boxContent k b.1 - c : ℝ) : ℂ) * coeff F b := by
    rw [Complex.ofReal_sub,sub_mul,← coeff_prefix]
    simp only [coeff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
      mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm (c : ℂ)]
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]


/-- Events at the specified positions, with arbitrary sets of allowed labels. -/
def wordEvent (H : Finset (Fin N)) (R : Fin N → Finset (Fin N)) : Set (Perm (Fin N)) :=
  {σ | ∀ k ∈ H, σ k ∈ R k}

theorem word_error (H : Finset (Fin N)) (R : Fin N → Finset (Fin N))
    (hH : ∀ a ∉ H, ∀ k ∈ H, a < k) (k : Fin N) (hk : k ∈ H)
    (F : Fibres N ι) (c : ℝ) :
    let X := restrictTo (wordEvent H R) F
    let V := testLetter (R k) k F
    energy (partialStar (earlier k) k X - (c : ℂ) • X) ≤
      4 * energy (starAction k V - (c : ℂ) • V) + 6 * (H.card : ℝ)^2 * energy F := by
  intro X V
  let s := univ \ H
  let Q := wordEvent (H.erase k) R
  have hs : s ⊆ earlier k := fun a ha =>
    mem_filter.mpr ⟨mem_univ _,hH a (mem_sdiff.mp ha).2 k hk⟩
  have mask : X = restrictTo Q V := by
    funext σ
    have e : σ ∈ wordEvent H R ↔ σ ∈ Q ∧ σ k ∈ R k := by
      exact ⟨fun h => ⟨fun a ha => h a (mem_erase.mp ha).2,h k hk⟩, fun h a ha => by
        by_cases he : a = k
        · exact he.symm ▸ h.2
        · exact h.1 a (mem_erase.mpr ⟨he,ha⟩)⟩
    simp only [X,V,restrictTo,testLetter,e]
    split_ifs <;> first | rfl | tauto
  have hq : ∀ a ∈ s, ∀ σ, σ * swap a k ∈ Q ↔ σ ∈ Q := by
    intro a ha σ
    have he (j) (hj : j ∈ H.erase k) : (σ * swap a k) j = σ j := by
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne _ (mem_erase.mp hj).1]
      exact fun he => (mem_sdiff.mp ha).2 (he ▸ (mem_erase.mp hj).2)
    exact ⟨fun h j hj => he j hj ▸ h j hj,fun h j hj => by rw [he j hj]; exact h j hj⟩
  have he := restrict_partial Q s k (by simp [s,hk]) hq V (c : ℂ)
  rw [← mask] at he
  have bound (T : Finset (Fin N)) (Y : Fibres N ι) (hy : energy Y ≤ energy F) :
      (((T \ s).card : ℝ)^2 * energy Y) ≤ (H.card : ℝ)^2 * energy F := by
    have sub : T \ s ⊆ H := by
      intro a ha
      by_contra hn
      exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card sub) 2)
      hy (pairing_nonneg Y) (sq_nonneg _)
  have single : V = restrictTo {σ | σ k ∈ R k} F := by
    funext σ
    simp [V,testLetter,restrictTo]
  have bv := bound (univ.erase k) V (by rw [single]; exact restrict_energy _ _)
  have bx := (partial_energy (earlier k \ s) k X).trans
    (bound (earlier k) X (restrict_energy _ F))
  have eq : partialStar (earlier k) k X - (c : ℂ) • X =
      (partialStar s k X - (c : ℂ) • X) - (-partialStar (earlier k \ s) k X) := by
    have e : partialStar (earlier k) k X =
        partialStar (earlier k \ s) k X + partialStar s k X := by
      funext σ
      simp only [Pi.add_apply,partialStar,sum_sdiff hs]
    rw [e]
    abel
  rw [eq]
  refine (energy_sub_le _ _).trans ?_
  have en (Y : Fibres N ι) : energy (-Y) = energy Y := by simp [energy_sq]
  rw [en]
  linarith


/-- Finite transfer to one actual tableau for all positions in a suffix.
The test vector G may already carry a projection. Only the overlap with
the specified word is required. No commutation of that word with the
Jucys-Murphy family is assumed. -/
theorem word_joint_support (H : Finset (Fin N)) (R : Fin N → Finset (Fin N))
    (hH : ∀ a ∉ H, ∀ k ∈ H, a < k) (F G : Fibres N ι) (c : Fin N → ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hover : η ≤ ‖pairing (restrictTo (wordEvent H R) F) G‖) (hg : energy G ≤ 1)
    (herr : (∑ k : H, let V := testLetter (R k) k F
      4 * energy (starAction k V - (c k : ℂ) • V) + 6 * (H.card : ℝ)^2 * energy F)
      < δ^2 * η^2) :
    ∃ b : MatIdx N × ι, coeff (restrictTo (wordEvent H R) F) b ≠ 0 ∧ coeff G b ≠ 0 ∧
      ∀ k ∈ H, |boxContent k b.1 - c k| < δ := by
  let X := restrictTo (wordEvent H R) F
  have he : ∑ k : H, ∑ b : MatIdx N × ι, |boxContent k b.1 - c k|^2 * ‖coeff X b‖^2
      < δ^2 * η^2 := by
    refine lt_of_le_of_lt (sum_le_sum fun k _ => ?_) herr
    rw [coeff_error]
    exact word_error H R hH k k.property F (c k)
  obtain ⟨b,hx,hy,hb⟩ := joint_support (coeff X) (coeff G)
    (fun (k : H) (b : MatIdx N × ι) => boxContent k b.1 - c k) hη
    (by rw [coeff_pairing]; exact hover) (by rw [coeff_energy]; exact hg) he
  rw [abs_of_pos hδ] at hb
  exact ⟨b,hx,hy,fun k hk => hb ⟨k,hk⟩⟩

end SecantCubic.SignedModel
