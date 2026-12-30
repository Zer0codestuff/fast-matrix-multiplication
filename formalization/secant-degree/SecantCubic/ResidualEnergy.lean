import SecantCubic.SignedInteractions

/-!
# Residual position estimates

Compute the outgoing part at a residual mark by summing first over the
ordinary strip. Its one-position identity collapses every off-diagonal
term to a single residual transposition. The part inside the residual
prefix is controlled by the subset star bound.
-/
noncomputable section
namespace SecantCubic.SignedModel
open Equiv Finset YD YoungOrth YoungRep Matrix
open scoped Classical ComplexOrder

variable {N h r : ℕ} {ι : Type} [Fintype ι]

theorem exchange_norm (a b : Fin N) (F : Fibres N ι) :
    pairing (exchange a b F) (exchange a b F) = pairing F F :=
  Fintype.sum_equiv (Equiv.mulLeft (swap a b)) _ _ fun _ => rfl

theorem exchange_le (a b : Fin N) (F : Fibres N ι) (hn : pairing F F = 1)
    (e : ℂ) (he : e * e = 1) (hs : star e = e) :
    (pairing F (e • exchange a b F)).re ≤ 1 := by
  let G := exchange a b F
  have hh : pairing G F = pairing F G := by simpa [cross,G] using cross_adjoint {a} b F F
  have hg : pairing G G = 1 := (exchange_norm a b F).trans hn
  have hp := pairing_nonneg (F - e • G)
  have heq : pairing (F - e • G) (F - e • G) =
      pairing F F - e * pairing G F - (e * pairing F G - (star e * e) * pairing G G) := by
    conv_rhs => lhs; rhs; lhs; rw [← hs]
    simp only [pairing,Pi.sub_apply,Pi.smul_apply,star_sub,star_smul,
      sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,mul_sub,hs]
  rw [heq,hn,hg,hs,he,hh,mul_one] at hp
  rw [pairing_scale]
  change (e * pairing F G).re ≤ 1
  simp only [Complex.sub_re,Complex.one_re] at hp
  linarith

omit [Fintype ι] in
private theorem cross_square (D L : Finset (Fin N)) (hd : Disjoint D L)
    (F : Fibres N ι) (e : ℂ) (hf : ∀ a ∈ D, cross L a F = e • F) :
    ∑ b ∈ L, cross D b (cross D b F) =
      ∑ a ∈ D, (L.card • F + ∑ c ∈ D.erase a, e • exchange c a F) := by
  have off (a) (ha : a ∈ D) (c) (hc : c ∈ D.erase a) :
      ∑ b ∈ L, exchange a b (exchange c b F) = e • exchange c a F := by
    funext σ
    have hh := congrFun (hf a ha) (swap c a * σ)
    rw [Finset.sum_apply]
    have hr : e • exchange c a F σ = cross L a F (swap c a * σ) := hh.symm
    rw [Pi.smul_apply,hr,cross,Finset.sum_apply]
    refine sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun eq => disjoint_left.mp hd ha (eq.symm ▸ hb)
    have hcb : c ≠ b := fun eq => disjoint_left.mp hd (mem_erase.mp hc).2 (eq.symm ▸ hb)
    have hca := (mem_erase.mp hc).1
    have hx : swap c b * swap a b = swap b a * swap c a := by
      ext t
      simp only [Perm.mul_apply,swap_apply_def]
      split_ifs <;> simp_all
    simp only [exchange,← mul_assoc,hx]
  have sq (b) : cross D b (cross D b F) =
      ∑ a ∈ D, ∑ c ∈ D, exchange a b (exchange c b F) := by
    funext σ
    simp only [cross,Finset.sum_apply,exchange]
  simp_rw [sq]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,← add_sum_erase D _ ha, sum_congr rfl (off a ha)]
  congr 1
  have hh (b) : exchange a b (exchange a b F) = F := by
    funext σ
    have eq : swap a b * swap a b = (1 : Perm (Fin N)) := Equiv.ext fun t => swap_apply_self _ _ t
    simp [exchange,← mul_assoc,eq]
  simp only [hh,sum_const]

theorem reverse_energy (D L : Finset (Fin N)) (hd : Disjoint D L)
    (F : Fibres N ι) (hn : pairing F F = 1)
    (e : ℂ) (he : e * e = 1) (hs : star e = e)
    (hf : ∀ a ∈ D, cross L a F = e • F) :
    ∑ b ∈ L, (pairing (cross D b F) (cross D b F)).re ≤ (N : ℝ)^2 := by
  simp_rw [cross_adjoint D _ F]
  rw [← Complex.re_sum,← pairing_sum,cross_square D L hd F e hf,pairing_sum,Complex.re_sum]
  have hcard : D.card + L.card ≤ N := by
    rw [← card_union_of_disjoint hd]; simpa using card_le_univ (D ∪ L)
  refine le_trans (sum_le_sum (g := fun _ => (N : ℝ)) fun a ha => ?_) ?_
  · rw [pairing_add,← Nat.cast_smul_eq_nsmul ℂ,pairing_scale,hn,mul_one,pairing_sum,
      Complex.add_re,Complex.natCast_re,Complex.re_sum]
    refine le_trans (add_le_add le_rfl (sum_le_sum (g := fun _ => (1 : ℝ))
      fun c _ => exchange_le c a F hn e he hs)) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show L.card + (D.erase a).card ≤ N by have : (D.erase a).card ≤ D.card := card_erase_le; omega)
  · rw [sum_const,nsmul_eq_mul,sq]
    gcongr; omega


def energy (F : Fibres N ι) : ℝ := (pairing F F).re

theorem star_total (D : Finset (Fin N)) (F : Fibres N ι) :
    ∑ t, energy (starAction t (testLetter D t F)) =
      ∑ b, energy (cross (D.erase b) b F) := by
  simp only [energy,pairing,Complex.re_sum,star_test_all]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun σ _ => Fintype.sum_equiv σ _ _ fun _ => rfl

theorem TransitiveAt.star_eq {F : Fibres N ι} {t : Fin N} (ht : TransitiveAt F t) (D : Finset (Fin N))
    (j : Fin N) : energy (starAction j (testLetter D j F)) = energy (starAction t (testLetter D t F)) := by
  obtain ⟨π,U,hπ,hu,hf⟩ := ht j
  have he (σ) : starAction t (testLetter D t F) (σ * π) = U (starAction j (testLetter D j F) σ) := by
    simp only [star_test_all,Perm.mul_apply,hπ,cross,Finset.sum_apply,exchange,← mul_assoc,hf,map_sum]
  unfold energy pairing
  apply congrArg Complex.re
  exact Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => by simp only [Equiv.coe_mulRight,he,hu]

namespace SignedFrame
variable {μ : YDiag N} {τ : YDiag r} (P : SignedFrame μ h (2*h) τ)

omit [Fintype ι] in
theorem bundle_star_sum (x : ι → SYT μ.1 → ℂ) (l : Fin (2*h))
    (a : Fin N) (ha : a ∈ labels μ h none) :
    cross (block μ h l.val) a (P.bundle x) = (-eps h l.val) • P.bundle x := by
  have hh := P.star_sum _ l.isLt a (later_label μ (l := l) (u := none) trivial ha)
  funext σ p
  have hc := congrArg (fun M => (M * YoungRep.yMatN μ σ) *ᵥ x p.1) hh
  simp only [Matrix.sum_mul,Matrix.smul_mul,sum_mulVec,smul_mulVec,Matrix.mul_assoc,← yMatN_mul] at hc
  simpa only [cross,Finset.sum_apply,exchange,Pi.smul_apply,bundle,orbit] using congrFun hc p.2

omit [Fintype ι] in
theorem bundle_prefix (x : ι → SYT μ.1 → ℂ) (hr : r ≤ N)
    (j : Fin r) (σ : Perm (Fin N)) (i : ι) :
    (fun T => cross ((segment N 0 r).erase (Fin.castLE hr j)) (Fin.castLE hr j) (P.bundle x) σ (i,T)) =
      (∑ a ∈ univ.erase j, yMatN τ (swap a j)) *ᵥ orbit μ P.B (x i) σ := by
  funext T
  simp only [cross,Finset.sum_apply,sum_mulVec]
  symm
  refine sum_bij (fun a _ => Fin.castLE hr a) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp ha).1 (Fin.ext (congrArg (fun z : Fin N => z.val) e)),
      (mem_segment _).mpr ⟨Nat.zero_le _,a.isLt⟩⟩
  · intro a _ b _ he; exact Fin.ext (congrArg (fun z : Fin N => z.val) he)
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    let b : Fin r := ⟨a.val,((mem_segment a).mp ha).2⟩
    exact ⟨b,mem_erase.mpr ⟨fun e => hne (congrArg (Fin.castLE hr) e),mem_univ _⟩,rfl⟩
  · intro a ha
    simp only [exchange,bundle,orbit,yMatN_mul,← Matrix.mul_assoc,P.residual,mulVec_mulVec]


private theorem energy_bundle (G : Fibres N (ι × SYT τ.1)) :
    energy G = ∑ σ, ∑ i, ∑ T, Complex.normSq (G σ (i,T)) := by
  simp only [energy,pairing,dotProduct,Fintype.sum_prod_type,Pi.star_apply,Complex.star_def,
    Complex.re_sum,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem prefix_energy (x : ι → SYT μ.1 → ℂ) (hr : r ≤ N)
    (hn : pairing (P.bundle x) (P.bundle x) = 1) (b : Fin N) (hb : b ∈ segment N 0 r) :
    energy (cross ((segment N 0 r).erase b) b (P.bundle x)) ≤
      (max (height τ.1 : ℝ) (width τ.1 : ℝ)) ^ 2 := by
  let j : Fin r := ⟨b.val,((mem_segment b).mp hb).2⟩
  let C := (max (height τ.1 : ℝ) (width τ.1 : ℝ)) ^ 2
  have he : energy (P.bundle x) = 1 := by rw [energy,hn,Complex.one_re]
  refine le_trans (b := C * energy (P.bundle x)) ?_ (by rw [he,mul_one])
  rw [energy_bundle,energy_bundle,Finset.mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 := YoungIdem.subset_star_norm_sq_le τ (univ.erase j) j (notMem_erase _ _) (orbit μ P.B (x i) σ)
  rw [← P.bundle_prefix x hr j σ i] at h0
  exact h0

theorem residual_total (x : ι → SYT μ.1 → ℂ) (hr : r = sizeAt μ.1 h (2*h))
    (hn : pairing (P.bundle x) (P.bundle x) = 1) :
    ∑ t, energy (starAction t (testLetter (labels μ h none) t (P.bundle x))) ≤
      (r : ℝ) * (max (height τ.1 : ℝ) (width τ.1 : ℝ)) ^ 2 + (2 * h : ℝ) * N^2 := by
  rw [star_total]
  conv_lhs => arg 1; rw [← labels_biUnion μ h]
  rw [sum_biUnion (labels_pairwise μ h),Fintype.sum_option]
  apply add_le_add
  · have hs : labels μ h none = segment N 0 r := by rw [hr]; rfl
    have hr' : r ≤ N := hr.trans_le (size_le μ h (2*h))
    rw [hs]
    refine le_trans (sum_le_sum (fun b hb => P.prefix_energy x hr' hn b hb)) ?_
    rw [sum_const,segment_card (Nat.zero_le _) hr',Nat.sub_zero,nsmul_eq_mul]
  · refine le_trans (sum_le_sum (g := fun _ => (N : ℝ)^2) fun l _ => ?_) ?_
    · have hd := (labels_disjoint μ l none (by simp)).symm
      have hh := reverse_energy _ _ hd (P.bundle x) hn (-eps h l.val)
        (by unfold eps; split <;> simp) (by unfold eps; split <;> simp) (P.bundle_star_sum x l)
      refine le_trans (le_of_eq ?_) hh
      refine sum_congr rfl fun b hb => ?_
      rw [erase_eq_of_notMem (show b ∉ labels μ h none from fun h' => disjoint_left.mp hd h' hb)]
      rfl
    · simp [nsmul_eq_mul]

theorem residual_bound (x : ι → SYT μ.1 → ℂ) (t : Fin N) (hr : r = sizeAt μ.1 h (2*h))
    (hn : pairing (P.bundle x) (P.bundle x) = 1) (hs : TransitiveAt (P.bundle x) t) :
    energy (starAction t (testLetter (labels μ h none) t (P.bundle x))) ≤
      (max (height τ.1 : ℝ) (width τ.1 : ℝ)) ^ 2 + 2 * h * (N : ℝ) := by
  have H := P.residual_total x hr hn
  simp only [hs.star_eq (labels μ h none),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have hr' : (r : ℝ) ≤ N := by exact_mod_cast hr.trans_le (size_le μ h (2*h))
  have hp := Nat.zero_lt_of_lt t.isLt
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  rw [mul_add,mul_left_comm (N : ℝ) (2 * h : ℝ),← sq]
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_right hr' (sq_nonneg _)) le_rfl)

end SignedFrame

open Filter Topology

/-- At the final peeling stage the residual mark has vanishing normalized
star energy. This avoids subtraction of two limiting content moments. -/
theorem residual_limit {n p k : ℕ → ℕ} {I : ℕ → Type} [∀ j, Fintype (I j)]
    (μ : ∀ j, YDiag (n j))
    (P : ∀ j, SignedFrame (μ j) (k j) (2*k j) (stage (μ j).1 (k j) (2*k j)))
    (x : ∀ j, I j → SYT (μ j).1 → ℂ) (t : ∀ j, Fin (n j))
    (hn : ∀ j, n j ≤ 3 * p j)
    (hu : Tendsto k atTop atTop)
    (hk : Tendsto (fun j => (k j : ℝ) / p j) atTop (𝓝 0))
    (hf : ∀ j, ∑ i, star (x j i) ⬝ᵥ x j i = 1)
    (ht : ∀ j, TransitiveAt ((P j).bundle (x j)) (t j)) :
    Tendsto (fun j => energy (starAction (t j) (testLetter (labels (μ j) (k j) none) (t j)
      ((P j).bundle (x j)))) / (p j : ℝ)^2) atTop (𝓝 0) := by
  have hi : Tendsto (fun j => 3 / ((k j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      (tendsto_natCast_atTop_atTop.comp hu))
  have hlim : Tendsto (fun j => (3 / ((k j : ℝ) + 1))^2 + 6 * ((k j : ℝ) / p j)) atTop (𝓝 0) := by
    simpa using (hi.pow 2).add (hk.const_mul 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => div_nonneg (pairing_nonneg _) (sq_nonneg _)) ?_
  intro j
  have hj : 0 < p j := by have := (t j).isLt; have := hn j; omega
  have hj' : 0 < (p j : ℝ) := by exact_mod_cast hj
  have htot := (P j).residual_bound (x j) (t j) rfl
    (((P j).bundle_isometry _ _).trans (hf j)) (ht j)
  have hc : (n j : ℝ) ≤ 3 * p j := by exact_mod_cast hn j
  let τ := peelDiag (μ j).1 (k j) (2*k j)
  have hw : max (height τ : ℝ) (width τ : ℝ) ≤ 3 * p j / ((k j : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < (k j : ℝ) + 1)).mpr
    have hh := max_le (peelRes_height_le (μ j).1 (k j)) (peelRes_width_le (μ j).1 (k j))
    rw [(μ j).2,Nat.le_div_iff_mul_le (by omega)] at hh
    exact_mod_cast (hh.trans (hn j))
  apply (div_le_iff₀ (by positivity : 0 < (p j : ℝ)^2)).mpr
  refine le_trans htot ?_
  calc
    _ ≤ (3 * (p j : ℝ) / ((k j : ℝ) + 1))^2 + 2 * k j * (3 * p j) :=
      add_le_add (pow_le_pow_left₀ (by positivity) hw _) (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by field_simp; ring


private theorem energy_cauchy {J : Type} [Fintype J] (v : J → Fibres N ι)
    (z : J → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    energy (∑ i, z i • v i) ≤ (Fintype.card J : ℝ) * ∑ i, energy (v i) := by
  have he (G : Fibres N ι) : energy G = ∑ σ, ∑ i, ‖G σ i‖^2 := by
    simp only [energy,pairing,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [he]
  rw [sum_comm (f := fun j σ => ∑ i, ‖v j σ i‖^2), Finset.mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_comm (f := fun j i => ‖v j σ i‖^2), Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hs : ‖∑ j, z j * v j σ i‖ ≤ ∑ j, ‖v j σ i‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hz j))
  refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1 : ℝ)) (fun j => ‖v j σ i‖)

/-- Retain the population in the finite error estimate before summing over
letters. This permits bounded coefficients chosen separately at each cutoff. -/
theorem weighted_error_bound {μ : YDiag N} {F : Fibres N ι} (H : SignedLaws μ h F)
    (hn : pairing F F = 1) (t : Fin N) (ht : TransitiveAt F t)
    (z : Fin (2*h) → ℂ) (hz : ∀ l, ‖z l‖ ≤ 1) :
    energy (∑ l, z l • starError μ h l F t) ≤
      (2 * h : ℝ) * ((2 * h + 1) * (2 * N)) := by
  refine (energy_cauchy (fun l => starError μ h l F t) z hz).trans ?_
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : ∑ l : Fin (2*h), (block μ h l.val).card ≤ N := by
    simp_rw [block_card]
    have hh := peelDiag_card_add_sum μ.1 h (2*h) le_rfl
    rw [μ.2] at hh
    exact le_of_eq_of_le rfl (le_trans (Nat.le_add_left _ _) hh.le)
  refine le_trans (sum_le_sum fun l _ =>
    H.error_bound hn l t (fun j => by rw [H.error_eq,H.error_eq,ht.outgoing_eq])) ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum]
  gcongr

theorem weighted_error_limit {n p k : ℕ → ℕ} {I : ℕ → Type} [∀ j, Fintype (I j)]
    (μ : ∀ j, YDiag (n j)) (F : ∀ j, Fibres (n j) (I j)) (t : ∀ j, Fin (n j))
    (z : ∀ j, Fin (2*k j) → ℂ) (hz : ∀ j l, ‖z j l‖ ≤ 1)
    (hn : ∀ j, n j ≤ 3 * p j)
    (hk : Tendsto (fun j => (k j : ℝ)^2 / p j) atTop (𝓝 0))
    (H : ∀ j, SignedLaws (μ j) (k j) (F j))
    (hf : ∀ j, pairing (F j) (F j) = 1) (ht : ∀ j, TransitiveAt (F j) (t j)) :
    Tendsto (fun j =>
      energy (∑ l, z j l • starError (μ j) (k j) l (F j) (t j)) / (p j : ℝ)^2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j => 36 * ((k j : ℝ)^2 / p j)) atTop (𝓝 0) := by
    simpa using hk.const_mul 36
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => div_nonneg (pairing_nonneg _) (sq_nonneg _)) ?_
  intro j
  have hj : 0 < p j := by have := (t j).isLt; have := hn j; omega
  have hj' : 0 < (p j : ℝ) := by exact_mod_cast hj
  have hn' : (n j : ℝ) ≤ 3 * p j := by exact_mod_cast hn j
  have hsq : (k j : ℝ) ≤ (k j : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  apply (div_le_iff₀ (by positivity : 0 < (p j : ℝ)^2)).mpr
  refine le_trans (weighted_error_bound (H j) (hf j) (t j) (ht j) _ (hz j)) ?_
  calc
    _ ≤ (2 * (k j : ℝ)) * ((2 * k j + 1) * (2 * (3 * p j))) := by gcongr
    _ ≤ 36 * (k j : ℝ)^2 * p j := by nlinarith [mul_le_mul_of_nonneg_right hsq hj'.le]
    _ = _ := by field_simp

end SecantCubic.SignedModel
