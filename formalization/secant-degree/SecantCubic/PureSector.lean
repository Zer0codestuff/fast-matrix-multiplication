import SecantCubic.SlotSource

/-!
# Pure and incoherent sectors of a common mixture
-/
noncomputable section
namespace SecantCubic.QuantumDeFinetti
open Finset Matrix Filter Topology MeasureTheory
open scoped Classical ComplexOrder

variable {α : Type}

namespace Kernel

theorem psd (x : SubStateSpace α) {I : Type} [Fintype I] (f : I → α) :
    (Matrix.of fun i j => x.val (f i,f j)).PosSemidef :=
  (x.property.1 (univ.image f)).submatrix (fun i => ⟨f i,mem_image_of_mem _ (mem_univ i)⟩)

theorem herm (x : SubStateSpace α) (a b : α) : star (x.val (a,b)) = x.val (b,a) :=
  (psd x ![a,b]).isHermitian.apply 1 0

theorem diag (x : SubStateSpace α) (a : α) : 0 ≤ x.val (a,a) :=
  (psd x ![a]).diag_nonneg (i := 0)

theorem minor (x : SubStateSpace α) (a b : α) :
    0 ≤ x.val (a,a) * x.val (b,b) - x.val (a,b) * x.val (b,a) := by
  have h := (psd x ![a,b]).det_nonneg
  rw [det_fin_two] at h
  exact h

theorem column (x : SubStateSpace α) (p j i : α)
    (h : x.val (p,p) * x.val (j,j) = x.val (p,j) * x.val (j,p)) :
    x.val (i,p) * x.val (p,j) = x.val (i,j) * x.val (p,p) := by
  let A := Matrix.of fun a b : Fin 3 => x.val (![p,j,i] a,![p,j,i] b)
  let v := ![x.val (p,j),-x.val (p,p),(0 : ℂ)]
  have hv : star v ⬝ᵥ (A *ᵥ v) = 0 := by
    simp [dotProduct,Matrix.mulVec,A,v,Fin.sum_univ_succ]
    rw [mul_comm (x.val (j,p)),← h]
    ring
  have hz : A *ᵥ v = 0 := (psd x ![p,j,i]).dotProduct_mulVec_zero_iff.mp hv
  apply sub_eq_zero.mp
  simpa [Matrix.mulVec,dotProduct,A,v,Fin.sum_univ_succ,sub_eq_add_neg] using congrFun hz 2

theorem pure (x : SubStateSpace α) (P : α → Prop)
    (he : ∀ a b, P a → P b → x.val (a,a) * x.val (b,b) = x.val (a,b) * x.val (b,a)) :
    ∃ v : α → ℂ, ∀ a b, P a → P b → x.val (a,b) = v a * star (v b) := by
  by_cases hp : ∃ p, P p ∧ x.val (p,p) ≠ 0
  · obtain ⟨p,hp,hn⟩ := hp
    let r : ℂ := Real.sqrt (x.val (p,p)).re
    have hs : star r = r := by simp [r]
    have hr : r * r = x.val (p,p) := by
      have h := Complex.nonneg_iff.mp (diag x p)
      rw [← sq]
      simp only [r,← Complex.ofReal_pow,Real.sq_sqrt h.1]
      exact Complex.ext rfl h.2
    refine ⟨fun i => x.val (i,p) / r, fun i j hi hj => ?_⟩
    rw [star_div₀,herm,hs,div_mul_div_comm,hr,column x p j i (he p j hp hj),mul_div_cancel_right₀ _ hn]
  · push Not at hp
    refine ⟨fun _ => 0, fun i j hi hj => ?_⟩
    have h := he i j hi hj
    rw [hp i hi,zero_mul,← herm x i j] at h
    simpa using (mul_eq_zero.mp h.symm)

theorem support_zero {μ : Measure (SubStateSpace α)} [IsProbabilityMeasure μ]
    {f : SubStateSpace α → ℂ} (hc : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (hz : (∫ y, f y ∂μ) = 0) {x : SubStateSpace α} (hx : x ∈ topSupport μ) :
    f x = 0 := by
  have hr : (∫ y, (f y).re ∂μ) = (∫ y, f y ∂μ).re :=
    integral_re (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hz,Complex.zero_re] at hr
  obtain ⟨hle,him⟩ := Complex.nonneg_iff.mp (hn x)
  refine Complex.ext (hle.eq_or_lt.resolve_right (fun hp => ?_)).symm him.symm
  exact (integral_pos_of_support_point μ (Complex.continuous_re.comp hc)
    (fun y => (Complex.nonneg_iff.mp (hn y)).1) hx hp).ne' hr

theorem cont (a b : α) : Continuous (fun x : SubStateSpace α => x.val (a,b)) :=
  (continuous_apply (a,b)).comp continuous_subtypeVal

end Kernel

namespace Source
variable {M : ℕ → ℕ} (D : ∀ j, Source α (M j))

def sample (j : ℕ) {b : ℕ} (w v : Fin b → α) : ℂ :=
  if hb : b ≤ M j then (D j).coefficient hb w v else 0

def Law (φ : ℕ → ℕ) (μ : Measure (SubStateSpace α)) : Prop :=
  ∀ b (w v : Fin b → α), Tendsto (fun j => sample D (φ j) w v)
    atTop (𝓝 (∫ x : SubStateSpace α, ∏ r, x.val (w r,v r) ∂μ))

variable {D} {φ : ℕ → ℕ} {μ : Measure (SubStateSpace α)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem Law.two (H : Law D φ μ) (a b c d : α) :
    Tendsto (fun j => sample D (φ j) ![a,c] ![b,d]) atTop
      (𝓝 (∫ x : SubStateSpace α, x.val (a,b) * x.val (c,d) ∂μ)) := by
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    H 2 ![a,c] ![b,d]

theorem Law.separate (H : Law D φ μ) {a b : α}
    (hz : Tendsto (fun j => sample D (φ j) ![a,b] ![b,a]) atTop (𝓝 0))
    {x : SubStateSpace α} (hx : x ∈ topSupport μ) : x.val (a,b) = 0 := by
  have hn (y : SubStateSpace α) : 0 ≤ y.val (a,b) * y.val (b,a) := by
    rw [← Kernel.herm y a b]
    exact mul_star_self_nonneg _
  have he := Kernel.support_zero ((Kernel.cont a b).mul (Kernel.cont b a))
    hn (tendsto_nhds_unique (H.two a b b a) hz) hx
  change x.val (a,b) * x.val (b,a) = 0 at he
  rw [← Kernel.herm x a b] at he
  simpa using mul_eq_zero.mp he

theorem Law.pure (H : Law D φ μ) (P : α → Prop)
    (hs : ∀ a b, P a → P b → Tendsto (fun j =>
      sample D (φ j) ![a,b] ![a,b] - sample D (φ j) ![a,b] ![b,a]) atTop (𝓝 0))
    {x : SubStateSpace α} (hx : x ∈ topSupport μ) :
    ∃ v : α → ℂ, ∀ a b, P a → P b → x.val (a,b) = v a * star (v b) := by
  apply Kernel.pure
  intro a b ha hb
  have he := tendsto_nhds_unique ((H.two a a b b).sub (H.two a b b a)) (hs a b ha hb)
  have hc : Continuous (fun x : SubStateSpace α => x.val (a,a) * x.val (b,b)) := (Kernel.cont a a).mul (Kernel.cont b b)
  have hd : Continuous (fun x : SubStateSpace α => x.val (a,b) * x.val (b,a)) := (Kernel.cont a b).mul (Kernel.cont b a)
  rw [← integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at he
  exact sub_eq_zero.mp (Kernel.support_zero (hc.sub hd) (fun y => Kernel.minor y a b) he hx)

end Source
end SecantCubic.QuantumDeFinetti
