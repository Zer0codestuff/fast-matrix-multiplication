import BrezisPrelude

open MeasureTheory Set Filter Function
namespace Brezis

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The pointwise quadratic tail comparison used on a stopping cube. -/
theorem tail_square_comparison (z m : E) (t : ℝ)
    (hm : ‖m‖ ≤ t/4) (hz : t < ‖z‖) :
    ‖z‖^2 ≤ (16/9:ℝ)*‖z-m‖^2 := by
  have htriangle : ‖z‖ ≤ ‖z-m‖ + ‖m‖ := by
    calc
      ‖z‖ = ‖(z-m)+m‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h : ‖z‖ ≤ (4/3:ℝ)*‖z-m‖ := by linarith
  calc
    _ ≤ ((4/3:ℝ)*‖z-m‖)^2 := by gcongr
    _ = _ := by ring

/-- On one measurable cell, the tail energy is bounded by the quadratic
    oscillation on the entire cell. -/
theorem cell_tail_energy (μ : Measure X) (S : Set X) (b : X → E) (m : E) (t : ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet {x | t < ‖b x‖})
    (hm : ‖m‖ ≤ t/4) (hb : IntegrableOn (fun x => ‖b x‖^2) S μ)
    (hc : IntegrableOn (fun x => ‖b x-m‖^2) S μ) :
    (∫ x in S ∩ {x | t < ‖b x‖}, ‖b x‖^2 ∂μ) ≤
      (16/9:ℝ)*(∫ x in S, ‖b x-m‖^2 ∂μ) := by
  let T := S ∩ {x | t < ‖b x‖}
  have hsub : T ⊆ S := inter_subset_left
  have h1 : (∫ x in T, ‖b x‖^2 ∂μ) ≤ ∫ x in T, (16/9:ℝ)*‖b x-m‖^2 ∂μ := by
    apply setIntegral_mono_on (hb.mono_set hsub) ((hc.mono_set hsub).const_mul _) (hS.inter hT)
    intro x hx
    exact tail_square_comparison (b x) m t hm hx.2
  rw [integral_const_mul] at h1
  have h2 : (∫ x in T, ‖b x-m‖^2 ∂μ) ≤ ∫ x in S, ‖b x-m‖^2 ∂μ :=
    setIntegral_mono_set hc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- Countable disjoint stopping-cell summation: the two separate inputs are
    the variance bound per cell and the Jensen mass bound. Once a dyadic
    stopping cover is constructed, this yields the relative L² estimate (8). -/
theorem relative_tail_from_disjoint_cover (μ : Measure X) (Q : Set X) (S : ℕ → Set X)
    (b : X → E) (m : ℕ → E) (t D L : ℝ)
    (_hQ : MeasurableSet Q) (hS : ∀ i, MeasurableSet (S i))
    (hT : MeasurableSet {x | t < ‖b x‖})
    (hdis : Pairwise (Disjoint on S)) (hsub : ∀ i, S i ⊆ Q)
    (hcover : Q ∩ {x | t < ‖b x‖} ⊆ ⋃ i, S i)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hm : ∀ i, ‖m i‖ ≤ t/4)
    (hb : IntegrableOn (fun x => ‖b x‖^2) Q μ)
    (hc : ∀ i, IntegrableOn (fun x => ‖b x-m i‖^2) (S i) μ)
    (hvar : ∀ i, (∫ x in S i, ‖b x-m i‖^2 ∂μ) ≤ D*(μ.real (S i)))
    (hmass : ∀ i, μ.real (S i) ≤ L*(∫ x in S i, ‖b x‖^2 ∂μ)) :
    (∫ x in Q ∩ {x | t < ‖b x‖}, ‖b x‖^2 ∂μ) ≤
      (16/9:ℝ)*D*L*(∫ x in Q, ‖b x‖^2 ∂μ) := by
  let T := fun i => S i ∩ {x | t < ‖b x‖}
  have hTm : ∀ i, MeasurableSet (T i) := fun i => (hS i).inter hT
  have hTdis : Pairwise (Disjoint on T) := by
    intro i j hij
    exact (hdis hij).mono inter_subset_left inter_subset_left
  have hSu : (⋃ i, S i) ⊆ Q := iUnion_subset hsub
  have hTu : (⋃ i, T i) ⊆ Q := iUnion_subset (fun i => (inter_subset_left : T i ⊆ S i).trans (hsub i))
  have hEq : Q ∩ {x | t < ‖b x‖} = ⋃ i, T i := by
    ext x; constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
      exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hsub i hi.1, hi.2⟩
  have hpart : ∀ i, (∫ x in T i, ‖b x‖^2 ∂μ) ≤
        ((16/9:ℝ)*D*L)*(∫ x in S i, ‖b x‖^2 ∂μ) := by
    intro i
    calc
      _ ≤ (16/9:ℝ)*(∫ x in S i, ‖b x-m i‖^2 ∂μ) :=
        cell_tail_energy μ (S i) b (m i) t (hS i) hT (hm i) (hb.mono_set (hsub i)) (hc i)
      _ ≤ (16/9:ℝ)*(D*μ.real (S i)) := mul_le_mul_of_nonneg_left (hvar i) (by norm_num)
      _ ≤ (16/9:ℝ)*(D*(L*(∫ x in S i, ‖b x‖^2 ∂μ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass i) hD) (by norm_num)
      _ = _ := by ring
  have hsS := hasSum_integral_iUnion hS hdis (hb.mono_set hSu)
  have hsT := hasSum_integral_iUnion hTm hTdis (hb.mono_set hTu)
  rw [hEq, integral_iUnion hTm hTdis (hb.mono_set hTu)]
  calc
    _ ≤ ∑' i, ((16/9:ℝ)*D*L)*(∫ x in S i, ‖b x‖^2 ∂μ) :=
      Summable.tsum_le_tsum hpart hsT.summable (hsS.summable.mul_left _)
    _ = ((16/9:ℝ)*D*L)*(∫ x in ⋃ i, S i, ‖b x‖^2 ∂μ) := by
      rw [tsum_mul_left, hsS.tsum_eq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_mono_set hb (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hSu)

/-- The stopping-cell mass bound, proved directly by integrating
    (|b|−λ)^2≥0. No probabilistic or numerical assertion is used. -/
theorem stopping_mass_bound (μ : Measure X) (S : Set X) (b : X → E) (ell : ℝ)
    (hell : 0 < ell) (hfinite : μ S ≠ ⊤)
    (hb : IntegrableOn (fun x => ‖b x‖) S μ)
    (hbs : IntegrableOn (fun x => ‖b x‖^2) S μ)
    (hmean : ell*μ.real S ≤ ∫ x in S, ‖b x‖ ∂μ) :
    μ.real S ≤ (ell^2)⁻¹*(∫ x in S, ‖b x‖^2 ∂μ) := by
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfinite
  have hlin : IntegrableOn (fun x => (2*ell)*‖b x‖) S μ := hb.const_mul _
  have hconst : IntegrableOn (fun _ : X => ell^2) S μ := integrable_const _
  have hsub : Integrable (fun x => ‖b x‖^2-(2*ell)*‖b x‖) (μ.restrict S) := by
    change IntegrableOn ((fun x => ‖b x‖^2) - (fun x => (2*ell)*‖b x‖)) S μ
    exact hbs.sub hlin
  have hn : 0 ≤ ∫ x in S, (‖b x‖-ell)^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have heq : (∫ x in S, (‖b x‖-ell)^2 ∂μ) =
      (∫ x in S, ‖b x‖^2 ∂μ) - (2*ell)*(∫ x in S, ‖b x‖ ∂μ) + ell^2*μ.real S := by
    calc
      _ = ∫ x in S, (‖b x‖^2-(2*ell)*‖b x‖)+ell^2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
      _ = (∫ x in S, ‖b x‖^2-(2*ell)*‖b x‖ ∂μ) + (∫ _ in S, ell^2 ∂μ) :=
        integral_add hsub hconst
      _ = _ := by
        have hs : (∫ x in S, ‖b x‖^2-(2*ell)*‖b x‖ ∂μ) =
            (∫ x in S, ‖b x‖^2 ∂μ)-(∫ x in S, (2*ell)*‖b x‖ ∂μ) := integral_sub hbs hlin
        rw [hs, integral_const_mul, setIntegral_const]
        simp [smul_eq_mul, mul_comm]
  rw [heq] at hn
  have hm := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*ell by positivity)
  have hJ : ell^2*μ.real S ≤ ∫ x in S, ‖b x‖^2 ∂μ := by nlinarith
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : 0 < ell^2)).2
  simpa [mul_comm] using hJ

end Brezis
