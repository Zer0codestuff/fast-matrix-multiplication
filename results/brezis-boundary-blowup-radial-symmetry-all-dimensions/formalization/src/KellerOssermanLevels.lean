import KellerOssermanTail

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem ko_intermediate_level (F : ℝ→ℝ) (T Y : ℝ)
    (hF : Continuous F) (hlim : Tendsto F atTop atTop) (hY : F T≤Y) :
    ∃ t≥T,F t=Y := by
  obtain ⟨b,hb,hbY⟩ := (eventually_ge_atTop T).and (Filter.tendsto_atTop.mp hlim Y) |>.exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb hF.continuousOn ⟨hY,hbY⟩
  exact ⟨t,ht.1,he⟩

/-- Literal dyadic height levels for the actual primitive. The square of
    the chosen speeds is represented by (a*2^m)^2; no inverse is assumed
    when F has flat intervals. -/
theorem ko_dyadic_levels (F : ℝ→ℝ) (T : ℝ) (a : ℝ) (ha : 0<a)
    (hF : Continuous F) (hmono : MonotoneOn F (Ici T))
    (hlim : Tendsto F atTop atTop) (haT : F T≤a^2) :
    ∃ y : ℕ→ℝ,(∀ m,T≤y m) ∧ (∀ m,F (y m)=(a*(2:ℝ)^m)^2) ∧
      StrictMono y ∧ Tendsto y atTop atTop := by
  have hh : ∀ m : ℕ,∃ t≥T,F t=(a*(2:ℝ)^m)^2 := by
    intro m
    apply ko_intermediate_level F T _ hF hlim
    have h : a≤a*(2:ℝ)^m := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    exact haT.trans ((sq_le_sq₀ ha.le (by positivity)).mpr h)
  choose y hy hFy using hh
  have hinc : StrictMono y := by
    apply strictMono_nat_of_lt_succ
    intro m
    by_contra hn
    have hf := hmono (hy (m+1)) (hy m) (le_of_not_gt hn)
    rw [hFy (m+1),hFy m,pow_succ (2:ℝ) m] at hf
    have h := sq_pos_of_pos (show 0<a*(2:ℝ)^m by positivity)
    nlinarith
  refine ⟨y,hy,hFy,hinc,?_⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  let B := max b T
  have hpow : Tendsto (fun m : ℕ=>a*(2:ℝ)^m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop ha
  have hpos : 0<max 1 (F B+1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [Filter.tendsto_atTop.mp hpow (max 1 (F B+1))] with m hm
  by_contra hn
  have hyB : y m≤B := (le_of_not_ge hn).trans (le_max_left _ _)
  have hh := hmono (hy m) (show T≤B from le_max_right _ _) hyB
  rw [hFy] at hh
  have hh' : 1≤a*(2:ℝ)^m := (le_max_left _ _).trans hm
  have hh'' : F B+1≤a*(2:ℝ)^m := (le_max_right _ _).trans hm
  nlinarith

theorem ko_interval_lower (F : ℝ→ℝ) (T a b M : ℝ)
    (hTa : T≤a) (hab : a≤b) (hM : 0<M)
    (hpos : ∀ x≥T,0<F x)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hF : ∀ x∈Icc a b,F x≤M^2) :
    (b-a)/M≤koTail F a := by
  have hlow : ∀ x∈Icc a b,M⁻¹≤koDensity F x := by
    intro x hx
    unfold koDensity
    apply inv_anti₀ (Real.sqrt_pos.mpr (hpos x (hTa.trans hx.1)))
    exact (Real.sqrt_le_sqrt (hF x hx)).trans_eq (Real.sqrt_sq hM.le)
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top).ne
  have hsub : Icc a b⊆Ici T := fun x hx=>hTa.trans hx.1
  have h := setIntegral_mono_on (integrable_const M⁻¹) (hI.mono_set hsub) measurableSet_Icc hlow
  rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  exact (by simpa only [div_eq_mul_inv] using h : (b-a)/M≤_).trans (koDensity_integral_le_tail F T a b hTa hI)

theorem ko_dyadic_widths_zero (F : ℝ→ℝ) (T a : ℝ) (ha : 0<a)
    (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (y : ℕ→ℝ) (hy : ∀ m,T≤y m) (hFy : ∀ m,F (y m)=(a*(2:ℝ)^m)^2)
    (hinc : StrictMono y) (hlim : Tendsto y atTop atTop) :
    Tendsto (fun m=>(y (m+1)-y m)/(a*(2:ℝ)^m)) atTop (𝓝 0) := by
  have hwidth : ∀ m : ℕ,0≤(y (m+1)-y m)/(a*(2:ℝ)^m) :=
    fun m=>div_nonneg (sub_nonneg.mpr (hinc.monotone (Nat.le_succ m))) (by positivity)
  have hb : ∀ m : ℕ,(y (m+1)-y m)/(a*(2:ℝ)^m)≤2*koTail F (y m) := by
    intro m
    have h := ko_interval_lower F T (y m) (y (m+1)) (a*(2:ℝ)^(m+1)) (hy m)
      (hinc.monotone (Nat.le_succ m)) (by positivity) hpos hI (fun x hx=>by
        rw [←hFy]
        exact hmono ((hy m).trans hx.1) (hy _) hx.2)
    rw [pow_succ] at h
    have he : (y (m+1)-y m)/(a*(2:ℝ)^m)=2*((y (m+1)-y m)/(a*((2:ℝ)^m*2))) := by
      field_simp [ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
    rw [he]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun m=>2*koTail F (y m)) atTop (𝓝 0) from
      by simpa using tendsto_const_nhds.mul ((koTail_tendsto_zero F).comp hlim))
    hwidth hb

/-- Every positive sequence tending to zero has arbitrarily late
    tail records attaining the maximum of the whole later tail. -/
theorem late_tail_maximum (b : ℕ→ℝ) (hb : ∀ j,0<b j)
    (hlim : Tendsto b atTop (𝓝 0)) :
    ∀ n : ℕ,∃ m≥n,∀ l≥m,b l≤b m := by
  intro n
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (hb n)))
  let K := max n k
  have hK : n≤K := le_max_left _ _
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc n K) b (by
    exact ⟨n,Finset.mem_Icc.mpr ⟨le_rfl,hK⟩⟩)
  have hm' := Finset.mem_Icc.mp hm
  have hn : b n≤b m := hmax n (Finset.mem_Icc.mpr ⟨le_rfl,hK⟩)
  refine ⟨m,hm'.1,?_⟩
  intro l hl
  by_cases h : l≤K
  · exact hmax l (Finset.mem_Icc.mpr ⟨hm'.1.trans hl,h⟩)
  · exact (hk l ((le_max_right n k).trans (le_of_not_ge h))).le.trans hn

end Brezis.RadialEnergy

