import KellerOssermanLevels

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem koCubicTail_tendsto_zero (F : ℝ→ℝ) : Tendsto (koCubicTail F) atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ=>∫ s in Ici t,(koDensity F s)^3) atTop (𝓝 0)
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_integral_Ioi_zero tendsto_id

theorem koCubicTail_interval_difference (F : ℝ→ℝ) (T a b : ℝ) (hTa : T≤a) (hab : a≤b)
    (hI : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume) :
    koCubicTail F a-koCubicTail F b=∫ x in Icc a b,(koDensity F x)^3 := by
  have ha : IntegrableOn (fun t=>(koDensity F t)^3) (Ioi a) volume :=
    hI.mono_set (fun x hx=>hTa.trans hx.le)
  have hb : IntegrableOn (fun t=>(koDensity F t)^3) (Ioi b) volume :=
    ha.mono_set (Ioi_subset_Ioi hab)
  have h := intervalIntegral.integral_interval_add_Ioi ha hb
  unfold koCubicTail
  rw [integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_of_le hab] at h
  linarith

theorem koCubic_interval_upper (F : ℝ→ℝ) (T a b v : ℝ)
    (hTa : T≤a) (hab : a≤b) (hv : 0<v) (hFa : F a=v^2)
    (hF : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume) :
    koCubicTail F a-koCubicTail F b≤(b-a)/v^3 := by
  have hlow : ∀ x∈Icc a b,(koDensity F x)^3≤v⁻¹^3 := by
    intro x hx
    have hh := koDensity_antitoneOn F T hF hpos hTa (hTa.trans hx.1) hx.1
    have he : koDensity F a=v⁻¹ := by unfold koDensity; rw [hFa,Real.sqrt_sq hv.le]
    rw [he] at hh
    exact pow_le_pow_left₀ (koDensity_nonneg F x) hh _
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top).ne
  have hsub : Icc a b⊆Ici T := fun x hx=>hTa.trans hx.1
  have h := setIntegral_mono_on (hI.mono_set hsub) (integrable_const (v⁻¹^3)) measurableSet_Icc hlow
  rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  rw [koCubicTail_interval_difference F T a b hTa hab hI]
  simpa only [div_eq_mul_inv,inv_pow] using h

/-- At each arbitrarily late dyadic tail record the cubic KO tail is
    controlled by that one local width, uniformly over plateaus and
    arbitrary primitive growth. -/
theorem ko_dyadic_record_cubic_bound (F : ℝ→ℝ) (T a : ℝ) (ha : 0<a)
    (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (fun t=>(koDensity F t)^3) (Ici T) volume)
    (y : ℕ→ℝ) (hy : ∀ m,T≤y m) (hFy : ∀ m,F (y m)=(a*(2:ℝ)^m)^2)
    (hinc : StrictMono y) (hlim : Tendsto y atTop atTop)
    (m : ℕ) (hrec : ∀ l≥m,(y (l+1)-y l)/(a*(2:ℝ)^l)≤(y (m+1)-y m)/(a*(2:ℝ)^m)) :
    koCubicTail F (y m)≤(4/3:ℝ)*(y (m+1)-y m)/(a*(2:ℝ)^m)^3 := by
  let b := (y (m+1)-y m)/(a*(2:ℝ)^m)
  let B := b/(a*(2:ℝ)^m)^2
  have hB : 0≤B := by
    unfold B b
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (hinc.monotone (Nat.le_succ m))) (by positivity)) (by positivity)
  have hs : ∀ k : ℕ,koCubicTail F (y (m+k))-koCubicTail F (y (m+k+1))≤B*(1/4:ℝ)^k := by
    intro k
    have hh := koCubic_interval_upper F T (y (m+k)) (y (m+k+1)) (a*(2:ℝ)^(m+k))
      (hy _) (hinc.monotone (Nat.le_succ _)) (by positivity) (hFy _) hmono hpos hI
    have hr := hrec (m+k) (Nat.le_add_right _ _)
    change (y (m+k+1)-y (m+k))/(a*(2:ℝ)^(m+k))≤b at hr
    refine hh.trans ?_
    calc
      _ = ((y (m+k+1)-y (m+k))/(a*(2:ℝ)^(m+k)))/(a*(2:ℝ)^(m+k))^2 := by
        field_simp [ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
      _ ≤ b/(a*(2:ℝ)^(m+k))^2 := div_le_div_of_nonneg_right hr (by positivity)
      _ = B*(1/4:ℝ)^k := by
        unfold B
        rw [pow_add]
        have he : (1/4:ℝ)^k=(((2:ℝ)^k)^2)⁻¹ := by
          rw [←pow_mul,Nat.mul_comm k 2,pow_mul,show (2:ℝ)^2=4 by norm_num,←inv_pow]
          norm_num
        rw [he]
        field_simp [ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
  have ht : ∀ k : ℕ,koCubicTail F (y m)≤
      koCubicTail F (y (m+k))+(4/3:ℝ)*B*(1-(1/4:ℝ)^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hs k
      rw [pow_succ]
      change koCubicTail F (y m)≤koCubicTail F (y (m+k+1))+(4/3:ℝ)*B*(1-(1/4:ℝ)^k*(1/4))
      linarith only [ih,h]
  have hpow : Tendsto (fun k : ℕ=>(1/4:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim' : Tendsto (fun k : ℕ=>y (m+k)) atTop atTop := by
    apply hlim.comp
    exact tendsto_atTop_mono (fun k=>Nat.le_add_left k m) tendsto_id
  have hzero := (koCubicTail_tendsto_zero F).comp hlim'
  have hend : Tendsto (fun k : ℕ=>koCubicTail F (y (m+k))+(4/3:ℝ)*B*(1-(1/4:ℝ)^k)) atTop (𝓝 ((4/3:ℝ)*B)) := by
    have h1 : Tendsto (fun k : ℕ=>1-(1/4:ℝ)^k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hpow
    have h2 : Tendsto (fun k : ℕ=>(4/3:ℝ)*B*(1-(1/4:ℝ)^k)) atTop (𝓝 ((4/3:ℝ)*B)) := by
      simpa using (tendsto_const_nhds (x:=((4/3:ℝ)*B))).mul h1
    simpa using hzero.add h2
  have hf := ge_of_tendsto hend (Filter.Eventually.of_forall ht)
  refine hf.trans_eq ?_
  unfold B b
  field_simp [ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]

end Brezis.RadialEnergy

