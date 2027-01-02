import RadialHeightProfile

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Keller--Osserman forces the actual inverse-height energy deficit
    to be o(F). In particular the velocity is asymptotic to sqrt(2F). -/
theorem inverse_height_deficit_small (F R p g : ℝ→ℝ) (m : ℕ) (T S b : ℝ)
    (hb : 0<b) (hTS : T≤S) (hc : Continuous F)
    (hm : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hj : ∀ s≥S,b<R s ∧ 0<p s ∧ g s=F s-(p s)^2/2 ∧
        HasDerivAt g ((m:ℝ)/R s*p s) s) :
    ∀ ε>0,∀ᶠ s in atTop,|g s|≤ε*F s := by
  have hFlim := ko_primitive_tendsto F T hm hpos hI
  have hgm : MonotoneOn g (Ici S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici S)
      (fun t ht=>(hj t ht).2.2.2.continuousAt.continuousWithinAt)
    · intro t ht
      exact (hj t (interior_subset ht)).2.2.2.differentiableAt.differentiableWithinAt
    · intro t ht
      have hh := hj t (interior_subset ht)
      rw [hh.2.2.2.deriv]
      have hR : 0<R t := hb.trans hh.1
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hR.le) hh.2.1.le
  obtain ⟨A,hAS,hA⟩ := ((eventually_ge_atTop S).and (Filter.tendsto_atTop.mp hFlim (max 1 (-g S)))).exists
  have hAbP : ∀ s≥A,p s≤2*Real.sqrt (F s) := by
    intro s hs
    have hh := hj s (hAS.trans hs)
    have hgs := hgm (show S∈Ici S from mem_Ici.mpr le_rfl) (show s∈Ici S from hAS.trans hs) (hAS.trans hs)
    have hFa : F A≤F s := hm (hTS.trans hAS) (hTS.trans (hAS.trans hs)) hs
    have hFgs : -g S≤F s := (le_max_right _ _).trans (hA.trans hFa)
    have hFpos : 0<F s := hpos s (hTS.trans (hAS.trans hs))
    have hsq : (p s)^2≤(2*Real.sqrt (F s))^2 := by
      nlinarith [hh.2.2.1,Real.sq_sqrt hFpos.le]
    exact (sq_le_sq₀ hh.2.1.le (by positivity)).mp hsq
  let C := 1+2*(m:ℝ)/b
  have hC : 0<C := by dsimp [C]; positivity
  have hgd : ∀ s≥A,(m:ℝ)/R s*p s≤C*Real.sqrt (F s) := by
    intro s hs
    have hh := hj s (hAS.trans hs)
    have hRp := hb.trans hh.1
    have h1 := mul_le_mul
      (div_le_div_of_nonneg_left (show 0≤(m:ℝ) by positivity) hb hh.1.le)
      (hAbP s hs) hh.2.1.le (by positivity : 0≤(m:ℝ)/b)
    have h2 := mul_le_mul_of_nonneg_right (show 2*(m:ℝ)/b≤C by dsimp [C]; linarith)
      (Real.sqrt_nonneg (F s))
    calc
      _ ≤ (m:ℝ)/b*(2*Real.sqrt (F s)) := h1
      _ = 2*(m:ℝ)/b*Real.sqrt (F s) := by ring
      _ ≤ _ := h2
  intro ε hε
  obtain ⟨B,hBA,hB⟩ := ((eventually_ge_atTop A).and
    ((koTail_tendsto_zero F).eventually_lt_const (show 0<ε/(2*C) by positivity))).exists
  have hBT := hTS.trans (hAS.trans hBA)
  let J := fun s=>∫ x in B..s,Real.sqrt (F x)
  have hJ : ∀ s,HasDerivAt J (Real.sqrt (F s)) s := fun s=>
    intervalIntegral.integral_hasDerivAt_right (hc.sqrt.intervalIntegrable B s)
      hc.sqrt.aestronglyMeasurable.stronglyMeasurableAtFilter hc.sqrt.continuousAt
  have haux : AntitoneOn (fun s=>g s-C*J s) (Ici B) := by
    have hd : ∀ s≥B,HasDerivAt (fun s=>g s-C*J s) ((m:ℝ)/R s*p s-C*Real.sqrt (F s)) s :=
      fun s hs=>(hj s (hAS.trans (hBA.trans hs))).2.2.2.sub ((hJ s).const_mul C)
    apply antitoneOn_of_deriv_nonpos (convex_Ici B)
      (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : B≤t := interior_subset ht
      rw [(hd t ht').deriv]
      exact sub_nonpos.mpr (hgd t (hBA.trans ht'))
  have hJb : J B=0 := by simp [J]
  have hJbound : ∀ s≥B,J s≤F s*koTail F B := by
    intro s hs
    have hFs := hpos s (hBT.trans hs)
    have hI₀ := hI.mono_set (show Icc B s⊆Ici T from fun t ht=>hBT.trans ht.1)
    have hi : IntegrableOn (fun t=>Real.sqrt (F t)) (Icc B s) volume :=
      hc.sqrt.continuousOn.integrableOn_Icc
    have hle : ∀ t∈Icc B s,Real.sqrt (F t)≤F s*koDensity F t := by
      intro t ht
      have hFtp := hpos t (hBT.trans ht.1)
      have hFst := hm (hBT.trans ht.1) (hBT.trans hs) ht.2
      unfold koDensity
      rw [←div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr hFtp)]
      simpa only [Real.mul_self_sqrt hFtp.le] using hFst
    have hleI := setIntegral_mono_on hi (hI₀.const_mul (F s)) measurableSet_Icc hle
    rw [integral_const_mul] at hleI
    change (∫ x in B..s,Real.sqrt (F x))≤_
    rw [intervalIntegral.integral_of_le hs,←integral_Icc_eq_integral_Ioc]
    exact hleI.trans (mul_le_mul_of_nonneg_left
      (koDensity_integral_le_tail F T B s hBT hI) hFs.le)
  have hεB : C*koTail F B≤ε/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*C)).mp hB
    nlinarith
  filter_upwards [eventually_ge_atTop B,Filter.tendsto_atTop.mp hFlim (2*|g B|/ε)] with s hs hFs
  have hFs0 := hpos s (hBT.trans hs)
  have hgs := hgm (hAS.trans hBA) (hAS.trans (hBA.trans hs)) hs
  have hgu := haux (show B∈Ici B from mem_Ici.mpr le_rfl) hs hs
  change g s-C*J s≤g B-C*J B at hgu
  rw [hJb,mul_zero,sub_zero] at hgu
  have h1 := mul_le_mul_of_nonneg_left (hJbound s hs) hC.le
  have h2 := mul_le_mul_of_nonneg_right hεB hFs0.le
  have h3 := (div_le_iff₀ hε).mp hFs
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self (g B),neg_abs_le (g B)]

end Brezis.RadialEnergy
