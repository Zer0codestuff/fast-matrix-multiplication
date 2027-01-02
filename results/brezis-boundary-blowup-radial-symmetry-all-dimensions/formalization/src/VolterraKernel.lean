import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
namespace Brezis.RadialEnergy

/-- Exact ordinary- and F-weighted Volterra kernel bound.  u,v,w denote
    sqrt F(s), sqrt F(z), sqrt F(t), so u≤v and u≤w. A,B are the two
    separate scalar coefficients. This gives one integrable bound valid
    for both norms and their affine sum. -/
theorem volterra_pointwise_two_weight (u v w b c A B Cb Cc : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (huv : u ≤ v) (huw : u ≤ w)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc)
    (hbu : b ≤ Cb*u) (hcv : c ≤ Cc/v^3) :
    b*c*(A+B*v^2) ≤ Cb*Cc*(A+B*w^2)*(1/(u*v)) := by
  have hu2 : u^2 ≤ v^2 := by gcongr
  have hu2' : u^2 ≤ w^2 := by gcongr
  have h1 : u/v^3 ≤ 1/(u*v) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have he := mul_le_mul_of_nonneg_right hu2 hv.le
    nlinarith
  have h2 : u/v ≤ w^2/(u*v) := by
    apply (div_le_div_iff₀ hv (by positivity)).2
    have he := mul_le_mul_of_nonneg_right hu2' hv.le
    nlinarith
  calc
    _ ≤ (Cb*u)*(Cc/v^3)*(A+B*v^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbu hcv hc (mul_nonneg hCb hu.le)) (by positivity)
    _ = Cb*Cc*(A*(u/v^3)+B*(u/v)) := by field_simp [hv.ne'] <;> ring
    _ ≤ Cb*Cc*(A*(1/(u*v))+B*(w^2/(u*v))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hA)
        (mul_le_mul_of_nonneg_left h2 hB)) (mul_nonneg hCb hCc)
    _ = _ := by ring

/-- Integrating the actual positive Volterra triangle; the product majorant
    yields exactly the square of the KO tail integral.  The input integrability
    conditions are local measurable-integral obligations for the eventual
    concrete kernel, not assumptions of the main PDE theorem. -/
theorem volterra_triangle_integral (T t C : ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hT : T ≤ t) (hC : 0 ≤ C)
    (hw : IntegrableOn w (Ici T) volume)
    (hw0 : ∀ s ∈ Ici T, 0 ≤ w s)
    (hki : ∀ s ∈ Icc T t, IntegrableOn (K s) (Ici s) volume)
    (hko : IntegrableOn (fun s => ∫ z in Ici s, K s z) (Icc T t) volume)
    (hbound : ∀ s ∈ Icc T t, ∀ z ∈ Ici s, K s z ≤ C*w s*w z) :
    (∫ s in Icc T t, ∫ z in Ici s, K s z) ≤ C*(∫ z in Ici T, w z)^2 := by
  let J := ∫ z in Ici T, w z
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ici hw0
  have hinner : ∀ s ∈ Icc T t, (∫ z in Ici s, K s z) ≤ C*J*w s := by
    intro s hs
    have hs0 : 0 ≤ w s := hw0 s hs.1
    have hsSub : Ici s ⊆ Ici T := Ici_subset_Ici.mpr hs.1
    have hwi : IntegrableOn w (Ici s) volume := hw.mono_set hsSub
    have hm : (∫ z in Ici s, w z) ≤ J :=
      setIntegral_mono_set hw (by filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz; exact hw0 z hz)
        (Eventually.of_forall hsSub)
    calc
      _ ≤ ∫ z in Ici s, C*w s*w z :=
        setIntegral_mono_on (hki s hs) (hwi.const_mul _) measurableSet_Ici (hbound s hs)
      _ = C*w s*(∫ z in Ici s, w z) := integral_const_mul _ _
      _ ≤ C*w s*J := mul_le_mul_of_nonneg_left hm (mul_nonneg hC hs0)
      _ = _ := by ring
  have hsub : Icc T t ⊆ Ici T := Icc_subset_Ici_self
  have hwi := hw.mono_set hsub
  have hm : (∫ s in Icc T t, w s) ≤ J :=
    setIntegral_mono_set hw (by filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz; exact hw0 z hz)
      (Eventually.of_forall hsub)
  calc
    _ ≤ ∫ s in Icc T t, C*J*w s :=
      setIntegral_mono_on hko (hwi.const_mul _) measurableSet_Icc hinner
    _ = C*J*(∫ s in Icc T t, w s) := integral_const_mul _ _
    _ ≤ C*J*J := mul_le_mul_of_nonneg_left hm (mul_nonneg hC hJ)
    _ = _ := by dsimp [J]; ring

end Brezis.RadialEnergy
