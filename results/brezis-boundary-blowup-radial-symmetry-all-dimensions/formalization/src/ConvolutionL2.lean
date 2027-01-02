import WeakMinors
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory Measure Metric
open scoped Topology Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

/-- Weighted Cauchy-Schwarz directly from the integral of a scalar square;
    valid even if the nonnegative weight has zero mass. -/
theorem weighted_integral_square (h f : V → ℝ)
    (hh : Continuous h) (hf : Continuous f) (hs : HasCompactSupport h)
    (hn : ∀ x,0≤h x) :
    (∫ x,h x*f x ∂μ)^2 ≤ (∫ x,h x ∂μ)*(∫ x,h x*f x^2 ∂μ) := by
  let A := ∫ x,h x ∂μ
  let B := ∫ x,h x*f x ∂μ
  let C := ∫ x,h x*f x^2 ∂μ
  have hAi : Integrable h μ := hh.integrable_of_hasCompactSupport hs
  have hBi : Integrable (fun x=>h x*f x) μ := (hh.mul hf).integrable_of_hasCompactSupport hs.mul_right
  have hCi : Integrable (fun x=>h x*f x^2) μ := (hh.mul (hf.pow 2)).integrable_of_hasCompactSupport hs.mul_right
  have hA : 0≤A := integral_nonneg hn
  have hC : 0≤C := integral_nonneg (fun x=>mul_nonneg (hn x) (sq_nonneg _))
  have hquad : ∀ a : ℝ,0≤C-2*a*B+a^2*A := by
    intro a
    have hh : 0≤(∫ x,h x*(f x-a)^2 ∂μ) :=
      integral_nonneg (fun x=>mul_nonneg (hn x) (sq_nonneg _))
    have heq : (fun x=>h x*(f x-a)^2)=fun x=>h x*f x^2-2*a*(h x*f x)+a^2*h x := by
      funext x; ring
    rw [heq] at hh
    have hi1 := hCi.sub (hBi.const_mul (2*a))
    have hi2 := hAi.const_mul (a^2)
    have hsplit : (∫ x,h x*f x^2-2*a*(h x*f x)+a^2*h x ∂μ)=
        (∫ x,h x*f x^2-2*a*(h x*f x) ∂μ)+(∫ x,a^2*h x ∂μ) :=
      integral_add hi1 hi2
    rw [hsplit,integral_sub hCi (hBi.const_mul _),integral_const_mul,integral_const_mul] at hh
    exact hh
  change B^2≤A*C
  by_cases ha : A=0
  · have hb : B=0 := by
      by_contra hb
      have hh := hquad ((C+1)/(2*B))
      rw [ha,mul_zero,add_zero] at hh
      have he : 2*((C+1)/(2*B))*B=C+1 := by field_simp [hb]
      rw [he] at hh
      linarith
    simp [ha,hb]
  · have hap : 0<A := lt_of_le_of_ne hA (Ne.symm ha)
    have hh := hquad (B/A)
    have he : C-2*(B/A)*B+(B/A)^2*A = (A*C-B^2)/A := by
      field_simp [ha]
      ring
    rw [he] at hh
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ hap).mp hh)

noncomputable def scalarConvolution (F K : V → ℝ) (x : V) : ℝ :=
  ∫ y,F y*K (x-y) ∂μ

theorem scalarConvolution_continuous (F K : V → ℝ)
    (hF : Continuous F) (hK : Continuous K) (hFs : HasCompactSupport F)
    (hKs : HasCompactSupport K) : Continuous (scalarConvolution (μ:=μ) F K) :=
  hKs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hF.integrable_of_hasCompactSupport hFs).locallyIntegrable hK

theorem scalarConvolution_compact (F K : V → ℝ)
    (hFs : HasCompactSupport F) (hKs : HasCompactSupport K) :
    HasCompactSupport (scalarConvolution (μ:=μ) F K) :=
  hFs.convolution (μ:=μ) (ContinuousLinearMap.mul ℝ ℝ) hKs

/-- True scalar convolution L² estimate, proved via the preceding weighted
    square and exact Haar translation/Fubini. No discrete convolution or
    implementation assumption. -/
theorem scalarConvolution_L2 (F K : V → ℝ) (hF : Continuous F) (hK : Continuous K)
    (hFs : HasCompactSupport F) (hKs : HasCompactSupport K) :
    (∫ x,(scalarConvolution (μ:=μ) F K x)^2 ∂μ)≤
      (∫ x,|K x| ∂μ)^2*(∫ x,F x^2 ∂μ) := by
  let L := ∫ x,|K x| ∂μ
  have hL : 0≤L := integral_nonneg fun x=>abs_nonneg _
  let Q : V→V→ℝ := fun x y=>|K (x-y)| *F y^2
  have hKshift : ∀ x,HasCompactSupport (fun y=>K (x-y)) := by
    intro x
    let H : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
    have he : (fun y=>K (x-y))=K ∘ H := by funext y; simp [H,sub_eq_add_neg]
    rw [he]
    exact hKs.comp_homeomorph H
  have hmass : ∀ x : V, (∫ y,|K (x-y)| ∂μ)=L := by
    intro x
    have h := integral_add_left_eq_self (μ:=μ) (fun y=>|K y|) x
    have hh := integral_neg_eq_self (μ:=μ) (fun y : V=>|K (x+y)|)
    change (∫ y,|K (x+-y)| ∂μ) = ∫ y,|K (x+y)| ∂μ at hh
    simpa [sub_eq_add_neg,L] using hh.trans h
  have hpoint : ∀ x, (scalarConvolution (μ:=μ) F K x)^2≤L*(∫ y,Q x y ∂μ) := by
    intro x
    let W := fun y=>|K (x-y)|
    have hcW : Continuous W := (hK.comp (continuous_const.sub continuous_id)).abs
    have hsW : HasCompactSupport W := (hKshift x).abs
    have hfabs : Continuous (fun y=>|F y|) := hF.abs
    have hsq := weighted_integral_square (μ:=μ) W (fun y=>|F y|) hcW hfabs hsW (fun y=>abs_nonneg _)
    have hfI : Integrable (fun y=>F y*K (x-y)) μ := (hF.mul (hK.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFs.mul_right
    have hB : |scalarConvolution (μ:=μ) F K x|≤∫ y,W y*|F y| ∂μ := by
      have hh := norm_integral_le_integral_norm (μ:=μ) (fun y=>F y*K (x-y))
      change ‖∫ y,F y*K (x-y) ∂μ‖≤_ at hh
      simpa [scalarConvolution,Real.norm_eq_abs,W,abs_mul,mul_comm] using hh
    have hnon : 0≤(∫ y,W y*|F y| ∂μ) := integral_nonneg fun y=>mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hb2 := (sq_le_sq₀ (abs_nonneg _) hnon).mpr hB
    rw [sq_abs] at hb2
    apply hb2.trans
    have hmass' : (∫ y,W y ∂μ)=L := hmass x
    rw [hmass'] at hsq
    simpa [W,Q,sq_abs] using hsq
  have hQc : Continuous Q.uncurry := by
    exact ((hK.comp (continuous_fst.sub continuous_snd)).abs).mul ((hF.comp continuous_snd).pow 2)
  have hQs : HasCompactSupport Q.uncurry := by
    let T : V×V→V×V := fun p=>(p.1+p.2,p.2)
    have hT : Continuous T := (continuous_fst.add continuous_snd).prodMk continuous_snd
    let C := T '' (tsupport K ×ˢ tsupport F)
    have hc : IsCompact C := (hKs.prod hFs).image hT
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro p hp
    have hp' : |K (p.1-p.2)| *F p.2^2≠0 := hp
    have hk : p.1-p.2∈Function.support K := by
      intro hh
      simp [hh] at hp'
    have hf : p.2∈Function.support F := by
      intro hh
      simp [hh] at hp'
    exact ⟨(p.1-p.2,p.2),⟨subset_tsupport _ hk,subset_tsupport _ hf⟩,by simp [T]⟩
  have hQswap := integral_integral_swap_of_hasCompactSupport (μ:=μ) (ν:=μ) hQc hQs
  have hQval : ∀ y, (∫ x,Q x y ∂μ)=L*F y^2 := by
    intro y
    change (∫ x,|K (x-y)| *F y^2 ∂μ)=_
    rw [integral_mul_const]
    have hh := integral_add_right_eq_self (μ:=μ) (fun x=>|K x|) (-y)
    have he : (∫ x,|K (x-y)| ∂μ)=L := by simpa [L,sub_eq_add_neg] using hh
    rw [he]
  simp_rw [hQval] at hQswap
  rw [integral_const_mul] at hQswap
  have hsc : HasCompactSupport (scalarConvolution (μ:=μ) F K) := scalarConvolution_compact F K hFs hKs
  have hs2 : HasCompactSupport (fun x=>(scalarConvolution (μ:=μ) F K x)^2) := by
    simp only [pow_two]; exact hsc.mul_right
  have hfi : Integrable (fun x=>(scalarConvolution (μ:=μ) F K x)^2) μ :=
    ((scalarConvolution_continuous F K hF hK hFs hKs).pow 2).integrable_of_hasCompactSupport hs2
  have hQi : Integrable Q.uncurry (μ.prod μ) := hQc.integrable_of_hasCompactSupport hQs
  have hInt : Integrable (fun x=>∫ y,Q x y ∂μ) μ := hQi.integral_prod_left
  calc
    _ ≤ ∫ x,L*(∫ y,Q x y ∂μ) ∂μ := integral_mono hfi (hInt.const_mul L) hpoint
    _ = _ := by rw [integral_const_mul,hQswap]; change L*(L*_) = L^2*_; ring

end Brezis
