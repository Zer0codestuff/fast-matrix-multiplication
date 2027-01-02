import HarmonicMollifier

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {X S : Type*} [MetricSpace X] [MetricSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S]
variable (ν : Measure S) [IsProbabilityMeasure ν]

/-- Every jointly continuous scalar kernel on K×S, with K compact and
    S a compact probability space, admits a common finite weighted
    approximation of its integral uniformly on K. The proof uses
    ordinary continuous scalar weights on a finite subcover, no
    sampling, approximation algorithm or numerical implementation. -/
theorem compact_integral_approx (K : Set X) (hK : IsCompact K)
    (F : X×S→ℝ) (hF : ContinuousOn F (K ×ˢ (univ : Set S)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ (I : Finset S) (a : S→ℝ),
      (∀ i∈I,0≤a i) ∧ (∑ i∈I,a i)=1 ∧
      ∀ x∈K,|(∫ y,F (x,y) ∂ν)-(∑ i∈I,a i*F (x,i))|≤ε := by
  classical
  have hprod : IsCompact (K ×ˢ (univ : Set S)) := hK.prod isCompact_univ
  have hc := hprod.uniformContinuousOn_of_continuous hF
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  obtain ⟨I,hcover⟩ := (isCompact_univ : IsCompact (univ : Set S)).elim_finite_subcover
    (fun z=>ball z (δ/2)) (fun _=>isOpen_ball) (fun y _=>
      mem_iUnion.mpr ⟨y,mem_ball_self (by positivity)⟩)
  let b := fun i y : S=>max 0 (δ-dist y i)
  let B := fun y : S=>∑ i∈I,b i y
  have hb : ∀ i y,0≤b i y := fun _ _=>le_max_left _ _
  have hB : ∀ y,0<B y := by
    intro y
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
    have hh : 0<b i y := lt_of_lt_of_le (sub_pos.mpr ((mem_ball.mp hy).trans (by linarith))) (le_max_right _ _)
    exact hh.trans_le (Finset.single_le_sum (fun j _=>hb j y) hi)
  let p := fun i y=>b i y/B y
  have hp : ∀ i y,0≤p i y := fun i y=>div_nonneg (hb i y) (hB y).le
  have hpsum : ∀ y,(∑ i∈I,p i y)=1 := by
    intro y
    unfold p
    rw [←Finset.sum_div]
    exact div_self (hB y).ne'
  have hbc : ∀ i,Continuous (b i) := fun i=>continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hBc : Continuous B := continuous_finsetSum _ (fun i _=>hbc i)
  have hpc : ∀ i,Continuous (p i) := fun i=>(hbc i).div hBc (fun y=>(hB y).ne')
  have hpI : ∀ i,Integrable (p i) ν := fun i=>(hpc i).integrable_of_hasCompactSupport (.of_compactSpace _)
  let a := fun i=>∫ y,p i y ∂ν
  have ha : ∀ i,0≤a i := fun i=>integral_nonneg (hp i)
  have hasum : (∑ i∈I,a i)=1 := by
    unfold a
    rw [←integral_finsetSum I (fun i _=>hpI i)]
    simp_rw [hpsum]
    simp
  refine ⟨I,a,fun i _=>ha i,hasum,?_⟩
  intro x hx
  let G := fun y : S=>F (x,y)
  have hGc : Continuous G := continuousOn_univ.mp
    (hF.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun y _=>⟨hx,mem_univ y⟩))
  have hGI : Integrable G ν := hGc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : ∀ i,Integrable (fun y=>p i y*G i) ν := fun i=>(hpI i).mul_const _
  have he : (∫ y,G y ∂ν)-(∑ i∈I,a i*G i)=∫ y,G y-∑ i∈I,p i y*G i ∂ν := by
    rw [integral_sub hGI (integrable_finsetSum _ (fun i _=>hi i))]
    rw [integral_finsetSum I (fun i _=>hi i)]
    simp_rw [integral_mul_const]
    rfl
  change |(∫ y,G y ∂ν)-(∑ i∈I,a i*G i)|≤ε
  rw [he]
  have hpoint : ∀ y,|G y-(∑ i∈I,p i y*G i)|≤ε := by
    intro y
    have hh : G y-(∑ i∈I,p i y*G i)=∑ i∈I,p i y*(G y-G i) := by
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hpsum,one_mul]
    rw [hh]
    have hterm : ∀ i∈I,|p i y*(G y-G i)|≤p i y*ε := by
      intro i hi
      by_cases hnear : dist y i<δ
      · have hh := huc (x,y) ⟨hx,mem_univ y⟩ (x,i) ⟨hx,mem_univ i⟩ (by
          rw [dist_prod_same_left]; exact hnear)
        rw [Real.dist_eq] at hh
        rw [abs_mul,abs_of_nonneg (hp i y)]
        exact mul_le_mul_of_nonneg_left hh.le (hp i y)
      · have hbz : b i y=0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hnear))
        have hpz : p i y=0 := by simp [p,hbz]
        simp [hpz]
    calc
      _ ≤ ∑ i∈I,|p i y*(G y-G i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈I,p i y*ε := Finset.sum_le_sum hterm
      _ = ε := by rw [←Finset.sum_mul,hpsum,one_mul]
  have habs : Integrable (fun y=>|G y-∑ i∈I,p i y*G i|) ν :=
    (hGI.sub (integrable_finsetSum _ (fun i _=>hi i))).abs
  have hn := norm_integral_le_integral_norm (μ:=ν) (fun y=>G y-∑ i∈I,p i y*G i)
  simp_rw [Real.norm_eq_abs] at hn
  apply hn.trans
  calc
    _ ≤ ∫ _ : S,ε ∂ν := integral_mono habs (integrable_const _) hpoint
    _ = _ := by simp

end Brezis
