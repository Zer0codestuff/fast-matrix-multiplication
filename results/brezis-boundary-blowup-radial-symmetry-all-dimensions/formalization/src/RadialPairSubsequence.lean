import RadialCompactVelocity

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Countable dense-set compactness on an open interval, with genuinely
    local (not globally uniform) Lipschitz constants. -/
theorem local_pair_subsequence (p : ℕ→ℝ→ℝ×ℝ) (a d : ℝ) (had : a<d)
    (h : ∀ l r,a < l → l < r → r < d → ∃ C≥0,∃ K≥0,∀ᶠ j in atTop,
      (∀ t∈Icc l r,‖p j t‖≤C) ∧
      (∀ s∈Icc l r,∀ t∈Icc l r,‖p j s-p j t‖≤K*|s-t|)) :
    ∃ (φ : ℕ→ℕ) (P : ℝ→ℝ×ℝ),StrictMono φ ∧
      (∀ t∈Ioo a d,Tendsto (fun j=>p (φ j) t) atTop (𝓝 (P t))) ∧
      ContinuousOn P (Ioo a d) := by
  classical
  let S := Ioo a d
  letI : Nonempty S := ⟨⟨(a+d)/2,by constructor <;> linarith⟩⟩
  obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq S
  have hb : ∀ t∈S,∃ B≥0,∀ j,‖p j t‖≤B := by
    intro t ht
    let l := (a+t)/2
    let r := (t+d)/2
    have hl : a<l := by dsimp [l]; linarith [ht.1]
    have hr : r<d := by dsimp [r]; linarith [ht.2]
    have hlt : l<t := by dsimp [l]; linarith [ht.1]
    have htr : t<r := by dsimp [r]; linarith [ht.2]
    obtain ⟨C,hC,K,hK,hlocal⟩ := h l r hl (hlt.trans htr) hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp hlocal
    let B := C+∑ j∈range N,‖p j t‖
    have hB : 0≤B := by dsimp [B]; positivity
    refine ⟨B,hB,?_⟩
    intro j
    by_cases hj : N≤j
    · exact ((hN j hj).1 t ⟨hlt.le,htr.le⟩).trans (by dsimp [B]; linarith [Finset.sum_nonneg (fun i (_:i∈range N)=>norm_nonneg (p i t))])
    · have hsum := Finset.single_le_sum (f:=fun i=>‖p i t‖)
        (fun i _=>norm_nonneg _) (mem_range.mpr (lt_of_not_ge hj))
      dsimp [B]
      linarith
  choose B hB hBd using fun k=>hb (x k) (x k).property
  let A := {w : ℕ→ℝ×ℝ | ∀ k,w k∈closedBall 0 (B k)}
  have hA : IsCompact A := isCompact_pi_infinite (fun k=>isCompact_closedBall _ _)
  let u := fun j k=>p j (x k)
  have hu : ∀ j,u j∈A := fun j k=>by rw [mem_closedBall,dist_zero_right]; exact hBd k j
  obtain ⟨b,hbA,φ,hφ,hconv⟩ := hA.tendsto_subseq hu
  have hdl : ∀ k,Tendsto (fun j=>p (φ j) (x k)) atTop (𝓝 (b k)) :=
    fun k=>tendsto_pi_nhds.mp hconv k
  have hCauchy : ∀ t∈S,CauchySeq (fun j=>p (φ j) t) := by
    intro t ht
    let l := (a+t)/2
    let r := (t+d)/2
    have hl : a<l := by dsimp [l]; linarith [ht.1]
    have hr : r<d := by dsimp [r]; linarith [ht.2]
    have hlt : l<t := by dsimp [l]; linarith [ht.1]
    have htr : t<r := by dsimp [r]; linarith [ht.2]
    obtain ⟨C,hC,K,hK,hlocal⟩ := h l r hl (hlt.trans htr) hr
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let ρ := min (min (t-l) (r-t)) (ε/(6*(K+1)))
    have hρ : 0<ρ := lt_min (lt_min (sub_pos.mpr hlt) (sub_pos.mpr htr)) (by positivity)
    obtain ⟨k,hk⟩ := hx.exists_dist_lt (⟨t,ht⟩:S) hρ
    have hnear : |t-(x k:ℝ)|<ρ := by
      change dist t (x k:ℝ)<ρ
      simpa only [dist_comm,Subtype.dist_eq] using hk
    have hnear' := abs_lt.mp hnear
    have hρ1 : ρ≤t-l := (min_le_left _ _).trans (min_le_left _ _)
    have hρ2 : ρ≤r-t := (min_le_left _ _).trans (min_le_right _ _)
    have hxt : (x k:ℝ)∈Icc l r := ⟨by linarith [hnear'.2],by linarith [hnear'.1]⟩
    have hKρ : K*ρ≤ε/6 := by
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans
      have hden : 0<6*(K+1) := by positivity
      rw [mul_comm K,div_mul_eq_mul_div,div_le_div_iff₀ hden (by norm_num : (0:ℝ)<6)]
      nlinarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually hlocal)
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((hdl k).eventually (Metric.ball_mem_nhds _ (show 0<ε/3 by positivity)))
    refine ⟨max N M,?_⟩
    intro i hi j hj
    have h1 := (hN i ((le_max_left _ _).trans hi)).2 t ⟨hlt.le,htr.le⟩ (x k) hxt
    have h2 := (hN j ((le_max_left _ _).trans hj)).2 t ⟨hlt.le,htr.le⟩ (x k) hxt
    have h3 : dist (p (φ i) (x k)) (b k)<ε/3 := hM i ((le_max_right _ _).trans hi)
    have h4 : dist (p (φ j) (x k)) (b k)<ε/3 := hM j ((le_max_right _ _).trans hj)
    rw [←dist_eq_norm] at h1 h2
    have h5 := mul_le_mul_of_nonneg_left hnear.le hK
    calc
      dist (p (φ i) t) (p (φ j) t) ≤ dist (p (φ i) t) (p (φ i) (x k))+
        dist (p (φ i) (x k)) (b k)+dist (b k) (p (φ j) (x k))+
        dist (p (φ j) (x k)) (p (φ j) t) := by
          linarith [dist_triangle (p (φ i) t) (p (φ i) (x k)) (p (φ j) t),
            dist_triangle (p (φ i) (x k)) (b k) (p (φ j) t),
            dist_triangle (b k) (p (φ j) (x k)) (p (φ j) t)]
      _ < ε := by
        rw [dist_comm (b k),dist_comm (p (φ j) (x k)) (p (φ j) t)]
        linarith
  have hlim : ∀ t∈S,∃ z,Tendsto (fun j=>p (φ j) t) atTop (𝓝 z) :=
    fun t ht=>cauchySeq_tendsto_of_complete (hCauchy t ht)
  let P := fun t=>if ht : t∈S then Classical.choose (hlim t ht) else 0
  have hP : ∀ t∈S,Tendsto (fun j=>p (φ j) t) atTop (𝓝 (P t)) := by
    intro t ht
    simp only [P,dif_pos ht]
    exact Classical.choose_spec (hlim t ht)
  refine ⟨φ,P,hφ,hP,?_⟩
  intro t ht
  let l := (a+t)/2
  let r := (t+d)/2
  have hl : a<l := by dsimp [l]; linarith [ht.1]
  have hr : r<d := by dsimp [r]; linarith [ht.2]
  have hlt : l<t := by dsimp [l]; linarith [ht.1]
  have htr : t<r := by dsimp [r]; linarith [ht.2]
  obtain ⟨C,hC,K,hK,hlocal⟩ := h l r hl (hlt.trans htr) hr
  have hLip : ∀ s∈Icc l r,∀ z∈Icc l r,dist (P s) (P z)≤K*dist s z := by
    intro s hs z hz
    have hsS : s∈S := ⟨hl.trans_le hs.1,hs.2.trans_lt hr⟩
    have hzS : z∈S := ⟨hl.trans_le hz.1,hz.2.trans_lt hr⟩
    apply le_of_tendsto ((hP s hsS).dist (hP z hzS))
    filter_upwards [hφ.tendsto_atTop.eventually hlocal] with j hj
    rw [dist_eq_norm,Real.dist_eq]
    exact hj.2 s hs z hz
  have hC : ContinuousOn P (Icc l r) := (show LipschitzOnWith ⟨K,hK⟩ P (Icc l r) from
    LipschitzOnWith.of_dist_le_mul hLip).continuousOn
  exact (hC t ⟨hlt.le,htr.le⟩).continuousAt (Icc_mem_nhds hlt htr) |>.continuousWithinAt

end Brezis.RadialEnergy
