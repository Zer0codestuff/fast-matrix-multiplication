import HarmonicAffine

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Compactness of scalar fields with common eventual Lipschitz bounds on
    each compact ball and value zero at the center. This is just the
    countable dense-set proof of Arzelà–Ascoli; no actual numerical
    discretization or sampling protocol is used. -/
theorem local_lipschitz_subseq (u : ℕ→V→ℝ) (L : ℝ) (hL : 0≤L)
    (hzero : ∀ j,u j 0=0)
    (hLip : ∀ R>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,∀ y∈closedBall (0:V) R,
      |u j x-u j y|≤L*‖x-y‖) :
    ∃ (φ : ℕ→ℕ) (v : V→ℝ),StrictMono φ ∧ (∀ x y,|v x-v y|≤L*‖x-y‖) ∧ v 0=0 ∧
      ∀ R>0,∀ ε>0,∀ᶠ j in atTop,∀ x∈closedBall (0:V) R,|u (φ j) x-v x|≤ε := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq V
  have hbound : ∀ x : V,∃ B : ℝ,0≤B ∧ ∀ j,|u j x|≤B := by
    intro x
    let R := ‖x‖+1
    have hR : 0<R := by dsimp [R]; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hLip R hR)
    have hx : x∈closedBall (0:V) R := by simp [mem_closedBall,dist_zero_right,R]
    have h0 : (0:V)∈closedBall 0 R := by simp [mem_closedBall,hR.le]
    let B := L*‖x‖+∑ j∈range N,|u j x|
    have hB : 0≤B := by dsimp [B]; positivity
    refine ⟨B,hB,?_⟩
    intro j
    by_cases hj : N≤j
    · have h := hN j hj x hx 0 h0
      rw [hzero,sub_zero,sub_zero] at h
      exact h.trans (by dsimp [B]; linarith [Finset.sum_nonneg (fun j (_:j∈range N)=>abs_nonneg (u j x))])
    · have h := Finset.single_le_sum (fun j (_:j∈range N)=>abs_nonneg (u j x)) (mem_range.mpr (lt_of_not_ge hj))
      dsimp [B]
      linarith [mul_nonneg hL (norm_nonneg x)]
  choose B hB hBd using fun k=>hbound (d k)
  let A := {w : ℕ→ℝ | ∀ k,w k∈Icc (-B k) (B k)}
  have hA : IsCompact A := isCompact_pi_infinite (fun k=>isCompact_Icc)
  let a := fun j k=>u j (d k)
  have ha : ∀ j,a j∈A := fun j k=>abs_le.mp (hBd k j)
  obtain ⟨b,hb,φ,hφ,hconv⟩ := hA.tendsto_subseq ha
  have hdlim : ∀ k,Tendsto (fun j=>u (φ j) (d k)) atTop (𝓝 (b k)) := by
    intro k
    exact tendsto_pi_nhds.mp hconv k
  have hCauchy : ∀ x : V,CauchySeq (fun j=>u (φ j) x) := by
    intro x
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let ρ := ε/(6*(L+1))
    have hρ : 0<ρ := by dsimp [ρ]; positivity
    obtain ⟨k,hk⟩ := hd.exists_dist_lt x hρ
    let R := ‖x‖+‖d k‖+1
    have hR : 0<R := by dsimp [R]; positivity
    have hx : x∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; dsimp [R]; linarith [norm_nonneg (d k)]
    have hkR : d k∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; dsimp [R]; linarith [norm_nonneg x]
    have hnear : ‖x-d k‖<ρ := by simpa [dist_comm,dist_eq_norm] using hk
    have hlocal := (hφ.tendsto_atTop.eventually (hLip R hR))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hlocal
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((hdlim k).eventually (Metric.ball_mem_nhds _ (show 0<ε/3 by positivity)))
    refine ⟨max N M,?_⟩
    intro m hm n hn
    have hd1 := hN m ((le_max_left _ _).trans hm) x hx (d k) hkR
    have hd2 := hN n ((le_max_left _ _).trans hn) x hx (d k) hkR
    have hd3 := hM m ((le_max_right _ _).trans hm)
    have hd4 := hM n ((le_max_right _ _).trans hn)
    have hfactor : L*ρ<ε/6 := by
      dsimp [ρ]
      apply (lt_div_iff₀ (by norm_num : (0:ℝ)<6)).mpr
      field_simp
      nlinarith
    have hnear' : L*‖x-d k‖≤L*ρ := mul_le_mul_of_nonneg_left hnear.le hL
    change dist (u (φ m) x) (u (φ n) x)<ε
    calc
      _ ≤ dist (u (φ m) x) (u (φ m) (d k))+dist (u (φ m) (d k)) (b k)+
        dist (b k) (u (φ n) (d k))+dist (u (φ n) (d k)) (u (φ n) x) := by
        linarith [dist_triangle (u (φ m) x) (u (φ m) (d k)) (u (φ n) x),
          dist_triangle (u (φ m) (d k)) (b k) (u (φ n) x),
          dist_triangle (b k) (u (φ n) (d k)) (u (φ n) x)]
      _ < ε := by
        have h3 : dist (u (φ m) (d k)) (b k)<ε/3 := hd3
        have h4 : dist (u (φ n) (d k)) (b k)<ε/3 := hd4
        rw [dist_comm (b k),dist_comm (u (φ n) (d k)) (u (φ n) x)]
        simp only [Real.dist_eq] at h3 h4 ⊢
        linarith [hd1,hd2,h3,h4,hnear',hfactor]
  choose v hv using fun x=>cauchySeq_tendsto_of_complete (hCauchy x)
  have hvLip : ∀ x y,|v x-v y|≤L*‖x-y‖ := by
    intro x y
    let R := ‖x‖+‖y‖+1
    have hR : 0<R := by dsimp [R]; positivity
    have hx : x∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; dsimp [R]; linarith [norm_nonneg y]
    have hy : y∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; dsimp [R]; linarith [norm_nonneg x]
    have hh := hφ.tendsto_atTop.eventually (hLip R hR)
    exact le_of_tendsto ((hv x).sub (hv y) |>.abs) (hh.mono (fun _ hj=>hj x hx y hy))
  have hv0 : v 0=0 := tendsto_nhds_unique (hv 0) (tendsto_const_nhds.congr (fun j=>(hzero (φ j)).symm))
  refine ⟨φ,v,hφ,hvLip,hv0,?_⟩
  intro R hR ε hε
  let ρ := ε/(4*(L+1))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨J,hJ⟩ := (isCompact_univ : IsCompact (univ : Set (↥(closedBall (0:V) R)))).elim_finite_subcover
    (fun z=>ball z ρ) (fun _=>isOpen_ball) (fun z hz=>mem_iUnion.mpr ⟨z,mem_ball_self hρ⟩)
  have hsmall : ∀ z : ↥(closedBall (0:V) R),∀ᶠ j in atTop,|u (φ j) (z:V)-v (z:V)|<ε/2 := by
    intro z
    have hh := (hv (z:V)).eventually (Metric.ball_mem_nhds _ (show 0<ε/2 by positivity))
    exact hh.mono (fun j hj=>by simpa [mem_ball,Real.dist_eq] using hj)
  have hJ' : ∀ᶠ j in atTop,∀ z∈J,|u (φ j) (z:V)-v (z:V)|<ε/2 :=
    (Filter.eventually_all_finset J).mpr (fun z _=>hsmall z)
  have hLip' := hφ.tendsto_atTop.eventually (hLip R hR)
  filter_upwards [hJ',hLip'] with j hj hLj
  intro x hx
  let z : ↥(closedBall (0:V) R) := ⟨x,hx⟩
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (hJ (mem_univ z))
  have hd : ‖x-(p:V)‖<ρ := by simpa [mem_ball,Subtype.dist_eq,dist_eq_norm,z] using hzp
  have h1 := hLj x hx (p:V) p.property
  have h2 := hvLip x (p:V)
  have h3 := hj p hp
  have hlam : L*ρ<ε/4 := by
    dsimp [ρ]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    field_simp
    nlinarith
  have hle := mul_le_mul_of_nonneg_left hd.le hL
  have htriangle := abs_add_le (u (φ j) x-u (φ j) (p:V)) (u (φ j) (p:V)-v x)
  have htriangle' := abs_add_le (u (φ j) (p:V)-v (p:V)) (v (p:V)-v x)
  rw [show u (φ j) x-u (φ j) (p:V)+(u (φ j) (p:V)-v x)=u (φ j) x-v x by ring] at htriangle
  rw [show u (φ j) (p:V)-v (p:V)+(v (p:V)-v x)=u (φ j) (p:V)-v x by ring,abs_sub_comm (v (p:V)) (v x)] at htriangle'
  linarith

end Brezis
