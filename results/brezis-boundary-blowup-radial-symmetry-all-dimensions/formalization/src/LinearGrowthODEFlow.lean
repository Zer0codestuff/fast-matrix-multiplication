import BoundedODEFlow

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators NNReal
namespace Brezis.RadialEnergy

def scalarClip (R x : ℝ) : ℝ := max (-R) (min R x)
def pairClip (R : ℝ) (x : ℝ×ℝ) : ℝ×ℝ := (scalarClip R x.1,scalarClip R x.2)

theorem scalarClip_lipschitz (R : ℝ) : LipschitzWith 1 (scalarClip R) :=
  (LipschitzWith.id.const_min R).const_max (-R)

theorem scalarClip_abs (R x : ℝ) (hR : 0≤R) :
    |scalarClip R x|≤R ∧ |scalarClip R x|≤|x| := by
  by_cases hx : x≤ -R
  · have hh : scalarClip R x= -R := by unfold scalarClip; rw [min_eq_right (by linarith),max_eq_left hx]
    rw [hh,abs_neg,abs_of_nonneg hR]
    exact ⟨le_rfl,by rw [abs_of_nonpos (by linarith : x≤0)]; linarith⟩
  · by_cases hy : R≤x
    · have hh : scalarClip R x=R := by unfold scalarClip; rw [min_eq_left hy,max_eq_right (by linarith)]
      rw [hh,abs_of_nonneg hR,abs_of_nonneg (hR.trans hy)]
      exact ⟨le_rfl,hy⟩
    · have hh : scalarClip R x=x := by unfold scalarClip; rw [min_eq_right (le_of_not_ge hy),max_eq_right (le_of_not_ge hx)]
      rw [hh]
      exact ⟨abs_le.mpr ⟨le_of_not_ge hx,le_of_not_ge hy⟩,le_rfl⟩

theorem scalarClip_eq (R x : ℝ) (hx : |x|≤R) : scalarClip R x=x := by
  unfold scalarClip
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem pairClip_lipschitz (R : ℝ) : LipschitzWith 1 (pairClip R) := by
  change LipschitzWith 1 (fun x : ℝ×ℝ=>(scalarClip R x.1,scalarClip R x.2))
  simpa only [pairClip,one_mul,max_self,Function.comp_def] using
    (((scalarClip_lipschitz R).comp LipschitzWith.prod_fst).prodMk
      ((scalarClip_lipschitz R).comp LipschitzWith.prod_snd))

theorem pairClip_norm (R : ℝ) (hR : 0≤R) (x : ℝ×ℝ) :
    ‖pairClip R x‖≤R ∧ ‖pairClip R x‖≤‖x‖ := by
  unfold pairClip
  rw [Prod.norm_def,Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact ⟨max_le (scalarClip_abs R x.1 hR).1 (scalarClip_abs R x.2 hR).1,
    max_le ((scalarClip_abs R x.1 hR).2.trans (le_max_left _ _))
      ((scalarClip_abs R x.2 hR).2.trans (le_max_right _ _))⟩

theorem pairClip_eq (R : ℝ) (x : ℝ×ℝ) (hx : ‖x‖≤R) : pairClip R x=x := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hx
  unfold pairClip
  rw [scalarClip_eq R _ hx.1,scalarClip_eq R _ hx.2]

/-- Globally Lipschitz, linearly growing scalar two-component ODEs have
    actual flows on arbitrary compact intervals. A bounded clip gives
    Picard--Lindelöf; Grönwall proves the clip is never active. -/
theorem linearGrowth_pair_ode_flow (f : ℝ→(ℝ×ℝ)→(ℝ×ℝ)) (a b : ℝ) (hab : a≤b)
    (r K L : ℝ≥0)
    (hK : ∀ t∈Icc (a-1) (b+1),LipschitzWith K (f t))
    (hL : ∀ t∈Icc (a-1) (b+1),∀ x,‖f t x‖≤(K:ℝ)*‖x‖+L)
    (hc : ∀ x,ContinuousOn (fun t=>f t x) (Icc (a-1) (b+1))) :
    ∃ α : (ℝ×ℝ)→ℝ→(ℝ×ℝ),(∀ x∈closedBall 0 r,α x a=x ∧
      ∀ t∈Icc a b,HasDerivAt (α x) (f t (α x t)) t) ∧
      ∃ L' : ℝ≥0,∀ t∈Icc a b,LipschitzOnWith L' (fun x=>α x t) (closedBall 0 r) := by
  let R := gronwallBound (r:ℝ) (K:ℝ) (L:ℝ) (b-a)+1
  have hn : 0≤gronwallBound (r:ℝ) (K:ℝ) (L:ℝ) (b-a) := by
    have hh := gronwallBound_mono r.coe_nonneg L.coe_nonneg K.coe_nonneg (sub_nonneg.mpr hab)
    rw [gronwallBound_x0] at hh
    exact r.coe_nonneg.trans hh
  have hR : 0<R := by dsimp [R]; linarith
  let B : ℝ≥0 := Real.toNNReal R
  let f₀ := fun t x=>f t (pairClip R x)
  let L₀ := K*B+L
  have hK₀ : ∀ t∈Icc (a-1) (b+1),LipschitzWith K (f₀ t) := by
    intro t ht
    simpa only [f₀,Function.comp_def,mul_one] using (hK t ht).comp (pairClip_lipschitz R)
  have hc₀ : ∀ x,ContinuousOn (fun t=>f₀ t x) (Icc (a-1) (b+1)) := fun x=>hc (pairClip R x)
  have hL₀ : ∀ t∈Icc (a-1) (b+1),∀ x,‖f₀ t x‖≤L₀ := by
    intro t ht x
    have hh := hL t ht (pairClip R x)
    change ‖f t (pairClip R x)‖≤(K*B+L:ℝ≥0)
    simp only [NNReal.coe_add,NNReal.coe_mul,B,Real.coe_toNNReal _ hR.le]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (pairClip_norm R hR.le x).1 K.coe_nonneg) le_rfl)
  obtain ⟨α,hα,L',hL'⟩ := bounded_ode_buffer_flow f₀ a b a hab ⟨le_rfl,hab⟩ 0 r K L₀ hK₀ hL₀ hc₀
  refine ⟨α,fun x hx=>⟨(hα x hx).1,?_⟩,L',hL'⟩
  intro t ht
  have hαc := (fun t ht=>(hα x hx).2 t ht |>.continuousAt.continuousWithinAt : ContinuousOn (α x) (Icc a b))
  have hαd : ∀ t∈Ico a b,HasDerivWithinAt (α x) (f₀ t (α x t)) (Ici t) t :=
    fun t ht=>(hα x hx).2 t (Ico_subset_Icc_self ht) |>.hasDerivWithinAt
  have hbound : ∀ t∈Ico a b,‖f₀ t (α x t)‖≤(K:ℝ)*‖α x t‖+L := by
    intro t ht
    have hh := hL t (Icc_subset_Icc (by linarith : a-1≤a) (by linarith : b≤b+1) (Ico_subset_Icc_self ht)) (pairClip R (α x t))
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (pairClip_norm R hR.le _).2 K.coe_nonneg) le_rfl)
  have hinit : ‖α x a‖≤(r:ℝ) := by rw [(hα x hx).1]; simpa [mem_closedBall,dist_zero_right] using hx
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hαc hαd hinit hbound t ht
  have hh := gronwallBound_mono r.coe_nonneg L.coe_nonneg K.coe_nonneg (sub_le_sub_right ht.2 a)
  have hRt : ‖α x t‖≤R := hg.trans (hh.trans (by dsimp [R]; linarith))
  have hd := (hα x hx).2 t ht
  change HasDerivAt (α x) (f t (pairClip R (α x t))) t at hd
  rwa [pairClip_eq R _ hRt] at hd

end Brezis.RadialEnergy

