import RadialFixedIntervalLimit

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators NNReal
namespace Brezis.RadialEnergy

noncomputable def radialCoefficient (m : ℕ) (a t : ℝ) : ℝ :=
  (m:ℝ)/(max (a/2) t)

theorem radialCoefficient_continuous (m : ℕ) (a : ℝ) (ha : 0<a) :
    Continuous (radialCoefficient m a) := by
  unfold radialCoefficient
  exact continuous_const.div (continuous_const.max continuous_id)
    (fun t=>(lt_of_lt_of_le (by positivity : 0<a/2) (le_max_left _ _)).ne')

theorem radialCoefficient_eq (m : ℕ) (a t : ℝ) (ha : 0<a) (ht : a≤t) :
    radialCoefficient m a t=(m:ℝ)/t := by
  unfold radialCoefficient
  rw [max_eq_right (by linarith)]

/-- Genuine smallest classical radial Dirichlet solution between
    arbitrary continuous bounded viscosity lower and upper functions.
    The original reaction has no monotonicity assumption except the
    harmless linear shift on the actual bounded value interval. -/
theorem radial_dirichlet_between (f ℓ U : ℝ→ℝ) (m : ℕ) (K a b L H B₀ B₁ : ℝ)
    (ha0 : 0<a) (hab : a<b) (hK : 0<K) (hf : Continuous f)
    (hℓ : scalarSubsolution (radialCoefficient m a) f ℓ a b)
    (hU : scalarSupersolution (radialCoefficient m a) f U a b)
    (hbounds : ∀ t∈Icc a b,L≤ℓ t ∧ ℓ t≤U t ∧ U t≤H)
    (ha : ℓ a≤B₀ ∧ B₀≤U a) (hb : ℓ b≤B₁ ∧ B₁≤U b)
    (hanti : AntitoneOn (fun y=>f y-K*y) (Icc L H)) :
    ∃ y v : ℝ→ℝ,y a=B₀ ∧ y b=B₁ ∧
      (∀ t∈Icc a b,ℓ t≤y t ∧ y t≤U t ∧
        HasDerivAt y (v t) t ∧ HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t) ∧
      (∀ W : ℝ→ℝ,scalarSupersolution (radialCoefficient m a) f W a b→
        (∀ t∈Icc a b,ℓ t≤W t ∧ W t≤U t)→
        B₀≤W a→B₁≤W b→∀ t∈Icc a b,y t≤W t) := by
  let S := Icc a b
  let A := radialCoefficient m a
  obtain ⟨y,v,hy0,hyc,hybounds,hyjet,hymin⟩ :=
    scalar_monotone_dirichlet_iterates A f ℓ U K a b L H B₀ B₁ hab hK
      (radialCoefficient_continuous m a ha0) hf hℓ hU hbounds ha hb hanti
  let g := fun j t=>K*y (j+1) t+f (y j t)-K*y j t
  have hj : ∀ j,y (j+1) a=B₀ ∧ y (j+1) b=B₁ ∧
      ∀ t∈S,HasDerivAt (y (j+1)) (v j t) t ∧
        HasDerivAt (v j) (g j t-(m:ℝ)/t*v j t) t := by
    intro j
    refine ⟨(hyjet j).1,(hyjet j).2.1,?_⟩
    intro t ht
    have hh := (hyjet j).2.2 t ht
    change HasDerivAt (y (j+1)) (v j t) t ∧ HasDerivAt (v j)
      (K*y (j+1) t-A t*v j t+f (y j t)-K*y j t) t at hh
    have he : A t=(m:ℝ)/t := radialCoefficient_eq m a t ha0 ht.1
    rw [he] at hh
    refine ⟨hh.1,?_⟩
    convert hh.2 using 1
    dsimp [g]; ring
  let P := max |L| |H|
  have hP : 0≤P := (abs_nonneg L).trans (le_max_left _ _)
  have hyabs : ∀ j t,t∈S→|y j t|≤P := by
    intro j t ht
    have h := hybounds j t ht
    have hb := hbounds t ht
    have hl := (neg_abs_le L).trans (hb.1.trans h.1)
    have hu := h.2.1.trans (hb.2.2.trans (le_abs_self H))
    rw [abs_le]
    constructor
    · have hpL : |L|≤P := le_max_left _ _
      linarith
    · exact hu.trans (le_max_right _ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hf.abs.continuousOn : ContinuousOn (fun t=>|f t|) (Icc L H))
  let B₀' := max B 0
  have hB₀' : 0≤B₀' := le_max_right _ _
  have hfb : ∀ j t,t∈S→|f (y j t)|≤B₀' := by
    intro j t ht
    have h := hybounds j t ht
    have hb := hbounds t ht
    exact (hB (mem_image_of_mem _ ⟨hb.1.trans h.1,h.2.1.trans hb.2.2⟩)).trans (le_max_left _ _)
  let D := 2*K*P+B₀'
  have hD : 0≤D := by dsimp [D]; positivity
  have hgc : ∀ j,ContinuousOn (g j) S := fun j=>
    ((continuousOn_const.mul (hyc (j+1))).add (hf.comp_continuousOn (hyc j))).sub (continuousOn_const.mul (hyc j))
  have hgb : ∀ j t,t∈S→|g j t|≤D := by
    intro j t ht
    unfold g
    have h := abs_sub (K*y (j+1) t+f (y j t)) (K*y j t)
    have h' := abs_add_le (K*y (j+1) t) (f (y j t))
    rw [abs_mul,abs_of_pos hK] at h'
    rw [abs_mul,abs_of_pos hK] at h
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_left (hyabs (j+1) t ht) hK.le,
      mul_le_mul_of_nonneg_left (hyabs j t ht) hK.le,hfb j t ht]
  let C := ((b^m)*(|B₁-B₀|/(b-a)+D*(b-a)))/(a^m)
  have hbpos : 0<b := ha0.trans hab
  have hC : 0≤C := by dsimp [C]; positivity
  have hvb : ∀ j t,t∈S→|v j t|≤C := fun j=>
    scalar_radial_velocity_bound (y (j+1)) (v j) (g j) m a b B₀ B₁ D ha0 hab hD (hj j).1 (hj j).2.1
      (hj j).2.2 (hgb j)
  let Y := fun t=>⨆ j : ℕ,y j t
  have hyl : ∀ t∈S,Tendsto (fun j=>y j t) atTop (𝓝 (Y t)) := by
    intro t ht
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun j=>(hybounds j t ht).2.2))
      ⟨U t,fun z hz=>by obtain ⟨j,rfl⟩ := hz; exact (hybounds j t ht).2.1⟩
  have hyl' : ∀ t∈S,Tendsto (fun j=>y (j+1) t) atTop (𝓝 (Y t)) :=
    fun t ht=>(hyl t ht).comp (tendsto_add_atTop_nat 1)
  have hYc : ContinuousOn Y S := by
    let C₀ := Real.toNNReal C
    have hh : LipschitzOnWith C₀ Y S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx z hz
      rw [Real.dist_eq,Real.dist_eq,show (C₀:ℝ)=C from Real.coe_toNNReal _ hC]
      have h := scalar_deriv_abs_bound (y 1) (v 0) a b C hC (fun t ht=>(hj 0).2.2 t ht |>.1) (hvb 0)
      have hh : ∀ j,|y (j+1) x-y (j+1) z|≤C*|x-z| := fun j=>
        scalar_deriv_abs_bound (y (j+1)) (v j) a b C hC (fun t ht=>(hj j).2.2 t ht |>.1) (hvb j) x hx z hz
      exact le_of_tendsto ((continuous_abs.tendsto _).comp ((hyl' x hx).sub (hyl' z hz))) (Filter.Eventually.of_forall hh)
    exact hh.continuousOn
  let Y₀ := fun t=>Y (scalarIntervalClamp a b t)
  let G := fun t=>f (Y₀ t)
  have hY₀ : Continuous Y₀ := scalar_extension_continuous a b hab.le Y hYc
  have hG : Continuous G := hf.comp hY₀
  have hYeq : ∀ t∈S,Y₀ t=Y t := fun t ht=>by simp [Y₀,scalarIntervalClamp_eq a b t ht]
  have hgl : ∀ t∈S,Tendsto (fun j=>g j t) atTop (𝓝 (G t)) := by
    intro t ht
    have h := ((tendsto_const_nhds (x:=K)).mul (hyl' t ht)).add
      ((hf.tendsto (Y t)).comp (hyl t ht)) |>.sub ((tendsto_const_nhds (x:=K)).mul (hyl t ht))
    have he : K*Y t+f (Y t)-K*Y t=G t := by unfold G; rw [hYeq t ht]; ring
    rw [←he]
    exact h
  obtain ⟨w,z,hw0,hw1,hwY,hwjet⟩ := radial_fixed_interval_limit (fun j=>y (j+1)) v g Y G m a b B₀ B₁ D C
    ha0 hab hD hC hG (fun j=>⟨(hj j).1,(hj j).2.1⟩) (fun j t ht=>(hj j).2.2 t ht)
    hgc hgb hvb hyl' hgl
  refine ⟨w,z,hw0,hw1,?_,?_⟩
  · intro t ht
    have hWL : ℓ t≤Y t := ge_of_tendsto (hyl t ht) (Filter.Eventually.of_forall (fun j=>(hybounds j t ht).1))
    have hWU : Y t≤U t := le_of_tendsto (hyl t ht) (Filter.Eventually.of_forall (fun j=>(hybounds j t ht).2.1))
    have hhe : G t=f (w t) := by unfold G; rw [hYeq t ht,hwY t ht]
    exact ⟨(hwY t ht ▸ hWL),((hwY t ht).symm ▸ hWU),(hwjet t ht).1,
      by rw [←hhe]; exact (hwjet t ht).2⟩
  · intro W hW hWB haW hbW t ht
    rw [hwY t ht]
    exact le_of_tendsto (hyl t ht) (Filter.Eventually.of_forall (fun j=>hymin W hW hWB haW hbW j t ht))

end Brezis.RadialEnergy

