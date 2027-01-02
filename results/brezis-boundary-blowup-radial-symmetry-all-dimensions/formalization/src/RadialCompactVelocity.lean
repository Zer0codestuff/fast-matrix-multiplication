import RadialCompactLocalBound

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- On every compact subinterval the genuine scalar equation and local
    value bounds give common value and derivative bounds for the pair
    (radial value, radial velocity). -/
theorem radial_pair_local_bounds (f : ℝ→ℝ) (m : ℕ) (a d : ℝ) (ha : 0<a)
    (y v : ℕ→ℝ→ℝ) (hfc : Continuous f)
    (hjet : ∀ l r,a < l → r < d → ∀ᶠ j in atTop,∀ t∈Icc l r,
      HasDerivAt (y j) (v j t) t ∧ HasDerivAt (v j) (f (y j t)-(m:ℝ)/t*v j t) t)
    (hbound : ∀ l r,a < l → r < d → ∃ C≥0,∀ᶠ j in atTop,∀ t∈Icc l r,|y j t|≤C) :
    ∀ l r,a < l → l < r → r < d → ∃ C≥0,∃ K≥0,∀ᶠ j in atTop,
      (∀ t∈Icc l r,‖(y j t,v j t)‖≤C) ∧
      (∀ s∈Icc l r,∀ t∈Icc l r,‖(y j s,v j s)-(y j t,v j t)‖≤K*|s-t|) := by
  intro l r hl hlr hr
  have hl0 := ha.trans hl
  have hr0 := hl0.trans hlr
  have hdiff := sub_pos.mpr hlr
  obtain ⟨C,hC,hCb⟩ := hbound l r hl hr
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
    (hfc.abs.continuousOn : ContinuousOn (fun t=>|f t|) (Icc (-C) C))
  let D' := max D 0
  have hD' : 0≤D' := le_max_right _ _
  let V := (r^m*(2*C/(r-l)+D'*(r-l)))/(l^m)
  have hV : 0≤V := by dsimp [V]; positivity
  let K := max V (D'+(m:ℝ)/l*V)
  have hK : 0≤K := hV.trans (le_max_left _ _)
  let M := max C V
  have hM : 0≤M := hC.trans (le_max_left _ _)
  refine ⟨M,hM,K,hK,?_⟩
  filter_upwards [hCb,hjet l r hl hr] with j hj hjjet
  have hfB : ∀ t∈Icc l r,|f (y j t)|≤D' := fun t ht=>
    (hD (mem_image_of_mem _ (abs_le.mp (hj t ht)))).trans (le_max_left _ _)
  have hv : ∀ t∈Icc l r,|v j t|≤V := by
    intro t ht
    have hh := scalar_radial_velocity_bound (y j) (v j) (fun s=>f (y j s)) m l r
      (y j l) (y j r) D' hl0 hlr hD' rfl rfl hjjet hfB t ht
    have hh' : |y j r-y j l|≤2*C := (abs_sub _ _).trans (by have h1 := hj l ⟨le_rfl,hlr.le⟩; have h2 := hj r ⟨hlr.le,le_rfl⟩; linarith)
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right hh' (sub_nonneg.mpr hlr.le)) le_rfl) (by positivity))
      (by positivity))
  have hva : ∀ t∈Icc l r,|f (y j t)-(m:ℝ)/t*v j t|≤D'+(m:ℝ)/l*V := by
    intro t ht
    have ht0 : 0<t := hl0.trans_le ht.1
    have h := abs_sub (f (y j t)) ((m:ℝ)/t*v j t)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)/t)] at h
    exact h.trans (add_le_add (hfB t ht) (mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) hl0 ht.1) (hv t ht)
      (abs_nonneg _) (by positivity)))
  constructor
  · intro t ht
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hj t ht |>.trans (le_max_left _ _)) (hv t ht |>.trans (le_max_right _ _))
  · intro s hs t ht
    have hy' := scalar_deriv_abs_bound (y j) (v j) l r V hV
      (fun x hx=>(hjjet x hx).1) hv s hs t ht
    have hv' := scalar_deriv_abs_bound (v j) (fun x=>f (y j x)-(m:ℝ)/x*v j x)
      l r (D'+(m:ℝ)/l*V) (by positivity)
      (fun x hx=>(hjjet x hx).2) hva s hs t ht
    rw [Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hy'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (hv'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

end Brezis.RadialEnergy
