import ScalarLinearODE

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Literal two-sided Dirichlet data for the scalar linear equation
    y''+A(t)y'-K y=g. The genuine homogeneous solution is positive at the
    endpoint, so the two IVPs can be combined with one scalar coefficient. -/
theorem scalar_linear_dirichlet (A g : ℝ→ℝ) (K a b B₀ B₁ : ℝ)
    (hab : a<b) (hK : 0<K) (hA : Continuous A) (hg : Continuous g) :
    ∃ y v : ℝ→ℝ,y a=B₀ ∧ y b=B₁ ∧
      ∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t+g t) t := by
  obtain ⟨y₀,v₀,hy₀,hv₀,h₀⟩ := scalar_linear_ivp A g K a b B₀ 0 hab.le hA hg
  obtain ⟨w,z,hw,hz,h₁⟩ := scalar_linear_ivp A (fun _=>0) K a b 0 1 hab.le hA continuous_const
  have hwpos : 0<w b := scalar_linear_hom_positive_at_end A K a b hK hab w z hw hz
    (fun t ht=>⟨(h₁ t ht).1,by simpa using (h₁ t ht).2⟩)
  let c := (B₁-y₀ b)/w b
  let y := fun t=>y₀ t+c*w t
  let v := fun t=>v₀ t+c*z t
  refine ⟨y,v,?_,?_,?_⟩
  · simp [y,hy₀,hw]
  · unfold y c
    field_simp [hwpos.ne']
    ring
  · intro t ht
    have hh := (h₀ t ht).1.add ((h₁ t ht).1.const_mul c)
    have hhv := (h₀ t ht).2.add ((h₁ t ht).2.const_mul c)
    refine ⟨hh,?_⟩
    convert hhv using 1
    unfold y v
    ring

/-- Necessary scalar second-derivative signs for C² tests. -/
theorem scalar_second_nonpos_of_local_max (y : ℝ→ℝ) (x : ℝ)
    (hmax : IsLocalMax y x) (hc : ContinuousAt y x) : deriv (deriv y) x≤0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have heq : y=ᶠ[𝓝 x] fun _=>y x := by
    filter_upwards [hmax,hmin] with z hhi hlo
    exact le_antisymm hhi hlo
  have hh := heq.deriv.deriv_eq
  simp at hh
  linarith

theorem scalar_linear_maximum (A y v : ℝ→ℝ) (K a b : ℝ)
    (hab : a<b) (hK : 0<K) (ha : y a≤0) (hb : y b≤0)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t)
    (h₂ : ∀ t∈Ioo a b,DifferentiableAt ℝ v t ∧ K*y t≤deriv v t+A t*v t) :
    ∀ x∈Icc a b,y x≤0 := by
  intro x hx
  by_contra! hpos
  have hc : ContinuousOn y (Icc a b) := fun t ht=>(h t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hyt : 0<y t := hpos.trans_le (htmax hx)
  have hti : t∈Ioo a b := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro he; rw [←he] at hyt; linarith
    · intro he; rw [he] at hyt; linarith
  have hlocal : IsLocalMax y t := htmax.isLocalMax (Icc_mem_nhds hti.1 hti.2)
  have hdy : deriv y t=0 := hlocal.deriv_eq_zero
  have hv : v t=0 := (h t ht).deriv.symm.trans hdy
  have he : deriv y=ᶠ[𝓝 t] v := by
    filter_upwards [Icc_mem_nhds hti.1 hti.2] with z hz
    exact (h z hz).deriv
  have h2 := scalar_second_nonpos_of_local_max y t hlocal (h t ht).continuousAt
  rw [he.deriv_eq] at h2
  have hh := (h₂ t hti).2
  rw [hv,mul_zero,add_zero] at hh
  nlinarith [mul_pos hK hyt]

/-- Comparison for two classical linear Dirichlet solutions. The negative
    zero-order coefficient is the mechanism; the original f need not be
    monotone. -/
theorem scalar_linear_compare (A y v z w g₁ g₂ : ℝ→ℝ) (K a b : ℝ)
    (hab : a<b) (hK : 0<K) (ha : y a≤z a) (hb : y b≤z b)
    (hy : ∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t+g₁ t) t)
    (hz : ∀ t∈Icc a b,HasDerivAt z (w t) t ∧ HasDerivAt w (K*z t-A t*w t+g₂ t) t)
    (hg : ∀ t∈Ioo a b,g₂ t≤g₁ t) :
    ∀ t∈Icc a b,y t≤z t := by
  let u := fun t=>y t-z t
  let V := fun t=>v t-w t
  have hu : ∀ t∈Icc a b,HasDerivAt u (V t) t := fun t ht=>
    (hy t ht).1.sub (hz t ht).1
  have hv : ∀ t∈Ioo a b,DifferentiableAt ℝ V t ∧ K*u t≤deriv V t+A t*V t := by
    intro t ht
    have hyt := hy t (Ioo_subset_Icc_self ht)
    have hzt := hz t (Ioo_subset_Icc_self ht)
    have hh := hyt.2.sub hzt.2
    change HasDerivAt V (K*y t-A t*v t+g₁ t-(K*z t-A t*w t+g₂ t)) t at hh
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.deriv]
    dsimp [u,V]
    linarith [hg t ht]
  intro t ht
  exact sub_nonpos.mp (scalar_linear_maximum A u V K a b hab hK (sub_nonpos.mpr ha)
    (sub_nonpos.mpr hb) hu hv t ht)

end Brezis.RadialEnergy

