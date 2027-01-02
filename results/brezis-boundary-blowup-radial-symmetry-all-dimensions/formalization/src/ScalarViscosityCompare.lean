import ScalarDirichlet

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators ContDiff
namespace Brezis.RadialEnergy

/-- Scalar radial viscosity sub- and supersolutions, with the same sign
    convention as the original semilinear elliptic equation. -/
def scalarSubsolution (A f y : ℝ→ℝ) (a b : ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ ∀ t∈Ioo a b,∀ φ : ℝ→ℝ,ContDiffAt ℝ 2 φ t→
    IsLocalMax (y-φ) t→f (y t)≤deriv (deriv φ) t+A t*deriv φ t

def scalarSupersolution (A f y : ℝ→ℝ) (a b : ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ ∀ t∈Ioo a b,∀ φ : ℝ→ℝ,ContDiffAt ℝ 2 φ t→
    IsLocalMin (y-φ) t→deriv (deriv φ) t+A t*deriv φ t≤f (y t)

/-- Classical scalar solution regularity at every interior point, from
    the two actual first-order derivative equations and continuity of
    their coefficients. -/
theorem scalar_linear_contDiffAt (A g y v : ℝ→ℝ) (K a b : ℝ) (hA : Continuous A) (hg : Continuous g)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t+g t) t) :
    ∀ x∈Ioo a b,ContDiffAt ℝ 2 y x := by
  let S := Ioo a b
  have hY : DifferentiableOn ℝ y S := fun x hx=>(h x (Ioo_subset_Icc_self hx)).1.differentiableAt.differentiableWithinAt
  have hV : DifferentiableOn ℝ v S := fun x hx=>(h x (Ioo_subset_Icc_self hx)).2.differentiableAt.differentiableWithinAt
  have hV' : ContinuousOn (deriv v) S := by
    have hc : ContinuousOn (fun t=>K*y t-A t*v t+g t) S :=
      ((continuousOn_const.mul hY.continuousOn).sub (hA.continuousOn.mul hV.continuousOn)).add hg.continuousOn
    exact hc.congr (fun t ht=>(h t (Ioo_subset_Icc_self ht)).2.deriv)
  have hv1 : ContDiffOn ℝ 1 v S := by
    rw [show (1:ℕ∞ω)=0+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hV,by norm_num,contDiffOn_zero.mpr hV'⟩
  have hy2 : ContDiffOn ℝ 2 y S := by
    rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hY,by norm_num,hv1.congr (fun t ht=>(h t (Ioo_subset_Icc_self ht)).1.deriv)⟩
  intro t ht
  exact hy2.contDiffAt (isOpen_Ioo.mem_nhds ht)

theorem scalar_linear_eq_at (A g y v : ℝ→ℝ) (K a b t : ℝ)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t+g t) t)
    (ht : t∈Ioo a b) :
    deriv (deriv y) t+A t*deriv y t=K*y t+g t := by
  rw [(linear_ode_deriv_second y v A g K a b t ht h).deriv]
  ring

/-- Compare a continuous viscosity subsolution with a genuine linear
    Dirichlet solution at every point. Only the displayed zeroth-order
    sign condition is used; the original nonlinearity need not be monotone. -/
theorem subsolution_linear_compare (A f ℓ g w v : ℝ→ℝ) (K a b : ℝ)
    (hab : a<b) (hK : 0<K) (hA : Continuous A) (hg : Continuous g)
    (hℓ : scalarSubsolution A f ℓ a b)
    (hw : ∀ t∈Icc a b,HasDerivAt w (v t) t ∧ HasDerivAt v (K*w t-A t*v t+g t) t)
    (ha : ℓ a≤w a) (hb : ℓ b≤w b)
    (hgℓ : ∀ t∈Ioo a b,g t≤f (ℓ t)-K*ℓ t) :
    ∀ t∈Icc a b,ℓ t≤w t := by
  intro t ht
  by_contra! hbad
  have hc : ContinuousOn (ℓ-w) (Icc a b) :=
    hℓ.1.sub (fun x hx=>(hw x hx).1.continuousAt.continuousWithinAt)
  obtain ⟨s,hs,hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hpos : 0<ℓ s-w s := (sub_pos.mpr hbad).trans_le (hsmax ht)
  have hsi : s∈Ioo a b := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
    · intro he; rw [←he] at hpos; linarith
    · intro he; rw [he] at hpos; linarith
  have htest := hℓ.2 s hsi w (scalar_linear_contDiffAt A g w v K a b hA hg hw s hsi)
    (hsmax.isLocalMax (Icc_mem_nhds hsi.1 hsi.2))
  rw [scalar_linear_eq_at A g w v K a b s hw hsi] at htest
  have h := hgℓ s hsi
  nlinarith [mul_pos hK hpos]

theorem supersolution_linear_compare (A f U g w v : ℝ→ℝ) (K a b : ℝ)
    (hab : a<b) (hK : 0<K) (hA : Continuous A) (hg : Continuous g)
    (hU : scalarSupersolution A f U a b)
    (hw : ∀ t∈Icc a b,HasDerivAt w (v t) t ∧ HasDerivAt v (K*w t-A t*v t+g t) t)
    (ha : w a≤U a) (hb : w b≤U b)
    (hgU : ∀ t∈Ioo a b,f (U t)-K*U t≤g t) :
    ∀ t∈Icc a b,w t≤U t := by
  intro t ht
  by_contra! hbad
  have hc : ContinuousOn (U-w) (Icc a b) :=
    hU.1.sub (fun x hx=>(hw x hx).1.continuousAt.continuousWithinAt)
  obtain ⟨s,hs,hsmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have hneg : U s-w s<0 := (hsmin ht).trans_lt (sub_neg.mpr hbad)
  have hsi : s∈Ioo a b := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
    · intro he; rw [←he] at hneg; linarith
    · intro he; rw [he] at hneg; linarith
  have htest := hU.2 s hsi w (scalar_linear_contDiffAt A g w v K a b hA hg hw s hsi)
    (hsmin.isLocalMin (Icc_mem_nhds hsi.1 hsi.2))
  rw [scalar_linear_eq_at A g w v K a b s hw hsi] at htest
  have h := hgU s hsi
  nlinarith [mul_neg_of_pos_of_neg hK hneg]

end Brezis.RadialEnergy

