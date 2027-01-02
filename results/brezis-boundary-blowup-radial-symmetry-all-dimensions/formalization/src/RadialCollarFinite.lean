import ScalarDirichletShift

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Finite lower and upper radial Dirichlet solutions for the actual
    minimum/maximum viscosity envelopes on a positive collar. -/
theorem radial_collar_finite_solutions (f L U : ℝ→ℝ) (m : ℕ) (T a b : ℝ)
    (ha : 0<a) (hab : a<b) (hf : ContDiff ℝ 1 f)
    (hfn : ∀ t,0≤f t) (hf0 : f T=0)
    (hL : scalarSupersolution (radialCoefficient m a) f L a b)
    (hU : scalarSubsolution (radialCoefficient m a) f U a b)
    (hLU : ∀ t∈Icc a b,T≤L t ∧ L t≤U t) :
    ∃ (H : ℝ) (y v z w : ℝ→ℝ),y a=T ∧ y b=L b ∧ z a=U a ∧ z b=H ∧
      (∀ t∈Icc a b,T≤y t ∧ y t≤L t ∧
        HasDerivAt y (v t) t ∧ HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t) ∧
      (∀ t∈Icc a b,U t≤z t ∧ z t≤H ∧
        HasDerivAt z (w t) t ∧ HasDerivAt w (f (z t)-(m:ℝ)/t*w t) t) ∧
      (∀ W : ℝ→ℝ,scalarSupersolution (radialCoefficient m a) f W a b→
        (∀ t∈Icc a b,U t≤W t ∧ W t≤H)→
        z a≤W a→z b≤W b→∀ t∈Icc a b,z t≤W t) := by
  obtain ⟨H,hH⟩ := isCompact_Icc.bddAbove_image hU.1
  have haI : a∈Icc a b := ⟨le_rfl,hab.le⟩
  have hbI : b∈Icc a b := ⟨hab.le,le_rfl⟩
  have hUH : ∀ t∈Icc a b,U t≤H := fun t ht=>hH (mem_image_of_mem _ ht)
  obtain ⟨K,hK,hanti⟩ := scalar_antitone_shift f T H hf
  obtain ⟨y,v,hya,hyb,hy,hymin⟩ := radial_dirichlet_between f (fun _=>T) L m K a b T H T (L b)
    ha hab hK hf.continuous (scalar_constant_sub f (radialCoefficient m a) a b T (le_of_eq hf0)) hL
    (fun t ht=>⟨le_rfl,(hLU t ht).1,(hLU t ht).2.trans (hUH t ht)⟩)
    ⟨le_rfl,(hLU a haI).1⟩ ⟨(hLU b hbI).1,le_rfl⟩ hanti
  obtain ⟨z,w,hza,hzb,hz,hzmin⟩ := radial_dirichlet_between f U (fun _=>H) m K a b T H (U a) H
    ha hab hK hf.continuous hU (scalar_constant_super f (radialCoefficient m a) a b H (hfn H))
    (fun t ht=>⟨(hLU t ht).1.trans (hLU t ht).2,hUH t ht,le_rfl⟩)
    ⟨le_rfl,hUH a haI⟩ ⟨hUH b hbI,le_rfl⟩ hanti
  refine ⟨H,y,v,z,w,hya,hyb,hza,hzb,hy,hz,?_⟩
  intro W hW hWb hWa hWb'
  exact hzmin W hW hWb (hza ▸ hWa) (hzb ▸ hWb')

end Brezis.RadialEnergy
