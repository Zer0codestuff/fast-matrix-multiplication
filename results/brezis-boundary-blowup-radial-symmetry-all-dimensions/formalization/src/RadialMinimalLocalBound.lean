import RadialSupersolutionPatch

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators ContDiff
namespace Brezis.RadialEnergy

/-- Uniform local upper bound for minimal radial Dirichlet solutions:
    the bound depends only on the local lower envelope and the reaction,
    never on the outer Dirichlet height or the finite upper barrier. -/
theorem radial_minimal_local_bound (F f L : ℝ→ℝ) (m : ℕ) (T a d c : ℝ)
    (ha : 0<a) (hac : a<c) (hcd : c<d)
    (hfc : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hf : ∀ t≥T,0≤f t) (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hL : ContinuousOn L (Ioo a d)) :
    ∃ ℓ r R M : ℝ,a<ℓ ∧ ℓ<c ∧ c<r ∧ r<R ∧ R<d ∧
      ∀ (b H : ℝ) (U y v : ℝ→ℝ),R<b→
        (∀ t∈Icc a b,L t≤y t ∧ y t≤U t ∧ U t≤H ∧
          HasDerivAt y (v t) t ∧ HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t) →
        (∀ Z : ℝ→ℝ,scalarSupersolution (radialCoefficient m a) f Z a b→
          (∀ t∈Icc a b,L t≤Z t ∧ Z t≤U t)→
          y a≤Z a→y b≤Z b→∀ t∈Icc a b,y t≤Z t) →
        ∀ t∈Icc ℓ r,y t≤M := by
  let a' := (a+c)/2
  let d' := (c+d)/2
  have ha' : a<a' := by dsimp [a']; linarith
  have ha'c : a'<c := by dsimp [a']; linarith
  have hcd' : c<d' := by dsimp [d']; linarith
  have hd' : d'<d := by dsimp [d']; linarith
  have hL' := hL.mono (show Icc a' d'⊆Ioo a d from fun t ht=>⟨ha'.trans_le ht.1,ht.2.trans_lt hd'⟩)
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hL'
  obtain ⟨ℓ,r,hℓ,hℓc,hcr,hr,W,w,hWb,hWj,hWℓ,hWr⟩ := radial_local_blowup_supersolution
    F f m T A a' c d' (lt_trans ha ha') ha'c hcd'
    hfc hF hmono hpos hf hI
  let ℓ' := (ℓ+c)/2
  let r' := (c+r)/2
  have hll : ℓ<ℓ' := by dsimp [ℓ']; linarith
  have hrr : r'<r := by dsimp [r']; linarith
  have hWc : ∀ t∈Ioo ℓ r,ContinuousAt W t := fun t ht=>(hWj t ht).1.continuousAt
  have hW' : ContinuousOn W (Icc ℓ' r') := fun t ht=>(hWc t ⟨hll.trans_le ht.1,ht.2.trans_lt hrr⟩).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hW'
  -- Require the finite outer radius to contain the entire local patch.
  -- We use a second fixed right cutoff strictly beyond the patch in the
  -- conclusion below; the uniform bound is at the center.
  refine ⟨ℓ',r',r,M,ha'.trans (hℓ.trans hll),by dsimp [ℓ']; linarith,by dsimp [r']; linarith,hrr,hr.trans hd',?_⟩
  intro b H U y v hb hy hymin
  have hyjets : ∀ t∈Ioo a b,HasDerivAt y (v t) t ∧
    ∃ g,HasDerivAt v g t ∧ g+radialCoefficient m a t*v t≤f (y t) := by
    intro t ht
    have hh := hy t (Ioo_subset_Icc_self ht)
    refine ⟨hh.2.2.2.1,_,hh.2.2.2.2,?_⟩
    rw [radialCoefficient_eq m a t ha ht.1.le]
    linarith
  have hys : scalarSupersolution (radialCoefficient m a) f y a b :=
    ⟨fun t ht=>(hy t ht).2.2.2.1.continuousAt.continuousWithinAt,
      fun t ht=>scalar_super_test_from_jets f (radialCoefficient m a) y v a b t ht hyjets⟩
  have hWjets : ∀ t∈Ioo ℓ r,HasDerivAt W (w t) t ∧
    ∃ g,HasDerivAt w g t ∧ g+radialCoefficient m a t*w t≤f (W t) := by
    intro t ht
    rw [radialCoefficient_eq m a t ha (ha'.trans (hℓ.trans ht.1)).le]
    exact hWj t ht
  obtain ⟨hz,hzy,hza,hzb⟩ := scalar_patch_blowup f (radialCoefficient m a) y W a b ℓ r H
    (ha'.trans hℓ) (hℓc.trans hcr) hb hys
    (fun t ht=>(hy t ht).2.1.trans (hy t ht).2.2.1)
    hWc (fun t ht=>scalar_super_test_from_jets f (radialCoefficient m a) W w ℓ r t ht hWjets) hWℓ hWr
  let Z : ℝ→ℝ := fun t=>if t∈Ioo ℓ r then min (y t) (W t) else y t
  have hzbound : ∀ t∈Icc a b,L t≤Z t ∧ Z t≤U t := by
    intro t ht
    refine ⟨?_,(hzy t).trans (hy t ht).2.1⟩
    dsimp only [Z]
    split_ifs with h
    · exact le_min (hy t ht).1 ((hA (mem_image_of_mem L
          ⟨hℓ.le.trans h.1.le,h.2.le.trans hr.le⟩)).trans (hWb t))
    · exact (hy t ht).1
  have hmin := hymin Z hz hzbound hza.symm.le hzb.symm.le
  intro t ht
  -- [ell', r'] is the compact set on which W is bounded; for the right
  -- edge of the patch use the separate endpoint cutoff in the theorem.
  have htt : t∈Icc ℓ' r' := ht
  have htI : t∈Icc a b := ⟨ha'.le.trans (hℓ.le.trans (hll.le.trans ht.1)),ht.2.trans (hrr.le.trans hb.le)⟩
  have hZt : Z t=min (y t) (W t) := if_pos ⟨hll.trans_le ht.1,ht.2.trans_lt hrr⟩
  exact ((hmin t htI).trans (hZt.le.trans (min_le_right _ _))).trans (hM (mem_image_of_mem _ htt))

end Brezis.RadialEnergy
