import FibreCapacity

/-! Exact native multiplication identities projected to one exterior
coordinate fibre. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

abbrev PlaneOutputSpace (K S : Type*) := (S→K)×(S→K)

def fibreWRange (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) : Submodule K (PlaneOutputSpace K S) :=
  (fibreSupported t l).map (exteriorWMap T G a b)

theorem exteriorWMap_single (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (j:Outside G) :
    exteriorWMap T G a b (Pi.single j (1:K))=planeOutput a b (T.W j.val) := by
  classical
  change (∑ i:Outside G,(Pi.single j (1:K):Outside G→K) i • planeOutput a b (T.W i.val))=_
  simp [Pi.single_apply,ite_smul]

theorem fibreWRange_eq_labelSpan (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) :
    fibreWRange T G a b t l=labelSpan (K:=K) (fun i=>planeOutput a b (T.W i)) (fibreLabels G t l) := by
  classical
  apply le_antisymm
  · rintro y ⟨v,hv,rfl⟩
    change (∑ j:Outside G,v j • planeOutput a b (T.W j.val))∈_
    apply Submodule.sum_mem
    intro j hj
    by_cases he:t j=l
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨
        ⟨j.val,(mem_fibreLabels G t l j.val).mpr ⟨j,rfl,he⟩⟩,rfl⟩)
    · rw [hv j he,zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    obtain ⟨j,hji,hjt⟩ := (mem_fibreLabels G t l i.val).mp i.property
    refine ⟨Pi.single j 1,?_,?_⟩
    · intro k hk
      have hkj:k≠j := fun he=>hk (he.symm ▸ hjt)
      simp [Pi.single_apply,hkj]
    · rw [exteriorWMap_single,hji]

def isFibreProjector (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S) : Prop :=
  ∀ v:Outside G→K,f (exteriorWMap T G a b v)=
    exteriorWMap T G a b (fibreLin t l v)

theorem exists_fibreProjector (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (u v:Outside G→K) (hu:∀ j,u j≠0)
    (hDu:(betaRestrict T (Finset.univ \ G)).range.map (diagLin u)=(exteriorWMap T G a b).ker)
    (hDv:(betaRestrict T (Finset.univ \ G)).range.map (diagLin v)=(exteriorWMap T G a b).ker)
    (l:K) :
    ∃ f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S,
      isFibreProjector T G a b (fun j=>v j/u j) l f := by
  exact exists_quotientFibre_extension (exteriorWMap T G a b) _ l
    (fun w hw=>diag_relation_fibre_closed _ _ u v hu hDu hDv l w hw)

theorem fibreProjector_on_W [DecidableEq K] (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f) (j:Outside G) :
    f (planeOutput a b (T.W j.val)) =
      if h:t j=l then planeOutput a b (T.W j.val) else 0 := by
  classical
  rw [←exteriorWMap_single T G a b j,hf]
  by_cases h:t j=l
  · have he : fibreLin t l (Pi.single j (1:K))=Pi.single j 1 := by
      apply fibrePart_eq
      intro i hi
      have hij:i≠j := fun he=>hi (he.symm ▸ h)
      simp [Pi.single_apply,hij]
    simp [h,he]
  · have he : fibreLin t l (Pi.single j (1:K))=0 := by
      funext i
      by_cases hi:t i=l
      · have hij:i≠j := fun he=>h (he ▸ hi)
        simp [fibreLin,fibrePart,hi,Pi.single_apply,hij]
      · simp [fibreLin,fibrePart,hi]
    simp [h,he]

theorem fibreProjector_range (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f) (y:PlaneOutputSpace K S)
    (hy:y∈exteriorProjection T G a b) :
    f y∈fibreWRange T G a b t l := by
  rw [←exteriorWMap_range] at hy
  obtain ⟨v,rfl⟩ := hy
  rw [hf]
  exact ⟨_,fibrePart_supported t v l,rfl⟩

theorem fibreProjector_eq_on_fibre (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (l:K) (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f) (y:PlaneOutputSpace K S)
    (hy:y∈fibreWRange T G a b t l) : f y=y := by
  obtain ⟨v,hv,rfl⟩ := hy
  rw [hf]
  exact congrArg _ (fibrePart_eq t v l hv)

theorem native_group_projection
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (t:Outside G→K) (l:K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f)
    (A:Matrix Q P K) (B:Matrix S Q K)
    (hG:∀ i∈G,T.alpha A i*T.beta B i=0) :
    f (planeOutput a b (B*A)) =
      ∑ i∈fibreLabels G t l,(T.alpha A i*T.beta B i) • planeOutput a b (T.W i) := by
  classical
  have he : (∑ i∈Finset.univ \ G,(T.alpha A i*T.beta B i) • T.W i)=B*A := by
    rw [←hT.mul_eq]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    rw [hG i (by simpa using hnot),zero_smul]
  rw [←he,map_sum,map_sum]
  simp_rw [map_smul]
  have hfib (i:I) (hi:i∈fibreLabels G t l) :
      f (planeOutput a b (T.W i))=planeOutput a b (T.W i) := by
    obtain ⟨j,rfl,hj⟩ := (mem_fibreLabels G t l i).mp hi
    simp [fibreProjector_on_W T G a b t l f hf j,hj]
  have hzero (i:I) (hi:i∈Finset.univ \ G) (hnot:i∉fibreLabels G t l) :
      f (planeOutput a b (T.W i))=0 := by
    let j:Outside G := ⟨i,hi⟩
    have hj:t j≠l := fun he=>hnot ((mem_fibreLabels G t l i).mpr ⟨j,rfl,he⟩)
    simpa [j,hj] using fibreProjector_on_W T G a b t l f hf j
  calc
    _ = ∑ i∈fibreLabels G t l,(T.alpha A i*T.beta B i) • f (planeOutput a b (T.W i)) := by
      symm
      apply Finset.sum_subset (fibreLabels_subset G t l)
      intro i hi hnot
      rw [hzero i hi hnot,smul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hfib i hi]

/-- If every fibre annihilated a nonzero exterior vector, their sum
would annihilate it as well. -/
theorem exists_nonzero_fibreProjection (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K)
    (t:Outside G→K) (f:K→PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:∀ l,isFibreProjector T G a b t l (f l))
    (y:PlaneOutputSpace K S) (hy:y∈exteriorProjection T G a b) (hy0:y≠0) :
    ∃ j:Outside G,f (t j) y≠0 := by
  classical
  rw [←exteriorWMap_range] at hy
  obtain ⟨v,rfl⟩ := hy
  by_contra! hn
  apply hy0
  have he := congrArg (exteriorWMap T G a b) (sum_fibrePart t v)
  rw [map_sum] at he
  rw [←he]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
  change exteriorWMap T G a b (fibreLin t (t j) v) = 0
  rw [←hf]
  exact hn j

#print axioms fibreWRange_eq_labelSpan
#print axioms exteriorWMap_single
#print axioms exists_fibreProjector
#print axioms fibreProjector_on_W
#print axioms fibreProjector_range
#print axioms fibreProjector_eq_on_fibre
#print axioms native_group_projection
#print axioms exists_nonzero_fibreProjection
end M3SharpPlane
