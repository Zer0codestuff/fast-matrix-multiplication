import SecondConductorPhysical
/-! Exact physical-product dimension, bilinearity and zero-free property
of the second-conductor lift. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

noncomputable def MatrixTape.BrentExact.secondMatrixSpace
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Submodule K (Matrix S Q K) := Submodule.span K
      (Set.range fun x : (P → K) × T.secondZ eta => (h.secondRep eta x.1 x.2).val)

theorem MatrixTape.BrentExact.secondMatrixSpace_map_beta
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    (h.secondMatrixSpace eta).map T.betaLin =
      productSpan (T.maskSpace eta) (T.secondZ eta) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro B ⟨⟨u,z⟩,rfl⟩
    change T.betaLin ((h.secondRep eta u z).val) ∈ productSpan (T.maskSpace eta) (T.secondZ eta)
    rw [h.beta_secondRep]
    exact mul_mem_productSpan (show T.maskLin eta u ∈ T.maskSpace eta from ⟨u,rfl⟩) z.property
  · apply Submodule.span_le.mpr
    rintro w ⟨m,hm,z,hz,rfl⟩
    obtain ⟨u,rfl⟩ := hm
    refine ⟨(h.secondRep eta u ⟨z,hz⟩).val, Submodule.subset_span ⟨(u,⟨z,hz⟩),rfl⟩,?_⟩
    exact h.beta_secondRep eta u ⟨z,hz⟩

theorem MatrixTape.BrentExact.finrank_secondMatrixSpace
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Module.finrank K (h.secondMatrixSpace eta) =
      Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)) := by
  have he := (Submodule.equivMapOfInjective T.betaLin h.betaLin_injective
    (h.secondMatrixSpace eta)).finrank_eq
  rwa [h.secondMatrixSpace_map_beta] at he

noncomputable def MatrixTape.BrentExact.secondRepInput
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) (z : T.secondZ eta) :
    (P → K) →ₗ[K] (rightApply (S := S) eta).ker where
  toFun u := h.secondRep eta u z
  map_add' u v := by
    apply Subtype.ext
    apply h.betaLin_injective
    have hu := h.beta_secondRep eta u z
    have hv := h.beta_secondRep eta v z
    have huv := h.beta_secondRep eta (u+v) z
    change T.betaLin (h.secondRep eta (u+v) z).val =
      T.betaLin ((h.secondRep eta u z).val+(h.secondRep eta v z).val)
    simp only [map_add,h.beta_secondRep,add_mul]
  map_smul' c u := by
    apply Subtype.ext
    apply h.betaLin_injective
    have hu := h.beta_secondRep eta u z
    have hcu := h.beta_secondRep eta (c • u) z
    change T.betaLin (h.secondRep eta (c •u) z).val =
      T.betaLin (c •(h.secondRep eta u z).val)
    simp only [map_smul,h.beta_secondRep]
    ext i
    simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem MatrixTape.BrentExact.secondRep_nonzero
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (u : P → K) (hu : u ≠ 0) (z : T.secondZ eta) (hz : z.val ≠ 0) :
    (h.secondRep eta u z).val ≠ 0 := by
  intro he
  have hz' : z.val ∈ T.zeroBetaCode eta := conductor_le_of_one h1 z.property
  obtain ⟨B,hB,hcoef⟩ := Submodule.mem_map.mp hz'
  have hb := h.beta_secondRep eta u z
  rw [he,map_zero] at hb
  have hB' := hnz u hu B (fun i => by
    change T.maskLin eta u i * T.betaLin B i = 0
    rw [hcoef]
    exact (congrFun hb i).symm)
  apply hz
  rw [← hcoef,hB',map_zero]

#print axioms MatrixTape.BrentExact.finrank_secondMatrixSpace
#print axioms MatrixTape.BrentExact.secondRepInput
#print axioms MatrixTape.BrentExact.secondRep_nonzero
end M3Foundation
