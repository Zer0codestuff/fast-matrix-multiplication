import SecondConductorBound
/-! Literal physical lift of second-conductor words, with the output
kernel Bη=0 included in the type, and the native multiplication identity. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def MatrixTape.secondZ (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (I → K) := conductor (T.zeroBetaCode eta) (T.maskSpace eta)

noncomputable def MatrixTape.BrentExact.secondRep [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u : P → K) :
    T.secondZ eta →ₗ[K] (rightApply (S := S) eta).ker := by
  let e : (rightApply (S := S) eta).ker ≃ₗ[K] T.zeroBetaCode eta :=
    Submodule.equivMapOfInjective T.betaLin h.betaLin_injective _
  let f : T.secondZ eta →ₗ[K] T.zeroBetaCode eta := {
    toFun z := ⟨T.maskLin eta u * z.val,z.property _ ⟨u,rfl⟩⟩
    map_add' a b := by
      apply Subtype.ext
      exact mul_add _ _ _
    map_smul' c a := by
      apply Subtype.ext
      ext i
      simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  exact e.symm.toLinearMap.comp f

theorem MatrixTape.BrentExact.beta_secondRep [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u : P → K) (z : T.secondZ eta) :
    T.betaLin ((h.secondRep eta u z).val) = T.maskLin eta u * z.val := by
  simp only [MatrixTape.BrentExact.secondRep,LinearMap.comp_apply]
  exact Submodule.map_equivMapOfInjective_symm_apply _ _ _ _

theorem MatrixTape.BrentExact.secondRep_zero [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u : P → K) (z : T.secondZ eta) :
    (h.secondRep eta u z).val.mulVec eta = 0 :=
  (h.secondRep eta u z).property

noncomputable def MatrixTape.BrentExact.secondResponse [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u : P → K) (theta : Q → K) :
    T.secondZ eta →ₗ[K] (S → K) :=
  (rightApply (S := S) theta).comp
    ((rightApply (S := S) eta).ker.subtype.comp (h.secondRep eta u))

theorem MatrixTape.BrentExact.secondResponse_apply [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u : P → K) (theta : Q → K) (z : T.secondZ eta) :
    h.secondResponse eta u theta z = (h.secondRep eta u z).val.mulVec theta := rfl

theorem MatrixTape.BrentExact.second_native_outer [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (u v : P → K) (theta : Q → K) (z : T.secondZ eta) :
    (∑ i, (T.alpha (Matrix.vecMulVec theta v) i * T.maskLin eta u i * z.val i) • T.W i) =
      Matrix.vecMulVec (h.secondResponse eta u theta z) v := by
  have hh := h.mul_eq (Matrix.vecMulVec theta v) (h.secondRep eta u z).val
  have hb : ∀ i, T.beta (h.secondRep eta u z).val i = T.maskLin eta u i * z.val i :=
    fun i => congrFun (h.beta_secondRep eta u z) i
  simp_rw [hb,mul_assoc] at hh ⊢
  rw [hh,Matrix.mul_vecMulVec]
  rfl

#print axioms MatrixTape.BrentExact.secondRep
#print axioms MatrixTape.BrentExact.beta_secondRep
#print axioms MatrixTape.BrentExact.second_native_outer
end M3Foundation
