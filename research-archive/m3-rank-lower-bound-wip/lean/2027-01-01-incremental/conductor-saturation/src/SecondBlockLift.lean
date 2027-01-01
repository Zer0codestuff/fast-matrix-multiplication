import SecondResponseGeometry
import SymmetrizedBlockRank
/-! The physical q-block of the second conductor: parametrize its two
coefficient words by a pair of native input rows. All matrix values are
in the literal right-kernel B eta=0. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

noncomputable def MatrixTape.BrentExact.secondWordPair
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (z0 z1 : T.secondZ eta) : ((P → K) × (P → K)) →ₗ[K] (rightApply (S:=S) eta).ker :=
  (h.secondRepInput eta z0).comp (LinearMap.fst K _ _) +
    (h.secondRepInput eta z1).comp (LinearMap.snd K _ _)

theorem MatrixTape.BrentExact.secondWordPair_apply
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (z0 z1 : T.secondZ eta) (u v : P → K) :
    h.secondWordPair eta z0 z1 (u,v)=h.secondRep eta u z0+h.secondRep eta v z1 := rfl

noncomputable def MatrixTape.BrentExact.secondWordPairMatrix
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (z0 z1 : T.secondZ eta) : ((P → K) × (P → K)) →ₗ[K] Matrix S Q K :=
  (rightApply (S:=S) eta).ker.subtype.comp (h.secondWordPair eta z0 z1)

theorem MatrixTape.BrentExact.secondWordPairMatrix_range
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (z0 z1 : T.secondZ eta)
    (hspan : ∀ z : T.secondZ eta, ∃ a b : K, z=a•z0+b•z1) :
    (h.secondWordPairMatrix eta z0 z1).range=h.secondMatrixSpace eta := by
  apply le_antisymm
  · rintro B ⟨⟨u,v⟩,rfl⟩
    change ((h.secondRep eta u z0).val+(h.secondRep eta v z1).val) ∈ _
    exact (h.secondMatrixSpace eta).add_mem
      (Submodule.subset_span ⟨(u,z0),rfl⟩)
      (Submodule.subset_span ⟨(v,z1),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro B ⟨⟨u,z⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := hspan z
    refine ⟨(a•u,b•u),?_⟩
    change ((h.secondRepInput eta z0) (a•u)+(h.secondRepInput eta z1) (b•u)).val =
      (h.secondRep eta u (a•z0+b•z1)).val
    simp only [map_add,map_smul] <;> rfl

noncomputable def MatrixTape.BrentExact.secondThetaBlock
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta : Q → K)
    (z : T.secondZ eta) : (P → K) →ₗ[K] (S → K) :=
  (rightApply (S:=S) theta).comp
    ((rightApply (S:=S) eta).ker.subtype.comp (h.secondRepInput eta z))

theorem MatrixTape.BrentExact.secondThetaBlock_apply
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta : Q → K)
    (z : T.secondZ eta) (u : P → K) :
    h.secondThetaBlock eta theta z u = h.secondResponse eta u theta z := rfl

noncomputable def pairEval (theta0 theta1 : Q → K) :
    Matrix S Q K →ₗ[K] ((S→K) × (S→K)) :=
  (rightApply theta0).prod (rightApply theta1)

theorem MatrixTape.BrentExact.secondThetaBlock_eq_lift
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta0 theta1 : Q → K)
    (z0 z1 : T.secondZ eta) :
    mixedPairBlock (h.secondThetaBlock eta theta0 z0) (h.secondThetaBlock eta theta0 z1)
      (h.secondThetaBlock eta theta1 z0) (h.secondThetaBlock eta theta1 z1) =
    (pairEval theta0 theta1).comp (h.secondWordPairMatrix eta z0 z1) := by
  apply LinearMap.ext
  rintro ⟨u,v⟩
  apply Prod.ext
  · change (h.secondRep eta u z0).val.mulVec theta0+(h.secondRep eta v z1).val.mulVec theta0 =
      ((h.secondRep eta u z0).val+(h.secondRep eta v z1).val).mulVec theta0
    rw [Matrix.add_mulVec]
  · change (h.secondRep eta u z0).val.mulVec theta1+(h.secondRep eta v z1).val.mulVec theta1 =
      ((h.secondRep eta u z0).val+(h.secondRep eta v z1).val).mulVec theta1
    rw [Matrix.add_mulVec]

#print axioms MatrixTape.BrentExact.secondWordPairMatrix_range
#print axioms MatrixTape.BrentExact.secondThetaBlock_eq_lift
end M3Foundation
