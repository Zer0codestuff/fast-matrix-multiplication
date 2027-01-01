import SecondBlockLift
import SecondResponseBudget
/-! Native block rank equals q, and block-index-transposed rank is at
most l. The assumptions on eta/theta and z0/z1 are explicit bases. -/
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

theorem pairEval_eq_zero_of_basis (eta theta0 theta1 : Q → K)
    (hspan : ∀ x : Q→K, ∃ a b c : K, x=a•eta+b•theta0+c•theta1)
    (B : Matrix S Q K) (heta : B.mulVec eta=0)
    (hzero : pairEval theta0 theta1 B=0) : B=0 := by
  have h0 : B.mulVec theta0=0 := congrArg Prod.fst hzero
  have h1 : B.mulVec theta1=0 := congrArg Prod.snd hzero
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  obtain ⟨a,b,c,rfl⟩ := hspan x
  change B.mulVec (a•eta+b•theta0+c•theta1)=(0:Matrix S Q K).mulVec _
  simp [Matrix.mulVec_add,Matrix.mulVec_smul,heta,h0,h1]

theorem MatrixTape.BrentExact.secondMatrixSpace_le_ker
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    h.secondMatrixSpace eta ≤ (rightApply (S:=S) eta).ker := by
  apply Submodule.span_le.mpr
  rintro B ⟨⟨u,z⟩,rfl⟩
  exact h.secondRep_zero eta u z

theorem MatrixTape.BrentExact.secondBlock_rank_eq
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta0 theta1 : Q → K)
    (z0 z1 : T.secondZ eta)
    (hZ : ∀ z : T.secondZ eta, ∃ a b : K, z=a•z0+b•z1)
    (hTheta : ∀ x : Q→K, ∃ a b c : K, x=a•eta+b•theta0+c•theta1) :
    Module.finrank K (mixedPairBlock (h.secondThetaBlock eta theta0 z0)
        (h.secondThetaBlock eta theta0 z1) (h.secondThetaBlock eta theta1 z0)
        (h.secondThetaBlock eta theta1 z1)).range =
      Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)) := by
  rw [h.secondThetaBlock_eq_lift,LinearMap.range_comp,h.secondWordPairMatrix_range eta z0 z1 hZ,
    ← h.finrank_secondMatrixSpace eta]
  let L := h.secondMatrixSpace eta
  let g := (pairEval theta0 theta1).comp L.subtype
  have he : g.range=L.map (pairEval theta0 theta1) := by
    change ((pairEval theta0 theta1).comp L.subtype).range=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro B hB
    apply Subtype.ext
    have heta : B.val.mulVec eta=0 := h.secondMatrixSpace_le_ker eta B.property
    exact pairEval_eq_zero_of_basis eta theta0 theta1 hTheta B.val heta hB
  rw [← he]
  exact LinearMap.finrank_range_of_inj (f:=g) hi

noncomputable def responsePairEval {Z : Type*} [AddCommGroup Z] [Module K Z]
    (z0 z1 : Z) : (Z→ₗ[K] (S→K)) →ₗ[K] ((S→K)×(S→K)) where
  toFun f := (f z0,f z1)
  map_add' f g := rfl
  map_smul' a f := rfl

theorem MatrixTape.BrentExact.secondBlock_transpose_rank_le
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta0 theta1 : Q → K)
    (z0 z1 : T.secondZ eta) :
    Module.finrank K (mixedPairBlock (h.secondThetaBlock eta theta0 z0)
        (h.secondThetaBlock eta theta1 z0) (h.secondThetaBlock eta theta0 z1)
        (h.secondThetaBlock eta theta1 z1)).range ≤
      Module.finrank K (h.secondResponseSpace eta) := by
  let L := h.secondResponseSpace eta
  let R := responsePairEval (K:=K) (S:=S) z0 z1
  have he : (mixedPairBlock (h.secondThetaBlock eta theta0 z0)
        (h.secondThetaBlock eta theta1 z0) (h.secondThetaBlock eta theta0 z1)
        (h.secondThetaBlock eta theta1 z1)).range ≤ L.map R := by
    rintro y ⟨⟨u,v⟩,rfl⟩
    refine ⟨h.secondResponse eta u theta0+h.secondResponse eta v theta1,?_,rfl⟩
    exact L.add_mem (Submodule.subset_span ⟨(u,theta0),rfl⟩)
      (Submodule.subset_span ⟨(v,theta1),rfl⟩)
  exact le_trans (Submodule.finrank_mono he) (Submodule.finrank_map_le R L)

theorem MatrixTape.BrentExact.secondBlock_no_pure_kernel
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta0 theta1 : Q → K)
    (z0 z1 : T.secondZ eta)
    (hZ : ∀ a b : K, (a≠0∨b≠0) → a•z0+b•z1≠0)
    (hTheta : ∀ x : Q→K, ∃ a b c : K, x=a•eta+b•theta0+c•theta1)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (u : P→K) (a b : K) (hu : u≠0) (hab : a≠0∨b≠0) :
    mixedPairBlock (h.secondThetaBlock eta theta0 z0)
        (h.secondThetaBlock eta theta0 z1) (h.secondThetaBlock eta theta1 z0)
        (h.secondThetaBlock eta theta1 z1) (a•u,b•u) ≠ 0 := by
  intro he
  let z := a•z0+b•z1
  have hz : z.val≠0 := by
    intro he
    apply hZ a b hab
    apply Subtype.ext
    exact he
  have heq : h.secondWordPairMatrix eta z0 z1 (a•u,b•u) = (h.secondRep eta u z).val := by
    change ((h.secondRepInput eta z0) (a•u)+(h.secondRepInput eta z1) (b•u)).val =
      (h.secondRep eta u (a•z0+b•z1)).val
    simp only [map_add,map_smul] <;> rfl
  rw [h.secondThetaBlock_eq_lift,LinearMap.comp_apply,heq] at he
  exact h.secondRep_nonzero eta h1 hnz u hu z hz
    (pairEval_eq_zero_of_basis eta theta0 theta1 hTheta _ (h.secondRep_zero eta u z) he)

#print axioms MatrixTape.BrentExact.secondBlock_rank_eq
#print axioms MatrixTape.BrentExact.secondBlock_transpose_rank_le
#print axioms MatrixTape.BrentExact.secondBlock_no_pure_kernel
end M3Foundation
