import SecondBlockRankBridge
import ConductorIdentities
/-! Native reciprocity and joint conductor compatibility supply exactly
the symmetric cubic data needed by the commuting-block exclusion. -/
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

def conductorCubic (C : (P→K) → Matrix P S K) : (P→K) → (P→K) → (S→K) → K :=
    fun u v s => dotProduct (Matrix.vecMul v (C u)) s

theorem conductorCubic_concise (C : (P→K) → Matrix P S K) (hC : Function.Injective C) :
    ∀ u v, (∀ w s, conductorCubic C u w s=conductorCubic C v w s) → u=v := by
  classical
  intro u v huv
  apply hC
  ext p s
  have he := huv (Pi.single p (1:K)) (Pi.single s (1:K))
  simpa [conductorCubic,Matrix.single_one_vecMul,Matrix.row,dotProduct_single_one] using he

theorem MatrixTape.BrentExact.conductorCubic_symmetric
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (d : I→K) (C : (P→K)→Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i=T.maskLin eta u i*d i) :
    ∀ u v s, conductorCubic C u v s=conductorCubic C v u s := by
  intro u v s
  simp only [conductorCubic,h.conductor_reciprocity eta heta d C hC u v]

theorem MatrixTape.BrentExact.secondThetaBlock_symmetrizer
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta : Q→K)
    (d : I→K) (C : (P→K)→Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i=T.maskLin eta u i*d i)
    (z : T.secondZ eta) : IsSymmetrizer (conductorCubic C) (h.secondThetaBlock eta theta z) := by
  intro u v w
  have hb (u : P→K) (i : I) : T.beta (h.secondRep eta u z).val i=T.maskLin eta u i*z.val i :=
    congrFun (h.beta_secondRep eta u z) i
  have he := h.conductor_compatibility eta d z.val C
    (fun u=>(h.secondRep eta u z).val) hC hb u w
  change dotProduct (Matrix.vecMul v (C u)) ((h.secondRep eta w z).val.mulVec theta) =
    dotProduct (Matrix.vecMul v (C w)) ((h.secondRep eta u z).val.mulVec theta)
  rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,he]

theorem MatrixTape.BrentExact.secondProduct_le_four_of_invertible_symmetrizer
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta0 theta1 : Q → K)
    (heta : eta≠0) (hP : Fintype.card P=3)
    (z0 z1 : T.secondZ eta)
    (hZ : ∀ z : T.secondZ eta, ∃ a b : K, z=a•z0+b•z1)
    (hZind : ∀ a b : K, (a≠0∨b≠0) → a•z0+b•z1≠0)
    (hTheta : ∀ x : Q→K, ∃ a b c : K, x=a•eta+b•theta0+c•theta1)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (hl : Module.finrank K (h.secondResponseSpace eta)≤5)
    (d : I→K) (C : (P→K)→Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i=T.maskLin eta u i*d i)
    (hCi : Function.Injective C)
    (e : (P→K) ≃ₗ[K] (S→K))
    (he : IsSymmetrizer (conductorCubic C) e.toLinearMap) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 := by
  rw [← h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta]
  apply symmetrized_block_rank_le_four (conductorCubic C) e
  · rwa [Module.finrank_fintype_fun_eq_card]
  · exact h.conductorCubic_symmetric eta heta d C hC
  · exact conductorCubic_concise C hCi
  · exact he
  · exact h.secondThetaBlock_symmetrizer eta theta0 d C hC z0
  · exact h.secondThetaBlock_symmetrizer eta theta0 d C hC z1
  · exact h.secondThetaBlock_symmetrizer eta theta1 d C hC z0
  · exact h.secondThetaBlock_symmetrizer eta theta1 d C hC z1
  · exact h.secondBlock_no_pure_kernel eta theta0 theta1 z0 z1 hZind hTheta h1 hnz
  · exact le_trans (h.secondBlock_transpose_rank_le eta theta0 theta1 z0 z1) hl

#print axioms MatrixTape.BrentExact.secondThetaBlock_symmetrizer
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_invertible_symmetrizer
end M3Foundation
