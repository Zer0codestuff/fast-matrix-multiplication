import FirstRepLinear
import SecondBlockBasis
import SmallQuadricNet
/-! Literal first-conductor quadric net, native compatibility, and the
small-net (k≤2) second-product exclusion. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

noncomputable def quadricMap [DecidableEq P] (C : (P→K)→ₗ[K] Matrix P S K) :
    (S→K)→ₗ[K] Matrix P P K where
  toFun s := fun p q => (C (Pi.single q (1:K))).mulVec s p
  map_add' s t := by
    ext p q
    change (C (Pi.single q (1:K))).mulVec (s+t) p=(C (Pi.single q 1)).mulVec s p+(C (Pi.single q 1)).mulVec t p
    rw [Matrix.mulVec_add]
    rfl
  map_smul' a s := by
    ext p q
    change (C (Pi.single q (1:K))).mulVec (a•s) p=a*(C (Pi.single q 1)).mulVec s p
    rw [Matrix.mulVec_smul]
    rfl

theorem quadricMap_mulVec [DecidableEq P] (C : (P→K)→ₗ[K] Matrix P S K)
    (s : S→K) (u : P→K) : (quadricMap C s).mulVec u=(C u).mulVec s := by
  have he : u=∑ q, u q•Pi.single q (1:K) := by
    funext p
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]
  have hc : C u=∑ q,u q•C (Pi.single q (1:K)) := by
    calc
      C u=C (∑ q,u q•Pi.single q (1:K)) := congrArg C he
      _ = _ := by simp only [map_sum,map_smul]
  rw [hc,Matrix.sum_mulVec]
  funext p
  change (∑ q,(C (Pi.single q (1:K))).mulVec s p*u q)=_
  simp [Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem quadricMap_concise [DecidableEq P] (C : (P→K)→ₗ[K] Matrix P S K)
    (hC : Function.Injective C) : ConciseNet (quadricMap C) (fun x=>rightApply (S:=P) x) := by
  intro x hx
  apply hC
  rw [map_zero]
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro s
  have he := hx s
  change (quadricMap C s).mulVec x=0 at he
  rw [quadricMap_mulVec] at he
  change (C x).mulVec s=(0:Matrix P S K).mulVec s
  simpa using he

theorem MatrixTape.BrentExact.quadricMap_secondTheta_compatible [DecidableEq P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta theta : Q→K) (z : T.secondZ eta)
    (d : I→K) (C : (P→K)→ₗ[K] Matrix P S K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) :
    NetCompatible (quadricMap C) (fun x=>rightApply (S:=P) x) (h.secondThetaBlock eta theta z) := by
  intro u v
  have hb (u : P→K) (i : I) : T.beta (h.secondRep eta u z).val i=T.maskLin eta u i*z.val i :=
    congrFun (h.beta_secondRep eta u z) i
  have he := h.conductor_compatibility eta d z.val C
    (fun u=>(h.secondRep eta u z).val) hC hb u v
  change (quadricMap C ((h.secondRep eta v z).val.mulVec theta)).mulVec u=
    (quadricMap C ((h.secondRep eta u z).val.mulVec theta)).mulVec v
  rw [quadricMap_mulVec,quadricMap_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]

theorem MatrixTape.BrentExact.secondProduct_le_four_of_small_quadric_net [DecidableEq P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (hP : Fintype.card P=3) (hQ : Fintype.card Q=3) (hS : Fintype.card S=3)
    (ht : Module.finrank K (T.secondZ eta)=2)
    (d : I→K) (C : (P→K)→ₗ[K] Matrix P S K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (hCi : Function.Injective C)
    (hk : Module.finrank K (quadricMap C).range≤2) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 := by
  classical
  obtain ⟨z0,z1,hZ,hZi⟩ := exists_basisPair_of_finrank_two ht
  have hdQ : Module.finrank K (Q→K)=3 := by rwa [Module.finrank_fintype_fun_eq_card]
  obtain ⟨theta0,theta1,hTheta⟩ := exists_basisTriple_extending hdQ eta heta
  rw [← h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta]
  apply small_concise_net_block_rank_le_four (quadricMap C) (fun x=>rightApply (S:=P) x)
  · rwa [Module.finrank_fintype_fun_eq_card]
  · rwa [Module.finrank_fintype_fun_eq_card]
  · exact hk
  · exact quadricMap_concise C hCi
  · exact h.quadricMap_secondTheta_compatible eta theta0 z0 d C hC
  · exact h.quadricMap_secondTheta_compatible eta theta0 z1 d C hC
  · exact h.quadricMap_secondTheta_compatible eta theta1 z0 d C hC
  · exact h.quadricMap_secondTheta_compatible eta theta1 z1 d C hC

#print axioms quadricMap_mulVec
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_small_quadric_net
end M3Foundation
