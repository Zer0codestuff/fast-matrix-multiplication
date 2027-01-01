import TapeQuadricNet
import ConciseCubicBlock
import RectangularRanks
/-! Native t=2 nonminimal product exclusion whenever a first conductor
has a concise physical representative. All net dimensions and all
symmetrizer ranks are handled by the preceding abstract modules. -/
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

noncomputable def conductorCubicLinear (C : (P→K)→ₗ[K] Matrix P S K) :
    CubicNet K (P→K) (S→K) where
  toFun u := dotLin.comp (C u).vecMulLinear
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro s
    change dotProduct (Matrix.vecMul w (C (u+v))) s=
      dotProduct (Matrix.vecMul w (C u)) s+dotProduct (Matrix.vecMul w (C v)) s
    rw [map_add,Matrix.vecMul_add,add_dotProduct]
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro s
    change dotProduct (Matrix.vecMul w (C (a•u))) s=a*dotProduct (Matrix.vecMul w (C u)) s
    rw [map_smul,Matrix.vecMul_smul,smul_dotProduct]
    rfl

theorem conductorCubicLinear_apply (C : (P→K)→ₗ[K] Matrix P S K) (u v : P→K) (s : S→K) :
    conductorCubicLinear C u v s=conductorCubic C u v s := rfl

theorem conductorCubicLinear_conciseV (C : (P→K)→ₗ[K] Matrix P S K) (hCi : Function.Injective C) :
    ∀ u : P→K,(∀ v s,conductorCubicLinear C u v s=0)→u=0 := by
  intro u h
  apply conductorCubic_concise C hCi u 0
  intro v s
  calc
    conductorCubic C u v s=0 := h v s
    _=conductorCubic C 0 v s := by simp [conductorCubic]

theorem conductorCubicLinear_conciseS [DecidableEq P] (C : (P→K)→ₗ[K] Matrix P S K)
    (hS : Fintype.card S=3) (hk : Module.finrank K (quadricMap C).range≥3) :
    ∀ s : S→K,(∀ u v,conductorCubicLinear C u v s=0)→s=0 := by
  have hd := LinearMap.finrank_range_add_finrank_ker (quadricMap C)
  rw [Module.finrank_fintype_fun_eq_card,hS] at hd
  have hk0 : (quadricMap C).ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro s hs
  apply LinearMap.ker_eq_bot.mp hk0
  rw [map_zero]
  ext p q
  have he := hs (Pi.single q (1:K)) (Pi.single p (1:K))
  change dotProduct (Matrix.vecMul (Pi.single p 1) (C (Pi.single q 1))) s=0 at he
  change dotProduct (fun j=>C (Pi.single q 1) p j) s=0
  simpa [Matrix.single_one_vecMul,Matrix.row] using he

theorem MatrixTape.BrentExact.secondProduct_le_four_of_concise_firstRep
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (hP : Fintype.card P=3) (hQ : Fintype.card Q=3) (hS : Fintype.card S=3)
    (ht : Module.finrank K (T.secondZ eta)=2)
    (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hl : Module.finrank K (h.secondResponseSpace eta)≤5)
    (d : I→K) (C : (P→K)→ₗ[K] Matrix P S K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (hCi : Function.Injective C) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 := by
  classical
  by_cases hk : Module.finrank K (quadricMap C).range≤2
  · exact h.secondProduct_le_four_of_small_quadric_net eta heta hP hQ hS ht d C hC hCi hk
  · let F := conductorCubicLinear C
    obtain ⟨z0,z1,hZ,hZi⟩ := exists_basisPair_of_finrank_two ht
    have hdQ : Module.finrank K (Q→K)=3 := by rwa [Module.finrank_fintype_fun_eq_card]
    obtain ⟨theta0,theta1,hTheta⟩ := exists_basisTriple_extending hdQ eta heta
    have hsym (u v : P→K) (s : S→K) : F u v s=F v u s :=
      h.conductorCubic_symmetric eta heta d C hC u v s
    have hmem (theta : Q→K) (z : T.secondZ eta) : h.secondThetaBlock eta theta z∈cubicSymmetrizerSpace F :=
      h.secondThetaBlock_symmetrizer eta theta d C hC z
    rw [← h.secondBlock_rank_eq eta theta0 theta1 z0 z1 hZ hTheta]
    apply concise_cubic_block_rank_le_four F
    · rwa [Module.finrank_fintype_fun_eq_card]
    · rwa [Module.finrank_fintype_fun_eq_card]
    · exact hsym
    · exact conductorCubicLinear_conciseV C hCi
    · exact conductorCubicLinear_conciseS C hS (by omega)
    · exact hmem theta0 z0
    · exact hmem theta0 z1
    · exact hmem theta1 z0
    · exact hmem theta1 z1
    · exact h.secondBlock_no_pure_kernel eta theta0 theta1 z0 z1 hZi hTheta h1 hnz
    · exact le_trans (h.secondBlock_transpose_rank_le eta theta0 theta1 z0 z1) hl

#print axioms conductorCubicLinear
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_concise_firstRep
end M3Foundation
