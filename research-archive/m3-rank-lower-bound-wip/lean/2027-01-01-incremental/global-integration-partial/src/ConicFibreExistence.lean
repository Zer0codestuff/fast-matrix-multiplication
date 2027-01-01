import QuadraticPolynomial
import FrobNormalDual
import ConicFiveUniqueness
import LowConicMoments
import ConicWords
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots

/-! Seven nonzero row fibres along a fixed smooth affine conic force
nonzero fibres at every affine parameter. Every triple of normal
evaluation vectors has degree-six determinant and seven roots. -/
noncomputable section
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

def normalEvalPoly (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (N:Fin 3→MatThree K) : Matrix (Fin 3) (Fin 3) (Polynomial K) := fun j s=>
  quadraticPoly ((N j).transpose.mulVec (A (Pi.single 0 1)) s)
    ((N j).transpose.mulVec (A (Pi.single 1 1)) s)
    ((N j).transpose.mulVec (A (Pi.single 2 1)) s)

theorem normalEvalPoly_eval (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (N:Fin 3→MatThree K)
    (t:K) (j s:Fin 3):
    (normalEvalPoly A N j s).eval t=(N j).transpose.mulVec (A (affineQuad t)) s := by
  rw [←binaryQuadratic_affine_eq]
  change _=(N j).transpose.mulVec (A.toLinearMap (binaryQuadratic 1 t)) s
  rw [pullback_quadratic_coords]
  simp [normalEvalPoly,quadraticPoly,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem normalEvalPoly_det_eval (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (N:Fin 3→MatThree K) (t:K):
    (normalEvalPoly A N).det.eval t=Matrix.det (Matrix.of fun j s:Fin 3=>(N j).transpose.mulVec (A (affineQuad t)) s) := by
  change (Polynomial.evalRingHom t) (normalEvalPoly A N).det=_
  rw [(Polynomial.evalRingHom t).map_det]
  congr 1
  ext j s
  exact normalEvalPoly_eval A N t j s

theorem all_normalEval_triples_singular
    (E:Submodule K (MatThree K)) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (S:Finset K) (hS:7≤S.card)
    (hFib:∀ t∈S,∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad t)) r∈E)
    (N:Fin 3→MatThree K) (hN:∀ i,N i∈frobNormalBank E) :
    ∀ t:K,Matrix.det (Matrix.of fun j s:Fin 3=>(N j).transpose.mulVec (A (affineQuad t)) s)=0 := by
  classical
  let p:Polynomial K:=(normalEvalPoly A N).det
  have hdeg:p.natDegree≤6 := det_quadratic_degree_le _ (fun j s=>quadraticPoly_degree_le _ _ _)
  have hroot(t:K)(ht:t∈S):p.eval t=0 := by
    obtain ⟨r,hr,hmem⟩:=hFib t ht
    rw [normalEvalPoly_det_eval]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨r,hr,?_⟩
    funext j
    have he: frobToDual (N j) (Matrix.vecMulVec (A (affineQuad t)) r)=0:=
      (mem_frobNormalBank_iff _ _).mp (hN j) _ hmem
    rw [frobToDual_apply] at he
    change dotProduct ((N j).transpose.mulVec (A (affineQuad t))) r=0
    simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply,Matrix.vecMulVec_apply] at he ⊢
    rw [Finset.sum_comm] at he
    simp only [Finset.sum_mul]
    convert he using 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp:p=0 := by
    by_contra hn
    have hsub:S.val⊆p.roots:=fun t ht=>(Polynomial.mem_roots hn).mpr (hroot t ht)
    have hh:=Polynomial.card_le_degree_of_subset_roots (p:=p) (Z:=S) hsub
    omega
  intro t
  rw [←normalEvalPoly_det_eval]
  change p.eval t=0
  simp [hp]

theorem conic_nonzero_row_fibres_of_seven
    (E:Submodule K (MatThree K)) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (S:Finset K) (hS:7≤S.card)
    (hFib:∀ t∈S,∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad t)) r∈E) :
    ∀ t:K,∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad t)) r∈E := by
  classical
  intro t
  let a:=A (affineQuad t)
  let W:=frobNormalBank E
  let L:=Submodule.span K {v:Fin 3→K | ∃ N∈W,N.transpose.mulVec a=v}
  have hL:Module.finrank K L≤2 := by
    by_contra hn
    have hLt:L=⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      have hle:=Submodule.finrank_le L
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
      omega
    obtain ⟨G,hG,hcard,hspan,hli⟩:=Submodule.exists_finset_span_eq_linearIndepOn K
      {v:Fin 3→K | ∃ N∈W,N.transpose.mulVec a=v}
    have hg3:G.card=3 := by
      change G.card=Module.finrank K L at hcard
      rw [hLt,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcard
      exact hcard
    have hgCard:Fintype.card {v // v∈G}=3:=by rw [Fintype.card_coe,hg3]
    let e:Fin 3≃{v // v∈G}:=(Fintype.equivFinOfCardEq hgCard).symm
    have hex(j:Fin 3):∃ N∈W,N.transpose.mulVec a=(e j).val:=hG (e j).property
    choose N hN hEq using hex
    have hdet:=all_normalEval_triples_singular E A S hS hFib N hN t
    obtain ⟨r,hr,hr0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker:L≤(dotLin r).ker := by
      change Submodule.span K {v:Fin 3→K | ∃ N∈W,N.transpose.mulVec a=v}≤_
      rw [←hspan]
      apply Submodule.span_le.mpr
      intro v hv
      let j:Fin 3:=e.symm ⟨v,hv⟩
      have hj:(e j).val=v:=by simp [j]
      apply LinearMap.mem_ker.mpr
      change dotProduct r v=0
      rw [←hj,←hEq j,dotProduct_comm]
      exact congrFun hr0 j
    rw [hLt,top_le_iff] at hker
    have hzero:dotLin r=0:=LinearMap.ker_eq_top.mp hker
    exact hr (dotLin_injective (by simpa using hzero))
  have hAnn:=laneAnnihilator_finrank L
  rw [Fintype.card_fin] at hAnn
  have hnot:laneAnnihilator L≠⊥ := by
    intro h
    rw [h,finrank_bot] at hAnn
    omega
  obtain ⟨r,hrL,hr⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hnot
  refine ⟨r,hr,?_⟩
  rw [←frobNormalBank_double E]
  apply (mem_frobNormalBank_iff _ _).mpr
  intro N hN
  rw [frobToDual_symm,frobToDual_apply]
  have hl:N.transpose.mulVec a∈L:=Submodule.subset_span ⟨N,hN,rfl⟩
  have hz:= (Submodule.mem_dualAnnihilator (dotLin r)).mp hrL _ hl
  change dotProduct r (N.transpose.mulVec a)=0 at hz
  simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply,Matrix.vecMulVec_apply] at hz ⊢
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms conic_nonzero_row_fibres_of_seven
end M3Integration
