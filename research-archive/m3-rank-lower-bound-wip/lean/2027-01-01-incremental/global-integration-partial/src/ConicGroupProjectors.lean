import FullSplitTwoFull
import HankelSpan

/-! Native 15-dimensional restricted split saturation, expressed
as rank-one node selectors times inner 3×3 matrices. Orthogonality
reduces to scalar node pairing times a literal inner matrix product. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]

abbrev ConicSplitIndex:=Fin 5×Fin 3

def conicSplitLeft (u:Fin 5→K):Matrix ConicSplitIndex (Fin 3) K:=
  fun x q=>if x.2=q then u x.1 else 0

def conicSplitRight (v:Fin 5→K):Matrix (Fin 3) ConicSplitIndex K:=
  fun q x=>if x.2=q then v x.1 else 0

theorem conicSplitLeft_injective (u:Fin 5→K)(hu:u≠0):
    Function.Injective (conicSplitLeft u).mulVecLin := by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hu
  intro x y he
  funext q
  have hh:=congrFun he (p,q)
  change (conicSplitLeft u).mulVec x (p,q)=(conicSplitLeft u).mulVec y (p,q) at hh
  simp [conicSplitLeft,Matrix.mulVec,dotProduct,ite_mul] at hh
  exact hh.resolve_right hp

theorem conicSplitRight_surjective (v:Fin 5→K)(hv:v≠0):
    Function.Surjective (conicSplitRight v).mulVecLin := by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
  intro y
  let x:ConicSplitIndex→K:=fun j=>if j.1=p then y j.2/v p else 0
  refine ⟨x,?_⟩
  funext q
  change ∑ j:ConicSplitIndex,conicSplitRight v q j*x j=y q
  rw [Finset.sum_eq_single (p,q)]
  · simp [conicSplitRight,x]
    field_simp [hp]
  · intro j _ hj
    by_cases h:j.1=p
    · have hq:j.2≠q:=by intro he;exact hj (Prod.ext h he)
      simp [conicSplitRight,x,h,hq]
    · simp [x,h]
  · simp

theorem conicSplitRight_mul_left (v u:Fin 5→K):
    conicSplitRight v*conicSplitLeft u=dotProduct v u • (1:MatThree K) := by
  ext i j
  simp [Matrix.mul_apply,conicSplitLeft,conicSplitRight,Fintype.sum_prod_type,ite_mul,mul_ite,
    Matrix.smul_apply,Matrix.one_apply,dotProduct,smul_eq_mul,eq_comm]

variable {n:Nat}

def conicGroupBlock (u v:Fin n→Fin 5→K) (M:Fin n→MatThree K) (j:Fin n):
    Matrix ConicSplitIndex ConicSplitIndex K:=conicSplitLeft (u j)*M j*conicSplitRight (v j)

theorem conicGroupBlock_rank_le (u v:Fin n→Fin 5→K) (M:Fin n→MatThree K) (j:Fin n) :
    (conicGroupBlock u v M j).rank≤(M j).rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem conicGroupBlock_orthogonal
    (u v:Fin n→Fin 5→K) (M:Fin n→MatThree K)
    (hu:∀ j,u j≠0) (hv:∀ j,v j≠0)
    (hsum:∑ j,conicGroupBlock u v M j=1)
    (hr:∑ j,(M j).rank≤15) :
    (∀ i,dotProduct (v i) (u i) • (M i*M i)=M i) ∧
      (∀ i j,i≠j→dotProduct (v i) (u j) • (M i*M j)=0) := by
  classical
  let G:=conicGroupBlock u v M
  let f:Fin n→(ConicSplitIndex→K)→ₗ[K](ConicSplitIndex→K):=fun i=>(G i).mulVecLin
  have hsum':∑ i,f i=LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hh:=congrArg (fun A:Matrix ConicSplitIndex ConicSplitIndex K=>A.mulVec x) hsum
    simpa [f,G,LinearMap.sum_apply,Matrix.sum_mulVec] using hh
  have hRank:∑ i,Module.finrank K (f i).range≤Module.finrank K (ConicSplitIndex→K) := by
    change ∑ i,Module.finrank K (G i).mulVecLin.range≤_
    simp only [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
    exact (Finset.sum_le_sum (fun i _=>conicGroupBlock_rank_le u v M i)).trans hr
  obtain ⟨hId,hOrth⟩:=exact_rank_sum_projections f hsum' hRank
  have hAi(i:Fin n):Function.Injective (conicSplitLeft (u i)).mulVecLin:=conicSplitLeft_injective _ (hu i)
  have hBi(i:Fin n):Function.Surjective (conicSplitRight (v i)).mulVecLin:=conicSplitRight_surjective _ (hv i)
  constructor
  · intro i
    have he:G i*G i=G i := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul]
      exact hId i
    have hmat:(M i*(conicSplitRight (v i)*conicSplitLeft (u i)))*M i=M i := by
      apply matrix_left_right_cancel (conicSplitLeft (u i)) (conicSplitRight (v i)) (hAi i) (hBi i)
      simpa only [G,conicGroupBlock,Matrix.mul_assoc] using he
    rw [conicSplitRight_mul_left,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hmat
    exact hmat
  · intro i j hij
    have he:G i*G j=0 := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
      exact hOrth i j hij
    have hmat:(M i*(conicSplitRight (v i)*conicSplitLeft (u j)))*M j=0 := by
      apply matrix_left_right_cancel (conicSplitLeft (u i)) (conicSplitRight (v j)) (hAi i) (hBi j)
      simpa only [G,conicGroupBlock,Matrix.mul_assoc,Matrix.zero_mul,Matrix.mul_zero] using he
    rw [conicSplitRight_mul_left,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hmat
    exact hmat

set_option pp.fullNames true
#print axioms conicGroupBlock_orthogonal
end M3Integration
