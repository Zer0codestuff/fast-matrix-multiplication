import NativeFourSupport
import Mathlib.Algebra.Polynomial.Roots
/-! A rank-two basis direction missing every regular coordinate triple
forces its two off-diagonal components into a totally isotropic space.
The determinant identity and polar form work in characteristic two. -/
open scoped BigOperators Matrix Polynomial
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K] [Infinite K]

def rankTwoDiag : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1,1,0]

def rankTwoCross (M : Matrix (Fin 3) (Fin 3) K) : Fin 4→K :=
  ![M 0 2,M 1 2,M 2 0,M 2 1]

def rankTwoCrossLin : Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 4→K) where
  toFun := rankTwoCross
  map_add' X Y := by funext i; fin_cases i <;> rfl
  map_smul' c X := by funext i; fin_cases i <;> rfl

def rankTwoQ (M:Matrix (Fin 3) (Fin 3) K) : K :=
  M 0 2*M 2 0+M 1 2*M 2 1

theorem rankTwo_det_shift (M:Matrix (Fin 3) (Fin 3) K) (t:K) :
    (M+t • rankTwoDiag).det=M.det+
      t*((M 0 0+M 1 1)*M 2 2-rankTwoQ M)+t^2*M 2 2 := by
  simp [Matrix.det_fin_three,rankTwoDiag,rankTwoQ,Matrix.diagonal_apply]
  ring

theorem rankTwo_det_singular_line (M:Matrix (Fin 3) (Fin 3) K)
    (h:∀ t:K,(M+t • rankTwoDiag).det=0) :
    M 2 2=0 ∧ rankTwoQ M=0 := by
  let p : K[X] := Polynomial.C M.det+
    Polynomial.C ((M 0 0+M 1 1)*M 2 2-rankTwoQ M)*Polynomial.X+
    Polynomial.C (M 2 2)*Polynomial.X^2
  have hp : p=0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    have hh:=h t
    rw [rankTwo_det_shift] at hh
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    rw [mul_comm ((M 0 0+M 1 1)*M 2 2-rankTwoQ M),mul_comm (M 2 2)]
    exact hh
  have h2 := congrArg (fun q:K[X]=>q.coeff 2) hp
  have h1 := congrArg (fun q:K[X]=>q.coeff 1) hp
  have hz : M 2 2=0 := by
    simpa [p,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h2
  have hq : (M 0 0+M 1 1)*M 2 2-rankTwoQ M=0 := by
    simpa [p,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h1
  rw [hz,mul_zero,zero_sub,neg_eq_zero] at hq
  exact ⟨hz,hq⟩

def crossSwap (x:Fin 4→K) : Fin 4→K := ![x 2,x 3,x 0,x 1]

def crossSwapLin : (Fin 4→K)→ₗ[K](Fin 4→K) where
  toFun := crossSwap
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

theorem crossSwap_injective : Function.Injective (crossSwapLin (K:=K)) := by
  intro x y he
  have hh (z:Fin 4→K) : crossSwapLin (crossSwapLin z)=z := by
    funext i
    fin_cases i <;> rfl
  rw [← hh x,he,hh]

theorem rankTwoQ_polar (M N:Matrix (Fin 3) (Fin 3) K) :
    dotProduct (crossSwap (rankTwoCross M)) (rankTwoCross N)=
      rankTwoQ (M+N)-rankTwoQ M-rankTwoQ N := by
  simp [rankTwoCross,crossSwap,rankTwoQ,dotProduct,Fin.sum_univ_succ]
  ring

theorem cross_isotropic_span_le_two {J:Type*} (M:J→Matrix (Fin 3) (Fin 3) K)
    (hQ : ∀ i,rankTwoQ (M i)=0) (hpair : ∀ i j,rankTwoQ (M i+M j)=0) :
    Module.finrank K (Submodule.span K (Set.range fun i=>rankTwoCross (M i)))≤2 := by
  let H := Submodule.span K (Set.range fun i=>rankTwoCross (M i))
  have hpolar (i j:J):dotProduct (crossSwapLin (rankTwoCross (M i))) (rankTwoCross (M j))=0 := by
    change dotProduct (crossSwap (rankTwoCross (M i))) (rankTwoCross (M j))=0
    rw [rankTwoQ_polar,hpair,hQ,hQ,sub_zero,sub_zero]
  have hle : H.map crossSwapLin≤laneAnnihilator H := by
    apply (Submodule.map_le_iff_le_comap).mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change crossSwapLin (rankTwoCross (M i))∈laneAnnihilator H
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have hz : H≤(dotLin (crossSwapLin (rankTwoCross (M i)))).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hpolar i j)
    exact LinearMap.mem_ker.mp (hz hv)
  have he := (Submodule.equivMapOfInjective crossSwapLin crossSwap_injective H).finrank_eq
  have hd:=laneAnnihilator_finrank H
  have hh:=Submodule.finrank_mono hle
  rw [Fintype.card_fin] at hd
  change Module.finrank K H≤2
  omega

#print axioms rankTwo_det_singular_line
#print axioms cross_isotropic_span_le_two
end M3Native
