import ConicAffineChart
import LowConicMoments
import FiniteDyadAtomization

/-! Native coefficient realization of the five affine Hankel powers.
The physical gauges act on the two dyad factors only, not on the
given exact tape. Inactive label weights may be zero. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Atoms M3SharpPlane Module
variable {K Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem binaryQuadratic_affine_eq (t:K) :
    binaryQuadratic 1 t=affineQuad t := by
  funext p
  fin_cases p <;> simp [binaryQuadratic,affineQuad]

def entryDual (p q:Fin 3) : Module.Dual K (MatThree K) :=
  { toFun M := M p q
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def powerDual (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (k:Fin 5) :
    Module.Dual K (MatThree K) :=
  let p:Fin 3:=⟨min k.val 2,by omega⟩
  let q:Fin 3:=⟨k.val-min k.val 2,by have hk:=k.isLt;omega⟩
  (entryDual p q).comp (dyadGauge A.symm B.symm).toLinearMap

theorem powerDual_quadratic (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (t:K) (k:Fin 5) :
    powerDual A B k (Matrix.vecMulVec (A (binaryQuadratic 1 t)) (B (binaryQuadratic 1 t)))=
      t^k.val := by
  unfold powerDual
  dsimp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  change entryDual _ _ (dyadGauge A.symm B.symm (Matrix.vecMulVec _ _)) = _
  rw [dyadGauge_outer,A.symm_apply_apply,B.symm_apply_apply]
  rw [binaryQuadratic_affine_eq]
  change t^(min k.val 2)*t^(k.val-min k.val 2)=t^k.val
  rw [←pow_add]
  congr 1
  omega

theorem affine_conicWords_realized
    (T:MatrixTape K (Fin 3) Q S I)
    (a d:I→Fin 3→K)
    (hword:∀ p r,(fun i=>a i p*d i r)∈T.gammaLin.range)
    (g:I→Fin n) (w:I→K) (t:Fin n→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec (a i) (d i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) :
    ∀ k:Fin 5,∃ C:Matrix (Fin 3) S K,T.gamma C=conicWord g w t k := by
  intro k
  obtain ⟨C,hC⟩:=dyad_coordinate_words_realize T a d hword (powerDual A B k)
  refine ⟨C,?_⟩
  funext i
  have hh:=congrFun hC i
  change T.gamma C i=powerDual A B k (Matrix.vecMulVec (a i) (d i)) at hh
  rw [hdyad,map_smul,powerDual_quadratic] at hh
  exact hh

#print axioms powerDual_quadratic
#print axioms affine_conicWords_realized
end M3Integration
