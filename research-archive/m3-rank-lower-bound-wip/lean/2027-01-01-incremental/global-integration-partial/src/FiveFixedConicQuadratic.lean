import FiveAffineConicCoefficients
import SymbolicGroupLowHigh

/-! Five fixed physical conic directions yield a nonzero constant
quadratic over the original field. Its pullback through the rational
gauge is a nonzero multiple of the split conic, by five-point
Vandermonde uniqueness. No algebraic-closure root is chosen. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3NoConic MvPolynomial Module
variable {K F:Type*} [Field K] [Field F]

def rationalFixedGaugeMatrix (A:(Fin 3→F)≃ₗ[F](Fin 3→F)):MatThree F:=
  Matrix.of fun p q=>A (Pi.single q 1) p

theorem rationalFixedGaugeMatrix_mulVec (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (x:Fin 3→F):
    (rationalFixedGaugeMatrix A).mulVec x=A x := by
  have hx:(∑ p:Fin 3,x p • Pi.single p (1:F))=x:=by
    funext p
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs=>rw [←hx,map_sum]
  funext p
  simp [rationalFixedGaugeMatrix,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem quad_map (e:K→+*F) (c:Fin 6→K) (x:Fin 3→K) :
    quad (fun j=>e (c j)) (fun p=>e (x p))=e (quad c x) := by
  simp [quad,map_add,map_mul,map_pow]

theorem nonzero_quad_through_five_points (p:Fin 5→Fin 3→K) :
    ∃ c:Fin 6→K,c≠0∧∀ j,quad c (p j)=0 := by
  let M:Matrix (Fin 5) (Fin 6) K:=fun j k=>p j (quadPair k).1*p j (quadPair k).2
  have hRank:Module.finrank K M.mulVecLin.range≤5:=by
    simpa using Submodule.finrank_le M.mulVecLin.range
  have hnull:=M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hnull
  have hker:M.mulVecLin.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hnull;omega
  obtain ⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c,hc0,?_⟩
  intro j
  have hh:=congrFun (LinearMap.mem_ker.mp hc) j
  have he:(Finset.univ:Finset (Fin 6))={0,1,2,3,4,5}:=by decide
  change (∑ k:Fin 6,(p j (quadPair k).1*p j (quadPair k).2)*c k)=0 at hh
  rw [he] at hh
  simp [quadPair] at hh
  unfold quad
  linear_combination hh

theorem fixed_quadric_of_five_rays (e:K→+*F)
    (p:Fin 5→Fin 3→K) (A:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (t s:Fin 5→F) (ht:Function.Injective t) (hs:∀ j,s j≠0)
    (h:∀ j,(fun q=>e (p j q))=s j • A (affineQuad (t j))) :
    ∃ c:Fin 6→K,∃ mu:F,c≠0∧mu≠0∧
      ∀ x:Fin 3→F,quad (fun j=>e (c j)) (A x)=mu*conicEquation x := by
  obtain ⟨c,hc,hq⟩:=nonzero_quad_through_five_points p
  let cf:Fin 6→F:=fun j=>e (c j)
  let M:=rationalFixedGaugeMatrix A
  let d:=symQuadCoeff (M.transpose*quadUpperMatrix cf*M)
  have hd(x:Fin 3→F):quad d x=quad cf (A x):=by
    rw [←rationalFixedGaugeMatrix_mulVec A x]
    exact pullback_quadratic_by_matrix cf M x
  have hv(j:Fin 5):quad d (affineQuad (t j))=0:=by
    rw [hd]
    have hh:=quad_map e c (p j)
    rw [hq j,map_zero,h j,quad_smul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hs j))
  have hconic:=five_affine_quadric_is_conic d t ht hv
  let mu:=-d 1
  have hmu:mu≠0:=by
    intro hz
    have hzero(x:Fin 3→F):quad cf x=0:=by
      obtain ⟨y,rfl⟩:=A.surjective x
      rw [←hd,hconic,show -d 1=0 from hz,zero_mul]
    have he:=quadratic_identically_zero_coeff cf hzero
    apply hc
    funext j
    exact e.injective (by simpa [cf] using congrFun he j)
  exact ⟨c,mu,hc,hmu,fun x=>(hd x).symm.trans (hconic x)⟩

set_option pp.fullNames true
#print axioms rationalFixedGaugeMatrix_mulVec
#print axioms quad_map
#print axioms nonzero_quad_through_five_points
#print axioms fixed_quadric_of_five_rays
end M3Integration
