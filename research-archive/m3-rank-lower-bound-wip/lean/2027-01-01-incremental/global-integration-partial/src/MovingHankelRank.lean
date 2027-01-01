import MovingHankelKernel
import PolynomialDyadFrameOpen
import QuadraticNormalGuard

/-! Native long Hankel normal bank has exactly four dimensions
because the five gauged physical tests are independent. If the
seven Hankel rows did not span three, it would contain a full
rank-one ruling, forbidden by the two-response determinant guard. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {F:Type*} [Field F]

def movingHankelFiveTests (r:Fin 7→Fin 3→F) (j:Fin 5) : MatThree F :=
  fun p s=>r ⟨j.val+p.val,by omega⟩ s

theorem moving_hankel5_ker_dim (r:Fin 7→Fin 3→F)
    (hLI:LinearIndependent F (movingHankelFiveTests r)) :
    Module.finrank F (movingHankel5 r).mulVecLin.ker=4 := by
  have hrow:LinearIndependent F (movingHankel5 r).row := by
    have hh:=hLI.map' (flattenThreeDyad (F:=F)).toLinearMap
      (LinearMap.ker_eq_bot.mpr flattenThreeDyad.injective)
    have he:flattenThreeDyad (F:=F) ∘ movingHankelFiveTests r=(movingHankel5 r).row:=rfl
    change LinearIndependent F (flattenThreeDyad (F:=F) ∘ movingHankelFiveTests r) at hh
    rwa [he] at hh
  have hRank:(movingHankel5 r).rank=5:=by
    rw [←Matrix.finrank_span_range_row,finrank_span_eq_card hrow,Fintype.card_fin]
  have hh:=(movingHankel5 r).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hRank,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_fin] at hh
  omega

def movingRulingVector (u v:Fin 3→F):Fin 3×Fin 3→F:=fun j=>u j.1*v j.2

theorem moving_ruling_mem_ker (r:Fin 7→Fin 3→F) (v:Fin 3→F)
    (hv:∀ j:Fin 7,dotProduct (r j) v=0) (u:Fin 3→F):
    movingRulingVector u v∈(movingHankel5 r).mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  funext j
  change (movingHankel5 r).mulVec (movingRulingVector u v) j=0
  simp only [movingHankel5,movingRulingVector,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro p _
  calc
    _=u p*dotProduct (r ⟨j.val+p.val,by omega⟩) v:=by
      rw [dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _=0:=by rw [hv,mul_zero]

theorem moving_ruling_add (u w v:Fin 3→F):
    movingRulingVector (u+w) v=movingRulingVector u v+movingRulingVector w v := by
  funext j
  simp [movingRulingVector,Pi.add_apply,add_mul]

theorem moving_ruling_smul (t:F) (u v:Fin 3→F):
    movingRulingVector (t • u) v=t • movingRulingVector u v := by
  funext j
  simp [movingRulingVector,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem moving_hankel_full_row_aggregate [IsAlgClosed F] (r:Fin 7→Fin 3→F)
    (D:(movingHankel5 r).mulVecLin.ker→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hdet:∀ u v:Fin 3→F,u≠0→v≠0→∀ h: movingRulingVector u v∈(movingHankel5 r).mulVecLin.ker,
      (D ⟨movingRulingVector u v,h⟩).det≠0) :
    ∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0 := by
  intro v hv
  by_contra hv0
  let u0:Fin 3→F:=Pi.single 0 1
  let u1:Fin 3→F:=Pi.single 1 1
  let w0:(movingHankel5 r).mulVecLin.ker:=⟨movingRulingVector u0 v,moving_ruling_mem_ker r v hv u0⟩
  let w1:(movingHankel5 r).mulVecLin.ker:=⟨movingRulingVector u1 v,moving_ruling_mem_ker r v hv u1⟩
  have hu1:u1≠0:=by intro hz;have hh:=congrFun hz 1;simp [u1] at hh
  have hu0(t:F):u0+t • u1≠0:=by intro hz;have hh:=congrFun hz 0;simp [u0,u1] at hh
  have hB:(D w1).det≠0:=hdet u1 v hu1 hv0 w1.property
  obtain ⟨t,ht⟩:=determinant_pencil_has_root (D w0) (D w1) hB
  have he: w0+t • w1=⟨movingRulingVector (u0+t • u1) v,moving_ruling_mem_ker r v hv _⟩:=by
    apply Subtype.ext
    change movingRulingVector u0 v+t • movingRulingVector u1 v=movingRulingVector (u0+t • u1) v
    rw [moving_ruling_add,moving_ruling_smul]
  apply hdet (u0+t • u1) v (hu0 t) hv0 (moving_ruling_mem_ker r v hv _)
  rw [←he,map_add,map_smul]
  exact ht

set_option pp.fullNames true
#print axioms moving_hankel5_ker_dim
#print axioms moving_ruling_mem_ker
#print axioms moving_ruling_add
#print axioms moving_ruling_smul
#print axioms moving_hankel_full_row_aggregate
end M3Integration
