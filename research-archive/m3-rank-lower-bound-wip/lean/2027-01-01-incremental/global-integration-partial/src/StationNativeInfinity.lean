import OneStationPhysicalChart
import CoupledStationMoment

/-! A genuinely coupled station gives a nonzero native weighted
infinity moment. The pivot label has zero cubic coefficient, another
station label has nonzero coefficient; the reciprocal station frame
proves nonzero after quotienting by the source vector. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I X:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X]

theorem station_weighted_native_sum_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta u0 u s:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (C:MatThree K) (j k:I) (hj:j∈activeSlice T (Matrix.vecMulVec a r))
    (hk:k∈activeSlice T (Matrix.vecMulVec a r))
    (hj0:T.gamma C j=0) (hk0:T.gamma C k≠0)
    (hU:T.maskLin eta u k≠0) (hS:dotProduct r s≠0)
    (pi:(Fin 3→K)→ₗ[K]X) (hker:∀ x,pi x=0→x∈K∙eta) :
    (∑ i∈activeSlice T (Matrix.vecMulVec a r),
      (T.gamma C i*T.maskLin eta u i) • pi ((T.V i).mulVec s))≠0 := by
  let G:=activeSlice T (Matrix.vecMulVec a r)
  let J:={i // i∈G}
  obtain ⟨b,d,hUD,hdual⟩:=rankOne_support3_reciprocal h a r ha hr (by decide) h3
  let gamma:J→K:=fun i=>T.gamma (Matrix.vecMulVec a r) i.val
  let rho:J→K:=fun i=>T.gamma C i.val/gamma i
  have hgamma(i:J):gamma i≠0:=(Finset.mem_filter.mp i.property).2
  have hsource(i:J):dotProduct (b i) eta≠0 := by
    have hh:=hn i.val
    rw [T.maskLin_dot,(hUD i).1,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul] at hh
    intro hz
    rw [hz,zero_smul] at hh
    exact zero_ne_one hh
  let j':J:=⟨j,hj⟩
  let k':J:=⟨k,hk⟩
  have hvar:rho j'≠rho k':=by
    intro he
    change T.gamma C j/gamma j'=T.gamma C k/gamma k' at he
    rw [hj0,zero_div] at he
    exact (div_ne_zero hk0 (hgamma k')) he.symm
  have hua:dotProduct u a≠0 := by
    intro hz
    apply hU
    rw [T.maskLin_dot,(hUD k').1,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hz,smul_zero]
  have hW:=coupled_station_weighted_output_nonzero eta b d gamma rho hdual hsource j' k' hvar pi hker
  have he:
      (∑ i∈G,(T.gamma C i*T.maskLin eta u i) • pi ((T.V i).mulVec s))=
      (dotProduct u a*dotProduct r s) • pi (∑ i:J,(rho i*gamma i*dotProduct (b i) eta) • d i) := by
    rw [Finset.sum_subtype G (fun _=>Iff.rfl),map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [T.maskLin_dot,(hUD i).1,(hUD i).2,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
      dotProduct_smul,map_smul,map_smul,smul_smul,smul_smul]
    change (T.gamma C i.val*(dotProduct (b i) eta*dotProduct u a)*dotProduct r s) • pi (d i)=
      ((dotProduct u a*dotProduct r s)*(rho i*gamma i*dotProduct (b i) eta)) • pi (d i)
    congr 1
    have he:rho i*gamma i=T.gamma C i.val:=by dsimp [rho];exact div_mul_cancel₀ _ (hgamma i)
    rw [he]
    ring
  rw [he]
  exact smul_ne_zero (mul_ne_zero hua hS) hW

set_option pp.fullNames true
#print axioms station_weighted_native_sum_nonzero
end M3Integration
