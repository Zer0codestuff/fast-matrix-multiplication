import ZeroStationPhysicalHankel
import StationNativeInfinity
import VandermondeMoments
import AffineQuadMDS

/-! Seven projected Vandermonde moments of a native quartic bank.
No literal rank-one assumption is made on active U_i. The physical
left chart supplies their common evaluation ray only. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I X:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X]

theorem affine_dyad_left_coordinates {n:Nat}
    (a d:I→Fin 3→K) (hne:∀ i,a i≠0)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec (a i) (d i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) :
    ∃ sigma:I→K,(∀ i,w i≠0→sigma i≠0)∧
      (∀ i,w i≠0→a i=sigma i • A (affineQuad (t (g i)))) := by
  have hex(i:I)(hi:w i≠0):∃ c:K,c≠0∧a i=c • A (affineQuad (t (g i))) := by
    have hd0:d i≠0:=by
      intro hz
      have hh:=hdyad i
      rw [hz,Matrix.vecMulVec_zero,binaryQuadratic_affine_eq] at hh
      exact smul_ne_zero hi (rankone_dyad_ne_zero _ _ (affineQuad_nonzero A _) (affineQuad_nonzero B _)) hh.symm
    exact dyad_equal_implies_first_proportional (a i) (A (affineQuad (t (g i))))
      (d i) (B (binaryQuadratic 1 (t (g i)))) (hne i) hd0 (w i)
      (by simpa only [binaryQuadratic_affine_eq] using hdyad i)
  let sigma:I→K:=fun i=>if hi:w i≠0 then Classical.choose (hex i hi) else 0
  refine ⟨sigma,?_,?_⟩
  · intro i hi
    simp only [sigma,dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).1
  · intro i hi
    simp only [sigma,dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).2

def quarticMomentBank {n:Nat} (g:I→Fin n) (v:I→X) (j:Fin n):X:=∑ i∈Finset.univ.filter (fun i=>g i=j),v i

theorem quartic_native_seven_moments {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (pi:(Fin 3→K)→ₗ[K]X) (hpi:pi eta=0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K)
    (hA:∀ i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (s:Fin 3→K) :
    ∀ k:Fin 7,(∑ j,t j^k.val • quarticMomentBank g (fun i=>(w i*sigma i) • pi ((T.V i).mulVec s)) j)=0 := by
  intro k
  let p:Fin 5:=⟨min k.val 4,by omega⟩
  let q:Fin 3:=⟨k.val-min k.val 4,by have hk:=k.isLt;omega⟩
  let u:=gaugeDualRows A q
  have hidx:p.val+q.val=k.val:=by dsimp [p,q];omega
  let v:I→X:=fun i=>(w i*sigma i) • pi ((T.V i).mulVec s)
  let f:I→X:=fun i=>(T.gamma (C p) i*T.maskLin eta u i) • pi ((T.V i).mulVec s)
  have hf(i:I):f i=t (g i)^k.val • v i:=by
    dsimp [f,v]
    rw [hC]
    change (w i*t (g i)^p.val*T.maskLin eta u i) • pi ((T.V i).mulVec s)=_
    by_cases hw:w i=0
    · simp [hw]
    · rw [T.maskLin_dot,hA i hw,dotProduct_smul]
      change (w i*t (g i)^p.val*(sigma i*dotProduct (gaugeDualRows A q) (A (affineQuad (t (g i)))))) • pi ((T.V i).mulVec s)=_
      rw [gaugeDualRows_apply,A.symm_apply_apply,smul_smul]
      change (w i*t (g i)^p.val*(sigma i*t (g i)^q.val)) • pi ((T.V i).mulVec s)=_
      congr 1
      rw [←hidx,pow_add]
      ring
  have hn:(∑ i,f i)=0:=native_projected_mask_sum h eta pi hpi (C p) u s
  have hg:(∑ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),f i)=∑ i,f i:=
    Finset.sum_fiberwise Finset.univ g f
  have he(j:Fin n):∑ i∈Finset.univ.filter (fun i=>g i=j),f i=t j^k.val • quarticMomentBank g v j:=by
    rw [quarticMomentBank,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf,(Finset.mem_filter.mp hi).2]
  simp_rw [he] at hg
  rwa [←hg] at hn

set_option pp.fullNames true
#print axioms affine_dyad_left_coordinates
#print axioms quartic_native_seven_moments
end M3Integration
