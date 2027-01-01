import ZeroStationSevenGroupExclusion
import RationalNativeQuartic

/-! Field-only form of the native seven-moment exclusion, required
at the rational function field itself. The actual field-only
reciprocal gauge is used throughout. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X]
def fieldQuarticMomentBank {n:Nat} (g:I→Fin n) (v:I→X) (j:Fin n):X:=∑ i∈Finset.univ.filter (fun i=>g i=j),v i

theorem field_quartic_native_seven_moments {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (pi:(Fin 3→K)→ₗ[K]X) (hpi:pi eta=0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K)
    (hA:∀ i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (s:Fin 3→K) :
    ∀ k:Fin 7,(∑ j,t j^k.val • fieldQuarticMomentBank g (fun i=>(w i*sigma i) • pi ((T.V i).mulVec s)) j)=0 := by
  intro k
  let p:Fin 5:=⟨min k.val 4,by omega⟩
  let q:Fin 3:=⟨k.val-min k.val 4,by have hk:=k.isLt;omega⟩
  let u:=RationalConic.gaugeDualRows A q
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
      change (w i*t (g i)^p.val*(sigma i*dotProduct (RationalConic.gaugeDualRows A q) (A (affineQuad (t (g i)))))) • pi ((T.V i).mulVec s)=_
      rw [RationalConic.gaugeDualRows_apply,A.symm_apply_apply,smul_smul]
      change (w i*t (g i)^p.val*(sigma i*t (g i)^q.val)) • pi ((T.V i).mulVec s)=_
      congr 1
      rw [←hidx,pow_add]
      ring
  have hn:(∑ i,f i)=0:=native_projected_mask_sum h eta pi hpi (C p) u s
  have hg:(∑ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),f i)=∑ i,f i:=
    Finset.sum_fiberwise Finset.univ g f
  have he(j:Fin n):∑ i∈Finset.univ.filter (fun i=>g i=j),f i=t j^k.val • fieldQuarticMomentBank g v j:=by
    rw [fieldQuarticMomentBank,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf,(Finset.mem_filter.mp hi).2]
  simp_rw [he] at hg
  rwa [←hg] at hn

def fieldQuarticEval {n:Nat} (t:Fin n→K) (x:Fin 5→K) (j:Fin n):K:=∑ k:Fin 5,x k*t j^k.val

theorem field_nonzero_quartic_killing_four {n:Nat} (t:Fin n→K)
    (L:Finset (Fin n)) (hL:L.card≤4) :
    ∃ x:Fin 5→K,x≠0∧∀ j∈L,fieldQuarticEval t x j=0 := by
  let A:Matrix {j // j∈L} (Fin 5) K:=fun j k=>t j.val^k.val
  have hRank:Module.finrank K A.mulVecLin.range≤4:=by
    have hh:=Submodule.finrank_le A.mulVecLin.range
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
    exact hh.trans hL
  have hnull:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hnull
  have hker:A.mulVecLin.ker≠⊥:=by
    intro hz
    rw [hz,finrank_bot] at hnull
    omega
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x,hx0,?_⟩
  intro j hj
  have hh:=congrFun (LinearMap.mem_ker.mp hx) (⟨j,hj⟩:↥L)
  change (∑ k:Fin 5,t j^k.val*x k)=0 at hh
  simpa [fieldQuarticEval,mul_comm] using hh

theorem field_seven_group_native_scalar_moments {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f:Fin 3→K) (hfe:dotProduct f eta=0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K) (ht:Function.Injective t) (hn:n≤7)
    (hA:∀ i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) :
    ∀ j:Fin n,∀ s:Fin 3,
      ∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f) s=0 := by
  intro j s
  let v:I→K:=fun i=>(w i*sigma i)*((T.V i).transpose.mulVec f) s
  have hMo:=field_quartic_native_seven_moments T h eta (dotLin f) hfe A g w sigma t hA C hC (Pi.single s 1)
  have he(i:I): (w i*sigma i) • dotLin f ((T.V i).mulVec (Pi.single s 1))=v i := by
    change (w i*sigma i)*(dotProduct f ((T.V i).mulVec (Pi.single s 1)))=_
    rw [Matrix.mulVec_single_one]
    change (w i*sigma i)*(dotProduct f (fun q=>T.V i q s))=_
    rw [dotProduct_comm f]
    rfl
  simp_rw [he] at hMo
  have hZ:=vector_moments_zero t ht (fieldQuarticMomentBank g v)
    (fun k:Fin n=>hMo ⟨k.val,by omega⟩) j
  exact hZ

theorem field_seven_group_moving_quartic_exclusion {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta f theta:Fin 3→K) (hfe:dotProduct f eta=0) (hft:dotProduct f theta≠0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (g:I→Fin n) (w sigma:I→K) (t:Fin n→K) (ht:Function.Injective t) (hn:n≤7)
    (hA:∀ i,w i≠0→(T.U i).mulVec eta=sigma i • A (affineQuad (t (g i))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) (hCI:LinearIndependent K C)
    (L:Finset (Fin n)) (hL:L.card≤4)
    (hHigh:∀ j∉L,∃ U:MatThree K,∀ i,g i=j→w i≠0→T.U i=sigma i • U) : False := by
  obtain ⟨x,hx,hxL⟩:=field_nonzero_quartic_killing_four t L hL
  let D:MatThree K:=∑ p:Fin 5,x p • C p
  have hD:D≠0:=by
    intro hz
    exact hx (funext fun p=>Fintype.linearIndependent_iff.mp hCI x hz p)
  have hGamma(i:I):T.gamma D i=w i*fieldQuarticEval t x (g i):=by
    change T.gammaLin (∑ p:Fin 5,x p • C p) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hC,
      conicWord,fieldQuarticEval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hGroup:=field_seven_group_native_scalar_moments T h eta f hfe A g w sigma t ht hn hA C hC
  have hsum(p s:Fin 3):∑ i,T.gamma D i*((T.U i).mulVec theta p*((T.V i).transpose.mulVec f s))=0 := by
    let v:I→K:=fun i=>T.gamma D i*((T.U i).mulVec theta p*((T.V i).transpose.mulVec f s))
    have he:∀ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),v i=0 := by
      intro j
      by_cases hj:j∈L
      · apply Finset.sum_eq_zero
        intro i hi
        dsimp [v]
        rw [hGamma,(Finset.mem_filter.mp hi).2,hxL j hj,mul_zero,zero_mul]
      · obtain ⟨U,hU⟩:=hHigh j hj
        calc
          _=(fieldQuarticEval t x j*U.mulVec theta p)*(∑ i∈Finset.univ.filter (fun i=>g i=j),w i*sigma i*((T.V i).transpose.mulVec f s)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            dsimp [v]
            have hig: g i=j:=(Finset.mem_filter.mp hi).2
            rw [hGamma,hig]
            by_cases hw:w i=0
            · simp [hw]
            · rw [hU i hig hw,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
              ring
          _=0:=by rw [hGroup,mul_zero]
    have hh:(∑ j:Fin n,∑ i∈Finset.univ.filter (fun i=>g i=j),v i)=∑ i,v i:=
      Finset.sum_fiberwise Finset.univ g v
    rw [←hh]
    simp [he]
  have hn:=native_weighted_dyad T h D theta f
  have hz:weightedDyad (T.gamma D) 1 (fun i=>(T.U i).mulVec theta) (fun i=>(T.V i).transpose.mulVec f)=0:=by
    ext p s
    simpa [weightedDyad,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply] using hsum p s
  rw [hz] at hn
  exact (smul_ne_zero hft hD) hn.symm

set_option pp.fullNames true
#print axioms field_quartic_native_seven_moments
#print axioms field_nonzero_quartic_killing_four
#print axioms field_seven_group_native_scalar_moments
#print axioms field_seven_group_moving_quartic_exclusion
end M3Integration
