import NativeNineMoments

/-! Native coefficient tests form an independent five-bank.
The nine scalar moments therefore have invertible moment Hankel
matrix, giving the normalized fifteen-dimensional block identity. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem conic_native_coefficients_independent
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (ht:Function.Injective t) (hn:5≤n)
    (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k) :
    LinearIndependent K C := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro x hx
  let t':Fin 5→K:=fun j=>t (Fin.castLE hn j)
  have ht':Function.Injective t':=ht.comp (Fin.castLE_injective hn)
  have hsum(j:Fin 5):∑ k:Fin 5,x k*(t' j)^k.val=0 := by
    obtain ⟨i,hi,hw⟩:=hact (Fin.castLE hn j)
    have hh:=congrArg T.gammaLin hx
    simp only [map_sum,map_smul,map_zero] at hh
    have he:=congrFun hh i
    simp only [Finset.sum_apply] at he
    change (∑ k:Fin 5,(x k • T.gamma (C k)) i)=0 at he
    simp only [Pi.smul_apply,smul_eq_mul,hC,conicWord,hi] at he
    have he':w i*(∑ k:Fin 5,x k*(t' j)^k.val)=0 := by
      rw [Finset.mul_sum]
      convert he using 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [t']
      ring
    exact (mul_eq_zero.mp he').resolve_left hw
  have hz:=Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht' hsum
  intro k
  exact congrFun hz k

theorem nativeMomentGauge_cell
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (C:MatThree K)
    (z:Fin 3→Fin 3→K) (hz:∀ s:Fin 3,∀ r:Fin 3→K,dotProduct (z s) r=B.symm r s)
    (p s:Fin 3) :
    dyadGauge A.symm B.symm C p s=(mapCols A.symm.toLinearMap C).mulVec (z s) p := by
  change B.symm (fun r=>(mapCols A.symm.toLinearMap C) p r) s=_
  rw [←hz,dotProduct_comm]
  rfl

theorem native_conic_moment_gauge_invertible_of_CB
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (ht:Function.Injective t) (hn:5≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCB:∀ k,nativeCB T (C k) (T.gamma (C k)))
    (ell:Fin 9→K) (hMom:∀ e:Fin 9,∑ j,t j^e.val • groupInnerMatrix g w b c j=ell e • (1:MatThree K)) :
    ∃ L:(Fin 5→K)≃ₗ[K](Fin 5→K),∀ x,L x=(momentHankel ell).mulVec x := by
  classical
  obtain ⟨z,hz⟩:=inverse_row_probe B
  let D:Fin 5→MatThree K:=fun k=>dyadGauge A.symm B.symm (C k)
  have hD (k:Fin 5)(p s:Fin 3):D k p s=ell ⟨k.val+p.val+s.val,by have hk:=k.isLt;have hp:=p.isLt;have hs:=s.isLt;omega⟩ := by
    let e:Fin 9:=⟨k.val+p.val+s.val,by have hk:=k.isLt;have hp:=p.isLt;have hs:=s.isLt;omega⟩
    have he:=native_nine_moment_cell_of_CB T g w t b c A B hU hV C hC hCB z hz k p s
    rw [←nativeMomentGauge_cell A B (C k) z hz p s] at he
    change ∑ j,t j^e.val • groupInnerMatrix g w b c j=D k p s • (1:MatThree K) at he
    rw [hMom] at he
    have h:=congrFun (congrFun he 0) 0
    simpa [Matrix.smul_apply,Matrix.one_apply] using h.symm
  have hli:=conic_native_coefficients_independent T g w t ht hn hact C hC
  have hDli:LinearIndependent K D:=hli.map' (dyadGauge A.symm B.symm).toLinearMap
    (LinearMap.ker_eq_bot.mpr (dyadGauge A.symm B.symm).injective)
  let H:=momentHankel ell
  have hker:∀ x:Fin 5→K,H.mulVec x=0→x=0 := by
    intro x hx
    have hsum:∑ k:Fin 5,x k • D k=0 := by
      ext p s
      let j:Fin 5:=⟨p.val+s.val,by have hp:=p.isLt;have hs:=s.isLt;omega⟩
      have hh:=congrFun hx j
      simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,momentHankel,H] at hh
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,hD]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro k _
      have he: (⟨k.val+p.val+s.val,by have hk:=k.isLt;have hp:=p.isLt;have hs:=s.isLt;omega⟩:Fin 9)=
          ⟨j.val+k.val,by have hj:=j.isLt;have hk:=k.isLt;omega⟩ := by
        apply Fin.ext
        dsimp [j];omega
      rw [he,mul_comm]
    exact funext (Fintype.linearIndependent_iff.mp hDli x hsum)
  have hi:Function.Injective H.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    change H.mulVec x=0 at hx
    exact hker x hx
  have hs:Function.Surjective H.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=H.mulVecLin) rfl).mp hi
  exact ⟨LinearEquiv.ofBijective H.mulVecLin ⟨hi,hs⟩,fun x=>rfl⟩

theorem native_conic_moment_gauge_invertible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (ht:Function.Injective t) (hn:5≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (ell:Fin 9→K) (hMom:∀ e:Fin 9,∑ j,t j^e.val • groupInnerMatrix g w b c j=ell e • (1:MatThree K)) :
    ∃ L:(Fin 5→K)≃ₗ[K](Fin 5→K),∀ x,L x=(momentHankel ell).mulVec x := native_conic_moment_gauge_invertible_of_CB T g w t b c ht hn hact A B hU hV C hC (fun k=>nativeCB_gamma T hT (C k)) ell hMom

#print axioms conic_native_coefficients_independent
#print axioms native_conic_moment_gauge_invertible
end M3Integration
