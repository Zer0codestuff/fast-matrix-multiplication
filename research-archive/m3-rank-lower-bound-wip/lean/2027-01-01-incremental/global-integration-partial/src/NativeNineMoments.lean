import ConicWords
import ConicMomentIdentity
import DoubleBankTape

/-! Native nine moments for a common affine first/row conic on the
active support. All inactive weights are literally zero; gauges
act on physical column tests and dual row probes, not on labels. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

def groupInnerMatrix (g:I→Fin n) (w:I→K) (b c:I→Fin 3→K) (j:Fin n):MatThree K:=
  ∑ i,if g i=j then w i • Matrix.vecMulVec (b i) (c i) else 0

def evalEntryDual (s:Fin 3):Module.Dual K (Fin 3→K):=
  { toFun x:=x s
    map_add' _ _:=rfl
    map_smul' _ _:=rfl }

-- A literal coordinate probe for the inverse physical row gauge.
theorem inverse_row_probe (B:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    ∃ z:Fin 3→Fin 3→K,∀ s:Fin 3,∀ r:Fin 3→K,dotProduct (z s) r=B.symm r s := by
  classical
  have hex(s:Fin 3):∃ x:Fin 3→K,dotLin x=(evalEntryDual s).comp B.symm.toLinearMap :=
    dotLin_surjective _
  choose z hz using hex
  refine ⟨z,?_⟩
  intro s r
  exact congrArg (fun f:Module.Dual K (Fin 3→K)=>f r) (hz s)

theorem native_nine_moment_cell_of_CB
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCB:∀ k,nativeCB T (C k) (T.gamma (C k)))
    (z:Fin 3→Fin 3→K) (hz:∀ s:Fin 3,∀ r:Fin 3→K,dotProduct (z s) r=B.symm r s)
    (k:Fin 5) (p s:Fin 3) :
    ∑ j,t j^(k.val+p.val+s.val) • groupInnerMatrix g w b c j=
      ((mapCols A.symm.toLinearMap (C k)).mulVec (z s) p) • (1:MatThree K) := by
  classical
  ext q r
  let X:MatThree K:=Matrix.vecMulVec (z s) (Pi.single r 1)
  have hnative:=nativeCB_mapCols (C k) (T.gamma (C k)) (hCB k) A.symm.toLinearMap X
  have hh:=congrFun (congrFun hnative p) q
  rw [hC] at hh
  have hbeta(i:I)(hi:w i≠0):T.beta X i=c i r*t (g i)^s.val := by
    rw [beta_outer_single T (z s) r i,hV i hi,Matrix.vecMulVec_mulVec]
    simp only [Pi.smul_apply,op_smul_eq_mul]
    rw [dotProduct_comm,hz,B.symm_apply_apply]
    simp [affineQuad,mul_comm]
  have hRight:((mapCols A.symm.toLinearMap (C k))*X) p q=
      ((mapCols A.symm.toLinearMap (C k)).mulVec (z s) p)*(if q=r then 1 else 0) := by
    change ((mapCols A.symm.toLinearMap (C k))*Matrix.vecMulVec (z s) (Pi.single r 1)) p q=_
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_apply]
    simp [Pi.single_apply,eq_comm]
  rw [hRight] at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at hh ⊢
  rw [←hh]
  simp only [groupInnerMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw:w i=0
  · simp [hw,conicWord]
  · rw [hU i hw,hbeta i hw,mapCols_outer_general,LinearEquiv.coe_coe,A.symm_apply_apply]
    simp only [Matrix.vecMulVec_apply,affineQuad,conicWord]
    have he:∑ j:Fin n,t j^(k.val+p.val+s.val)*(if g i=j then w i*(b i q*c i r) else 0)=
        t (g i)^(k.val+p.val+s.val)*(w i*(b i q*c i r)) := by
      simp only [mul_ite,mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    have hs:∑ j:Fin n,t j^(k.val+p.val+s.val)*(if g i=j then w i • Matrix.vecMulVec (b i) (c i) else 0) q r=
        ∑ j:Fin n,t j^(k.val+p.val+s.val)*(if g i=j then w i*(b i q*c i r) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:g i=j <;> simp [h,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    rw [hs,he,pow_add,pow_add]
    ring

theorem native_nine_moment_cell
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (z:Fin 3→Fin 3→K) (hz:∀ s:Fin 3,∀ r:Fin 3→K,dotProduct (z s) r=B.symm r s)
    (k:Fin 5) (p s:Fin 3) :
    ∑ j,t j^(k.val+p.val+s.val) • groupInnerMatrix g w b c j=
      ((mapCols A.symm.toLinearMap (C k)).mulVec (z s) p) • (1:MatThree K) := native_nine_moment_cell_of_CB T g w t b c A B hU hV C hC (fun k=>nativeCB_gamma T hT (C k)) z hz k p s

theorem native_nine_scalar_moments_of_CB
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCB:∀ k,nativeCB T (C k) (T.gamma (C k))) :
    ∃ ell:Fin 9→K,∀ e:Fin 9,∑ j,t j^e.val • groupInnerMatrix g w b c j=ell e • (1:MatThree K) := by
  obtain ⟨z,hz⟩:=inverse_row_probe B
  have hex(e:Fin 9):∃ l:K,∑ j,t j^e.val • groupInnerMatrix g w b c j=l • (1:MatThree K) := by
    let k:Fin 5:=⟨min e.val 4,by omega⟩
    let p:Fin 3:=⟨min (e.val-k.val) 2,by omega⟩
    let s:Fin 3:=⟨e.val-k.val-p.val,by have he:=e.isLt;dsimp [k,p];omega⟩
    have he:k.val+p.val+s.val=e.val := by dsimp [k,p,s];omega
    exact ⟨_,by simpa only [he] using native_nine_moment_cell_of_CB T g w t b c A B hU hV C hC hCB z hz k p s⟩
  choose ell hell using hex
  exact ⟨ell,hell⟩

theorem native_nine_scalar_moments
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k) :
    ∃ ell:Fin 9→K,∀ e:Fin 9,∑ j,t j^e.val • groupInnerMatrix g w b c j=ell e • (1:MatThree K) := native_nine_scalar_moments_of_CB T g w t b c A B hU hV C hC (fun k=>nativeCB_gamma T hT (C k))

set_option pp.fullNames true
#print axioms inverse_row_probe
#print axioms native_nine_moment_cell
#print axioms native_nine_scalar_moments
end M3Integration
