import RationalGroupAffineData
import ZeroStationPhysicalHankel
import NativeConicMomentGauge
import FullPointSixFrame
import StationMaskCoordinates

/-! Lift the five critical quadratic-conductor product words to an
exact physical Hankel bank, without assuming that any active first
factor is rank one. Left and right gauges are transported through
literal reciprocal multiplication. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration.RationalConic
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

def gaugeDualRows (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) : Fin 3→Fin 3→K :=
  fun q p=>A.symm (Pi.single p 1) q

theorem gaugeDualRows_apply (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (x:Fin 3→K) (q:Fin 3) :
    dotProduct (gaugeDualRows A q) x=A.symm x q := by
  have hx:(∑ p:Fin 3,x p • Pi.single p (1:K))=x:=by
    funext p
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs=>rw [←hx,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,gaugeDualRows,dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

theorem gaugeDualRows_independent (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    LinearIndependent K (gaugeDualRows A) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc q
  have hh:=congrArg (fun x:Fin 3→K=>dotProduct x (A (Pi.single q 1))) hc
  rw [sum_dotProduct,zero_dotProduct] at hh
  simp only [smul_dotProduct,gaugeDualRows_apply,A.symm_apply_apply,Pi.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero] at hh
  simpa using hh

def quarticProductIndex (j q:Fin 3):Fin 5:=⟨j.val+q.val,by omega⟩
def quarticRowIndex (j:Fin 5) (q:Fin 3):Fin 7:=⟨j.val+q.val,by omega⟩

theorem quartic_row_hankel_of_overlapping_symmetry
    (R:Fin 5→Fin 3→Fin 3→K)
    (h:∀ p q k:Fin 3,R (quarticProductIndex p q) k=R (quarticProductIndex p k) q) :
    ∃ r:Fin 7→Fin 3→K,∀ j q,R j q=r (quarticRowIndex j q) := by
  let r:Fin 7→Fin 3→K:=![R 0 0,R 0 1,R 0 2,R 1 2,R 2 2,R 3 2,R 4 2]
  have h10:R 1 0=R 0 1:=h 0 1 0
  have h20:R 2 0=R 0 2:=h 0 2 0
  have h11:R 1 1=R 0 2:=(h 1 0 1).trans h20
  have h21:R 2 1=R 1 2:=h 0 2 1
  have h30:R 3 0=R 1 2:=h 1 2 0
  have h31:R 3 1=R 2 2:=h 1 2 1
  have h40:R 4 0=R 2 2:=h 2 2 0
  have h41:R 4 1=R 3 2:=h 2 2 1
  refine ⟨r,?_⟩
  intro j q
  fin_cases j <;> fin_cases q <;> simp [r,quarticRowIndex,h10,h20,h11,h21,h30,h31,h40,h41]

theorem binaryQuadratic_affine_eq_field (t:K) : binaryQuadratic 1 t=affineQuad t := by
  funext j
  fin_cases j <;> simp [binaryQuadratic,affineQuad]

theorem native_quartic_hankel_rows {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (d0:I→Fin 3→K) (hd:(evalBank d0).range≤T.conductorD eta)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec ((T.U i).mulVec eta) (d0 i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p) :
    ∃ r:Fin 7→Fin 3→K,∀ j q,Matrix.vecMul (gaugeDualRows A q) (C j)=r (quarticRowIndex j q) := by
  let u:=gaugeDualRows A
  let v:=gaugeDualRows B
  let d:Fin 3→I→K:=fun p=>evalBank d0 (v p)
  have hdD(p:Fin 3):d p∈T.conductorD eta:=by
    exact hd ⟨v p,rfl⟩
  have hCoeff(p q:Fin 3)(i:I):T.gamma (C (quarticProductIndex p q)) i=T.maskLin eta (u q) i*d p i := by
    have hh:=congrArg (fun X:MatThree K=>dyadGauge A.symm B.symm X q p) (hdyad i)
    -- Move the two physical gauges through the literal outer product.
    simp only [dyadGauge_outer,map_smul,A.symm_apply_apply,B.symm_apply_apply,
      Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [hC]
    change w i*t (g i)^(p.val+q.val)=T.maskLin eta (u q) i*d p i
    rw [T.maskLin_dot]
    change _=dotProduct (u q) ((T.U i).mulVec eta)*dotProduct (d0 i) (v p)
    rw [dotProduct_comm (d0 i),gaugeDualRows_apply,gaugeDualRows_apply]
    rw [hh]
    simp only [binaryQuadratic_affine_eq_field,affineQuad]
    rw [←pow_add,Nat.add_comm p.val q.val]
  have hSym:∀ p q k:Fin 3,Matrix.vecMul (u k) (C (quarticProductIndex p q))=
      Matrix.vecMul (u q) (C (quarticProductIndex p k)) := by
    intro p q k
    obtain ⟨R,hR⟩:=T.exists_conductor_rep eta (d p) (hdD p)
    have he(j:Fin 3):C (quarticProductIndex p j)=R (u j):=by
      apply h.gammaLin_injective
      funext i
      rw [MatrixTape.gammaLin_apply,MatrixTape.gammaLin_apply,hCoeff,hR]
    rw [he,he]
    exact h.conductor_reciprocity eta heta (d p) R hR (u q) (u k)
  exact quartic_row_hankel_of_overlapping_symmetry (fun j q=>Matrix.vecMul (u q) (C j)) hSym

theorem conic_native_coefficients_independent
    {n:Nat} (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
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

theorem native_quartic_words {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (d0:I→Fin 3→K) (hd:(evalBank d0).range≤T.conductorD eta)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec ((T.U i).mulVec eta) (d0 i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) :
    ∃ C:Fin 5→MatThree K,(∀ j,C j∈T.physicalE eta)∧∀ p,T.gamma (C p)=conicWord g w t p := by
  let u:=gaugeDualRows A
  let v:=gaugeDualRows B
  let d:Fin 3→I→K:=fun p=>evalBank d0 (v p)
  have hdD(p:Fin 3):d p∈T.conductorD eta:=hd ⟨v p,rfl⟩
  have hCoeff(p q:Fin 3)(i:I):w i*t (g i)^(p.val+q.val)=T.maskLin eta (u q) i*d p i := by
    have hh:=congrArg (fun X:MatThree K=>dyadGauge A.symm B.symm X q p) (hdyad i)
    simp only [dyadGauge_outer,map_smul,A.symm_apply_apply,B.symm_apply_apply,
      Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [T.maskLin_dot]
    change _=dotProduct (u q) ((T.U i).mulVec eta)*dotProduct (d0 i) (v p)
    rw [dotProduct_comm (d0 i),gaugeDualRows_apply,gaugeDualRows_apply]
    rw [hh]
    simp only [binaryQuadratic_affine_eq_field,affineQuad]
    rw [←pow_add,Nat.add_comm p.val q.val]
  have hex(j:Fin 5):∃ C∈T.physicalE eta,T.gamma C=conicWord g w t j := by
    let p:Fin 3:=⟨min j.val 2,by omega⟩
    let q:Fin 3:=⟨j.val-min j.val 2,by have hj:=j.isLt;omega⟩
    have hpq:p.val+q.val=j.val:=by dsimp [p,q];omega
    obtain ⟨R,hR⟩:=T.exists_conductor_rep eta (d p) (hdD p)
    refine ⟨R (u q),?_,?_⟩
    · change T.gamma (R (u q))∈T.conductorE eta
      have hh:T.gamma (R (u q))=T.maskLin eta (u q)*d p:=funext (hR (u q))
      rw [hh]
      exact mul_mem_productSpan ⟨u q,rfl⟩ (hdD p)
    · funext i
      rw [hR]
      change _=w i*t (g i)^j.val
      rw [←hpq]
      exact (hCoeff p q i).symm
  choose C hC hword using hex
  exact ⟨C,hC,hword⟩

set_option pp.fullNames true
#print axioms gaugeDualRows_apply
#print axioms gaugeDualRows_independent
#print axioms quartic_row_hankel_of_overlapping_symmetry
#print axioms native_quartic_hankel_rows
#print axioms conic_native_coefficients_independent
#print axioms native_quartic_words
end M3Integration.RationalConic
