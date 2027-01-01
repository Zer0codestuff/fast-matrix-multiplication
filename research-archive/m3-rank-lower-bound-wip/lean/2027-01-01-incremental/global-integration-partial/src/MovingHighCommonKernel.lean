import NonzeroProjectedGroupBank

/-! A common fixed source kernel for all active high U factors
is impossible when there are at most four low directions. Choose
a nonzero quartic vanishing on those directions and a nonzero
common-kernel input. Exact native weighted identity contradicts
the resulting zero contraction. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem moving_high_common_kernel_impossible {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (g:I→Fin n) (w:I→F) (t:Fin n→F)
    (C:Fin 5→MatThree F) (hC:∀p,T.gamma (C p)=conicWord g w t p) (hCI:LinearIndependent F C)
    (L:Finset (Fin n)) (hL:L.card≤4)
    (theta:Fin 3→F) (htheta:theta≠0)
    (hHigh:∀i,w i≠0→g i∉L→(T.U i).mulVec theta=0):False := by
  obtain ⟨x,hx,hxL⟩:=field_nonzero_quartic_killing_four t L hL
  let D:MatThree F:=∑p:Fin 5,x p • C p
  have hD:D≠0:=by
    intro hz
    exact hx (funext fun p=>Fintype.linearIndependent_iff.mp hCI x hz p)
  have hGamma(i:I):T.gamma D i=w i*fieldQuarticEval t x (g i):=by
    change T.gammaLin (∑ p:Fin 5,x p • C p) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hC,
      conicWord,fieldQuarticEval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord htheta
  let f:Fin 3→F:=Pi.single j 1
  have hft:dotProduct f theta≠0:=by simpa [f,single_dotProduct] using hj
  have hn:=native_weighted_dyad T h D theta f
  have hz:weightedDyad (T.gamma D) 1 (fun i=>(T.U i).mulVec theta) (fun i=>(T.V i).transpose.mulVec f)=0:=by
    unfold weightedDyad
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hw:w i=0
    · simp [hGamma,hw]
    by_cases hj:g i∈L
    · simp [hGamma,hxL _ hj]
    · simp [hHigh i hw hj,Matrix.zero_vecMulVec]
  rw [hz] at hn
  exact smul_ne_zero hft hD hn.symm

set_option pp.fullNames true
#print axioms moving_high_common_kernel_impossible
end M3Integration
