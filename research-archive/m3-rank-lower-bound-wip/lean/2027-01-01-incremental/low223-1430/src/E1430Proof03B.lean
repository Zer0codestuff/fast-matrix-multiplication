import E1430Proof03A
import E1430Proof02B


/- Exact body of SelectorTriples1430.lean; imports hoisted. -/
/-! An arbitrary native C contraction isolates a chosen literal from one
of two fully missed B stations, using its reciprocal frame. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem gamma_outer_explicit1430 {T:Tape730 (K:=K)}
    (a r c b:Fin 3→K) (i:Fin 21) (h:T.W i=Matrix.vecMulVec c b):
    T.gamma (Matrix.vecMulVec a r) i=dotProduct r c*dotProduct b a:=by
  rw [gamma_outer_wRow,wRow_outer1430 _ _ _ _ h,smul_dotProduct,smul_eq_mul]

theorem alpha_outer_explicit1430 {T:Tape730 (K:=K)}
    (q p c b:Fin 3→K) (i:Fin 21) (h:T.U i=Matrix.vecMulVec c b):
    T.alpha (Matrix.vecMulVec q p) i=dotProduct p c*dotProduct b q:=by
  change T.rotate.gamma (Matrix.vecMulVec q p) i=_
  exact gamma_outer_explicit1430 q p c b i h

theorem isolate_first_missed1430 [IsAlgClosed K] {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p c d c' d':Fin 3→K) (hc':c'≠0) (hsep:c∉K∙c')
    (idx idx':Fin 3→Fin 21) (F:HeldTriple730 T.rotate.rotate c d idx)
    (F':HeldTriple730 T.rotate.rotate c' d' idx')
    (X:Fin 21) (hX:T.V X∈pointBank q) (hXi:∀j,X≠idx j)
    (hzero:∀i,i≠X→(∀j,i≠idx j)→(∀j,i≠idx' j)→
      T.alpha (Matrix.vecMulVec q p) i=0)
    (j:Fin 3) (hj:T.alpha (Matrix.vecMulVec q p) (idx j)≠0):
    T.V (idx j)∈pointBank q:=by
  classical
  obtain ⟨r,hr,hc⟩:=row_separated_probe627 c' c hc' hsep
  let a:=F.d j
  have hn:selectorCoeff1430 T q p a r (idx j)≠0:=by
    rw [selectorCoeff1430,gamma_outer_explicit1430 _ _ _ _ _ (F.hU j)]
    exact mul_ne_zero (mul_ne_zero (by rwa [dotProduct_comm]) (by
      rw [dotProduct_comm];exact F.own j)) hj
  apply selector_isolate_point1430 h q p a r X (idx j) (hXi j) hX hn
  intro i hi hx
  by_cases h0:∃k,i=idx k
  · obtain ⟨k,rfl⟩:=h0
    have hne:k≠j:=fun he=>hx (by rw [he])
    rw [selectorCoeff1430,gamma_outer_explicit1430 _ _ _ _ _ (F.hU k)]
    rw [show dotProduct (F.b k) a=0 from by rw [dotProduct_comm];exact F.cross j k (Ne.symm hne)]
    simp
  · by_cases h1:∃k,i=idx' k
    · obtain ⟨k,rfl⟩:=h1
      rw [selectorCoeff1430,gamma_outer_explicit1430 _ _ _ _ _ (F'.hU k),dotProduct_comm r c',hr]
      simp
    · rw [selectorCoeff1430,hzero i hi (by simpa using h0) (by simpa using h1),mul_zero]

#print axioms gamma_outer_explicit1430
#print axioms alpha_outer_explicit1430
#print axioms isolate_first_missed1430
end M3Low1430
