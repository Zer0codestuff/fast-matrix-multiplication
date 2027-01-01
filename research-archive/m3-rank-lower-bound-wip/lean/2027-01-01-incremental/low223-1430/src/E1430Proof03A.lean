import E1430Proof02B
import MixedBankIntersection627
import PlaneSixCompanion730


/- Exact body of SelectorNative1430.lean; imports hoisted. -/
/-! An isolated selector may be probed by arbitrary C tests. A separated
column-bank projection erases a whole independent reciprocal row group. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

def selectorCoeff1430 (T:Tape730 (K:=K)) (q p a r:Fin 3→K) (i:Fin 21):K:=
  T.gamma (Matrix.vecMulVec a r) i*T.alpha (Matrix.vecMulVec q p) i

theorem selector_native1430 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p a r:Fin 3→K):
    ∑i,selectorCoeff1430 T q p a r i • T.V i=
      Matrix.vecMulVec q p*Matrix.vecMulVec a r:=h.mul_cycleAC _ _

theorem selector_isolate_point1430 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p a r:Fin 3→K) (X i:Fin 21) (hXi:X≠i) (hX:T.V X∈pointBank q)
    (hi:selectorCoeff1430 T q p a r i≠0)
    (hzero:∀j,j≠X→j≠i→selectorCoeff1430 T q p a r j=0):
    T.V i∈pointBank q:=by
  classical
  let f:=selectorCoeff1430 T q p a r
  have he:∑j∈({X,i}:Finset (Fin 21)),f j•T.V j=
      Matrix.vecMulVec q p*Matrix.vecMulVec a r:=by
    rw [←selector_native1430 h q p a r]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hn
    rw [show f j=0 from hzero j (fun he=>hn (by simp [he])) (fun he=>hn (by simp [he])),zero_smul]
  rw [Finset.sum_insert (by simpa using hXi),Finset.sum_singleton] at he
  have hmem:f X•T.V X+f i•T.V i∈pointBank q:=by
    rw [he,Matrix.vecMulVec_mul_vecMulVec]
    intro j
    exact Submodule.mem_span_singleton.mpr ⟨((dotProduct p a) • r) j,by funext k;simp [Matrix.vecMulVec_apply,mul_comm]⟩
  have hh:=Submodule.sub_mem (pointBank q) hmem (Submodule.smul_mem _ (f X) hX)
  have heq:f X•T.V X+f i•T.V i-f X•T.V X=f i•T.V i:=by abel
  rw [heq] at hh
  exact (Submodule.smul_mem_iff _ hi).mp hh

theorem point_selector_actual1430 [IsAlgClosed K] {T:Tape730 (K:=K)}
    (h:T.BrentExact) (q p:Fin 3→K) (hq:q≠0) (hp:p≠0) (X:Fin 21)
    (hx:T.alpha (Matrix.vecMulVec q p) X=1)
    (hbank:∀i,T.alpha (Matrix.vecMulVec q p) i≠0→T.V i∈pointBank q)
    (hcover:∀G,CAtom T.rotate G→X∉G):False:=by
  classical
  let G:=activeSlice T.rotate (Matrix.vecMulVec q p)
  have hG3:G.card≤3:=exact_point_capacity3 h.rotate (by simp) q hq G (by
    intro i hi;exact hbank i (by simpa only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hi))
  have hGlo:3≤G.card:=by
    have hh:=rankOne_support_mass h.rotate q p hq hp
    simpa [G] using hh
  have hcard:G.card=3:=le_antisymm hG3 hGlo
  have ha:CAtom T.rotate G:=⟨hcard,q,p,hq,hp,rfl⟩
  apply hcover G ha
  change X∈Finset.univ.filter (fun i=>T.alpha (Matrix.vecMulVec q p) i≠0)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hx];exact one_ne_zero⟩

#print axioms selector_native1430
#print axioms selector_isolate_point1430
#print axioms point_selector_actual1430
end M3Low1430
