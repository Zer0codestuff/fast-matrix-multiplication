import Chart730CancellationGeneral
import CapacityIntegration
/-! Native selection connector for a chart ending in a mixed rank-four
outside bank. The no-new-atom premise is explicit (to be discharged from
actual station enumeration). -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K : Type*} [Field K]

theorem leftProj730_zero_point (d : K) (V : Mat3 (K:=K))
    (h : leftProj730 d V=0) :
    V∈pointBank ![0,d,1] := by
  intro j
  refine Submodule.mem_span_singleton.mpr ⟨V 2 j,?_⟩
  have h0 := congrFun (congrFun h 0) j
  have h1 := congrFun (congrFun h 1) j
  have e0 : V 0 j=0 := by simpa [leftProj730,proj730] using h0
  have e1 : V 1 j-d*V 2 j=0 := by simpa [leftProj730,proj730] using h1
  funext i
  fin_cases i
  · simp [e0]
  · simpa [mul_comm] using (sub_eq_zero.mp e1).symm
  · simp

theorem chart730_new_alpha_atom {T : Tape730 (K:=K)} (h : T.BrentExact)
    (d : K) (w : Fin 3→K) (hw : w≠0)
    (hz : ∀ i j s,T.alpha (Matrix.vecMulVec ![0,d,1] w) i*
      leftProj730 d (T.V i) j s=0) :
    (activeSlice T.rotate (Matrix.vecMulVec ![0,d,1] w)).card=3 := by
  classical
  have hq : (![0,d,1]:Fin 3→K)≠0 := by
    intro he
    have hh := congrFun he 2
    simpa using hh
  have hlow := rankOne_support_mass h.rotate ![0,d,1] w hq hw
  have hup := exact_point_capacity3 h.rotate (by simp) ![0,d,1] hq
    (activeSlice T.rotate (Matrix.vecMulVec ![0,d,1] w)) (by
      intro i hi
      have ha : T.alpha (Matrix.vecMulVec ![0,d,1] w) i≠0 := by
        simpa [activeSlice,MatrixTape.alpha] using hi
      have hp : leftProj730 d (T.V i)=0 := by
        ext j s
        exact (mul_eq_zero.mp (hz i j s)).resolve_left ha
      exact leftProj730_zero_point d (T.V i) hp)
  simpa using le_antisymm hup hlow

def exc730 (i : Fin 21) : Finset (Fin 21) := insert 6 (insert i mixedSet730)

theorem mixed730_native {T : Tape730 (K:=K)} (h : T.BrentExact)
    (d : K) (w : Fin 3→K) (hw:w≠0)
    (j : Fin 21) (hj : j∉mixedSet730) (c epsilon A sigma delta:K) (r:Fin 3→K)
    (hsigma : sigma≠0)
    (hs : ∀ i∉exc730 j,T.alpha (Matrix.vecMulVec ![0,d,1] w) i=0)
    (hx : leftProj730 d (T.V 6)=0)
    (hW : ∀ i∈mixedSet730,T.W i=mixedKnown730 c epsilon A sigma i)
    (hWh : T.W j=mixedUnknown730 epsilon delta r)
    (hnew : (activeSlice T.rotate (Matrix.vecMulVec ![0,d,1] w)).card≠3) :
    let k := T.alpha (Matrix.vecMulVec ![0,d,1] w)
    let v := k j • leftProj730 d (T.V j)
    v≠0 ∧ k j≠0 ∧
      ∀ p s,
        k 1*leftProj730 d (T.V 1) p s=0 ∧
        k 8*leftProj730 d (T.V 8) p s=0 ∧
        k 3*leftProj730 d (T.V 3) p s =
             -A*(k 9*leftProj730 d (T.V 9) p s)-delta*v p s ∧
        sigma*(k 9*leftProj730 d (T.V 9) p s)= -r 0*v p s ∧
        k 10*leftProj730 d (T.V 10) p s= -r 1*v p s ∧
        k 11*leftProj730 d (T.V 11) p s= -r 2*v p s := by
  classical
  let k := T.alpha (Matrix.vecMulVec ![0,d,1] w)
  let v : M23 (K:=K) := k j • leftProj730 d (T.V j)
  have he (p : Fin 2) (s : Fin 3) :
      k 1*leftProj730 d (T.V 1) p s=0 ∧
      k 8*leftProj730 d (T.V 8) p s=0 ∧
      k 3*leftProj730 d (T.V 3) p s =
        -A*(k 9*leftProj730 d (T.V 9) p s)-delta*v p s ∧
      sigma*(k 9*leftProj730 d (T.V 9) p s)= -r 0*v p s ∧
      k 10*leftProj730 d (T.V 10) p s= -r 1*v p s ∧
      k 11*leftProj730 d (T.V 11) p s= -r 2*v p s := by
    let f : Fin 21→K := fun i=>k i*leftProj730 d (T.V i) p s
    have hf : ∀ i∉insert j mixedSet730,f i=0 := by
      intro i hi
      by_cases h6:i=6
      · subst i; simp [f,hx]
      · have hn : i∉exc730 j := by simpa [exc730,h6] using hi
        change k i*leftProj730 d (T.V i) p s=0
        rw [show k i=0 from hs i hn,zero_mul]
    have hz : ∀ t q,∑ i,f i*T.W i t q=0 := fun t q =>
      projected_alpha730_zero h d w p s t q
    exact mixed730_cancel_general T.W f j hj c epsilon A sigma delta r hf hW hWh hz
  have hv : v≠0 := by
    intro hzero
    apply hnew
    apply chart730_new_alpha_atom h d w hw
    intro i p s
    have hh := he p s
    have h9 : k 9*leftProj730 d (T.V 9) p s=0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hsigma
      simpa [hzero] using hh.2.2.2.1
    have h3 : k 3*leftProj730 d (T.V 3) p s=0 := by
      simpa [hzero,h9] using hh.2.2.1
    have h10 : k 10*leftProj730 d (T.V 10) p s=0 := by simpa [hzero] using hh.2.2.2.2.1
    have h11 : k 11*leftProj730 d (T.V 11) p s=0 := by simpa [hzero] using hh.2.2.2.2.2
    have hj0 : k j*leftProj730 d (T.V j) p s=0 := congrFun (congrFun hzero p) s
    by_cases hn : i∈exc730 j
    · simp [exc730,mixedSet730] at hn
      rcases hn with h6|hj'|h1|h3'|h8|h9'|h10'|h11' <;> subst i
      · simp [hx]
      · exact hj0
      · exact hh.1
      · exact h3
      · exact hh.2.1
      · exact h9
      · exact h10
      · exact h11
    · rw [hs i hn,zero_mul]
  have hk : k j≠0 := by
    intro hz
    exact hv (by simp [v,hz])
  exact ⟨hv,hk,he⟩

#print axioms leftProj730_zero_point
#print axioms chart730_new_alpha_atom
#print axioms mixed730_native
end M3Low223
