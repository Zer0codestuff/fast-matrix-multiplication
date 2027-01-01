import SecondZeroSubcode
import GenericEvalLineOpen
import LiteralFiveCapacity
import LiteralDownwardCapacity
/-! Capacity for a set on which a second-conductor subcode vanishes,
using simultaneous generic rank-zero/one conditions of literal trace
annihilators. Sharp ordinary four-capacity is unnecessary. -/
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.traceAnnihilator_evalLow_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0 ∧ ∀ eta,MvPolynomial.eval eta p≠0→
      (∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)∧
      (∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
        traceAnnihilator (activeV T G)=⊥) := by
  classical
  let L : Finset I→Submodule K (Matrix (Fin 3) (Fin 3) K) := fun G=>traceAnnihilator (activeV T G)
  obtain ⟨p,hp,hp'⟩:=finite_evalLine_open L
  obtain ⟨q,hq,hq'⟩:=finite_evalZero_open L
  refine ⟨p*q,mul_ne_zero hp hq,fun eta heta=>?_⟩
  rw [map_mul] at heta
  exact ⟨hp' eta (mul_ne_zero_iff.mp heta).1,hq' eta (mul_ne_zero_iff.mp heta).2⟩

theorem MatrixTape.BrentExact.secondZeroSubcode_capacity
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (D:Submodule K (I→K)) (hD:D≤T.secondZ eta) (hD0:D≠⊥)
    (G:Finset I) (hzero:∀ d∈D,∀ i∈G,d i=0)
    (hline:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥) :
    Module.finrank K (activeV T G)+Module.finrank K D≤5 ∧ G.card+Module.finrank K D≤9 := by
  let L:=activeV T G
  let X:=traceAnnihilator L
  let f:=evalOn X eta
  let d:=Module.finrank K D
  have hd0:0<d := by
    by_contra! hn
    exact hD0 (Submodule.finrank_eq_zero.mp (by omega))
  have hb:=h.secondZeroSubcode_eval_budget eta heta h1 hnz D hD hD0 G hzero
  change Module.finrank K f.range+Module.finrank K L+d+2≤9 at hb
  have hX:=finrank_traceAnnihilator L
  change Module.finrank K L+Module.finrank K X=3*3 at hX
  have hbound:Module.finrank K L+d≤5 := by
    by_contra! hn
    have hfr:Module.finrank K f.range≤1:=by omega
    have hXrank:=evalLine_literal_finrank_le_three X (hline hfr)
    have hfr0:Module.finrank K f.range=0:=by omega
    have hX0:X=⊥ := hzeroEval hfr0
    rw [hX0,finrank_bot] at hX
    omega
  refine ⟨hbound,?_⟩
  have hcap (J:Finset I) (hJ:Module.finrank K (labelSpan (K:=K) T.V J)≤5) : J.card≤9 :=
    literalFiveCapacity_W h.rotate.rotate (by simp) (by simp) (by simp) (by omega) J hJ
  have hd5 : d≤5 := by omega
  have hL : Module.finrank K (labelSpan (K:=K) T.V G)≤5-d := by
    change Module.finrank K L≤5-d
    omega
  have hB := literal_span_cap_downward (K:=K) T.V 5 9 (5-d) (by omega) (by omega) hcap G hL
  omega

#print axioms MatrixTape.traceAnnihilator_evalLow_open
#print axioms MatrixTape.BrentExact.secondZeroSubcode_capacity
end M3Foundation
