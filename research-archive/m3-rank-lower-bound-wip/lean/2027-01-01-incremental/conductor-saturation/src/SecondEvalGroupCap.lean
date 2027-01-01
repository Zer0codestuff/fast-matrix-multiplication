import SecondZeroSubcodeCapacity
import SecondExactResponseFibres
/-! Projective second-conductor evaluation groups of a three-dimensional
Z: point capacity seven and plane capacity eight, sufficient for the
rank-one fibre argument of t3 q6. -/
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.secondEvalGroup_capacity
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (H:Submodule K (Module.Dual K (T.secondZ eta))) (hH:Module.finrank K H≤2)
    (G:Finset I) (hgroup:∀ i∈G,secondEvalForm (T.secondZ eta) i∈H)
    (hline:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥) :
    G.card≤6+Module.finrank K H := by
  let Z:=T.secondZ eta
  let D:=H.dualCoannihilator.map Z.subtype
  have hd : Module.finrank K H+Module.finrank K D=3 := by
    change Module.finrank K H+Module.finrank K (H.dualCoannihilator.map Z.subtype)=3
    rw [←(Submodule.equivMapOfInjective Z.subtype Subtype.val_injective H.dualCoannihilator).finrank_eq]
    exact (Subspace.finrank_add_finrank_dualCoannihilator_eq H).trans ht
  have hD:D≤Z := by rintro x ⟨z,hz,rfl⟩; exact z.property
  have hD0:D≠⊥ := by intro hz; rw [hz,finrank_bot] at hd;omega
  have hzero : ∀ d∈D,∀ i∈G,d i=0 := by
    rintro d ⟨z,hz,rfl⟩ i hi
    exact (Submodule.mem_dualCoannihilator z).mp hz _ (hgroup i hi)
  obtain ⟨_,hc⟩:=h.secondZeroSubcode_capacity hI eta heta h1 hnz D hD hD0 G hzero hline hzeroEval
  omega

#print axioms MatrixTape.BrentExact.secondEvalGroup_capacity
end M3Foundation
