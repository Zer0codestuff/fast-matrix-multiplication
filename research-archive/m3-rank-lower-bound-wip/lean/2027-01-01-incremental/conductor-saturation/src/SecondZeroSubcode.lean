import ExceptionalDirection
import SecondConductorBound
import SecondConductorPhysical
import TraceAnnihilator
import NativeSlice
/-! Native projected coefficient-rank bound from any second-conductor
subcode vanishing on a label set. This works even before maximal-product
or group assumptions. -/
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.secondZeroSubcode_eval_budget
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (D:Submodule K (I→K)) (hD:D≤T.secondZ eta) (hD0:D≠⊥)
    (G:Finset I) (hzero:∀ d∈D,∀ i∈G,d i=0) :
    Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range+
      Module.finrank K (activeV T G)+Module.finrank K D+2≤9 := by
  let M := T.maskSpace eta
  let P := productSpan M D
  let L := activeV T G
  let X := traceAnnihilator L
  let f := evalOn X eta
  let E := f.ker.map X.subtype
  have hm : Module.finrank K M=3 := by simpa using h.finrank_maskSpace eta heta
  have hM0:M≠⊥ := by intro hz; rw [hz,finrank_bot] at hm;omega
  have hz : ∀ a∈M,∀ b∈D,a≠0→b≠0→a*b≠0 := by
    intro a ha b hb ha0 hb0 he
    obtain ⟨u,rfl⟩:=ha
    obtain ⟨B,hB,hcoef⟩ := Submodule.mem_map.mp (conductor_le_of_one h1 (hD hb))
    have hu:u≠0 := by intro hu; apply ha0; rw [hu,map_zero]
    have hB0:=hnz u hu B (fun i=>by rw [show T.beta B i=b i from congrFun hcoef i]; exact congrFun he i)
    apply hb0
    rw [← hcoef,hB0,map_zero]
  have hp := productSpan_finrank_hopf M D hM0 hD0 hz
  change Module.finrank K M+Module.finrank K D≤Module.finrank K P+1 at hp
  have hP : P≤E.map T.betaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    have hmd : m*d∈T.zeroBetaCode eta := (hD hd) m hm
    obtain ⟨B,hB,hβ⟩:=Submodule.mem_map.mp hmd
    have hBX : B∈X := by
      apply (mem_traceAnnihilator_iff L B).mpr
      have hle : L≤(tracePairLin B).ker := by
        apply Submodule.span_le.mpr
        rintro V ⟨i,rfl⟩
        change tracePairLin B (T.V i.val)=0
        change T.beta B i.val=0
        rw [show T.beta B i.val=(m*d) i.val from congrFun hβ i.val]
        rw [Pi.mul_apply,hzero d hd i.val i.property,mul_zero]
      intro V hV
      exact (tracePairLin_symm V B).trans (hle hV)
    have hBE:B∈E := by
      refine ⟨⟨B,hBX⟩,?_,rfl⟩
      change B.mulVec eta=0
      exact hB
    exact ⟨B,hBE,hβ⟩
  have hpE := Submodule.finrank_mono hP
  rw [←(Submodule.equivMapOfInjective T.betaLin h.betaLin_injective E).finrank_eq,
    ←(Submodule.equivMapOfInjective X.subtype Subtype.val_injective f.ker).finrank_eq] at hpE
  have hdX:=finrank_traceAnnihilator L
  change Module.finrank K L+Module.finrank K X=3*3 at hdX
  have hd:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K X at hd
  change Module.finrank K f.range+Module.finrank K L+Module.finrank K D+2≤9
  omega

#print axioms MatrixTape.BrentExact.secondZeroSubcode_eval_budget
end M3Foundation
