import AllLowConductorGroupBound

/-! Native five-test bank and exact support derived from the actual
critical conductor dyad coordinates, not only gamma-range realization. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem affine_conductor_native_words
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (eta:Fin 3→K) (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hdyad:∀ i,Matrix.vecMulVec ((T.U i).mulVec eta) (conductorCoordinates T eta hd i)=w i •
      Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) :
    Module.finrank K (T.physicalE eta)=5 ∧
    supported T (Finset.univ.filter (fun i=>w i≠0)) (T.physicalE eta) ∧
    ∃ C:Fin 5→MatThree K,(∀ p,C p∈T.physicalE eta) ∧ (∀ p,T.gamma (C p)=conicWord g w t p) := by
  classical
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let d:=conductorCoordinates T eta hd
  have hcode:dyadCode a d=T.conductorE eta:=actual_conductor_dyadCode_eq T eta hd
  have hex(p:Fin 5):∃ C∈T.physicalE eta,T.gamma C=conicWord g w t p := by
    have hw:(fun i=>powerDual A B p (Matrix.vecMulVec (a i) (d i)))=conicWord g w t p := by
      funext i
      rw [hdyad,map_smul,powerDual_quadratic]
      rfl
    have hmem:conicWord g w t p∈T.conductorE eta := by
      rw [←hcode,←hw]
      exact dyad_eval_mem a d (powerDual A B p)
    obtain ⟨C,hC⟩:=T.conductorE_le_testCode eta hmem
    refine ⟨C,?_ ,hC⟩
    change T.gammaLin C∈T.conductorE eta
    rw [hC]
    exact hmem
  choose C hCmem hC using hex
  refine ⟨(hT.finrank_physicalE eta).trans he,?_ ,C,hCmem,hC⟩
  intro D hD i hi
  have hi0:w i=0 := by simpa using hi
  have h0:Matrix.vecMulVec (a i) (d i)=0 := by simpa [hi0] using hdyad i
  have hp:D∈T.physicalE eta:=hD
  change T.gamma D∈T.conductorE eta at hp
  have hm:T.gamma D∈dyadCode a d:=hcode.symm ▸ hp
  rw [←dualDyadEval_range] at hm
  obtain ⟨f,hf⟩:=hm
  have h:=congrFun hf i
  change f (Matrix.vecMulVec (a i) (d i))=T.gamma D i at h
  rw [h0,map_zero] at h
  exact h.symm

set_option pp.fullNames true
#print axioms affine_conductor_native_words
end M3Integration
