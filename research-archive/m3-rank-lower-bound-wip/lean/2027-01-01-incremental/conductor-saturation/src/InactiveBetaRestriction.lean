import FullLiteralVBank
import SecondConductorPhysical
/-! For a five-dimensional second product in the six-dimensional
zero-beta code, inactive literal V factors are proportional by generic
pair projection. Consequently a linear combination of inactive beta
forms vanishing on B eta=0 is identically zero. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

def secondInactive (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (i:I) : Prop :=
    ∀ z:T.secondZ eta,z.val i=0

theorem MatrixTape.BrentExact.inactive_literal_proportional
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) (heta:eta≠0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (i j:I) (hi:secondInactive T eta i) (hj:secondInactive T eta j) : T.V i∈K∙T.V j := by
  let B:=T.zeroBetaCode eta
  let P:=productSpan (T.maskSpace eta) (T.secondZ eta)
  have hPB:P≤B:=productSpan_conductor_le _ _
  let P':=P.comap B.subtype
  have hmap:P'.map B.subtype=P:=by
    apply Submodule.map_comap_eq_self
    rwa [Submodule.range_subtype]
  have hp':5≤Module.finrank K P':=by
    have hh:=(Submodule.equivMapOfInjective B.subtype Subtype.val_injective P').finrank_eq
    rw [hmap] at hh
    rw [hh]
    exact hq
  have hb:Module.finrank K B=6:=by
    have hh:=h.finrank_zeroBetaCode eta heta
    simp only [Fintype.card_fin] at hh
    change Module.finrank K B+3=3*3 at hh
    omega
  let f:I→Module.Dual K B:=fun k=>(LinearMap.proj k).comp B.subtype
  have hf (k:I) (hk:secondInactive T eta k):f k∈P'.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator (f k)).mpr
    intro x hx
    have hle:P≤(LinearMap.proj k).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨m,hm,z,hz,rfl⟩
      change m k*z k=0
      have hz' := hk ⟨z,hz⟩
      change z k=0 at hz'
      rw [hz',mul_zero]
    exact hle hx
  have hf0 : f j≠0 := by
    obtain ⟨C,hC,hCj⟩:=h.generic_projected_V_nonzero eta hgen j (hV j)
    intro hz
    have hCcode:T.beta C∈B:=⟨C,hC,rfl⟩
    exact hCj (by have hh:=LinearMap.congr_fun hz ⟨T.beta C,hCcode⟩;exact hh)
  have hAnn:=Subspace.finrank_add_finrank_dualAnnihilator_eq P'
  rw [hb] at hAnn
  have hpos:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem (f j) P'.dualAnnihilator).mpr (hf j hj))
  rw [finrank_span_singleton hf0] at hpos
  have h1:Module.finrank K P'.dualAnnihilator=1:=by omega
  have hEq:K∙f j=P'.dualAnnihilator:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hf j hj)) (by rw [h1,finrank_span_singleton hf0])
  have hm:=hf i hi
  rw [← hEq] at hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  apply T.beta_restriction_proportional_literal eta hgen i j (hV j) c
  intro C hC
  have hCcode:T.beta C∈B:=⟨C,hC,rfl⟩
  have hh:=LinearMap.congr_fun hc ⟨T.beta C,hCcode⟩
  exact hh.symm

theorem MatrixTape.BrentExact.inactive_beta_linear_combination
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) (heta:eta≠0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (w:I→K) (hw:∀ i,¬secondInactive T eta i→w i=0)
    (hz:∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→∑ i,w i*T.beta B i=0) :
    ∀ B:Matrix (Fin 3) (Fin 3) K,∑ i,w i*T.beta B i=0 := by
  classical
  by_cases hn:∃ j:I,secondInactive T eta j
  · obtain ⟨j,hj⟩:=hn
    have he (i:I) (hi:secondInactive T eta i):∃ c:K,T.V i=c•T.V j := by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (h.inactive_literal_proportional eta heta hgen hV hq i j hi hj)
      exact ⟨c,hc.symm⟩
    let c:I→K:=fun i=>if hi:secondInactive T eta i then Classical.choose (he i hi) else 0
    have hfact (i:I) (B:Matrix (Fin 3) (Fin 3) K):w i*T.beta B i=(w i*c i)*T.beta B j := by
      by_cases hi:secondInactive T eta i
      · have hv:T.V i=c i•T.V j := by simpa [c,hi] using Classical.choose_spec (he i hi)
        have hh : T.beta B i=c i*T.beta B j := by
          change tracePairLin B (T.V i)=c i*tracePairLin B (T.V j)
          rw [hv,map_smul,smul_eq_mul]
        rw [hh,mul_assoc]
      · simp [hw i hi]
    have htotal (B:Matrix (Fin 3) (Fin 3) K) : ∑ i,w i*T.beta B i=(∑ i,w i*c i)*T.beta B j := by
      simp_rw [hfact];rw [Finset.sum_mul]
    obtain ⟨C,hC,hCj⟩:=h.generic_projected_V_nonzero eta hgen j (hV j)
    have hh:=hz C hC
    rw [htotal] at hh
    have hcoef:∑ i,w i*c i=0 := (mul_eq_zero.mp hh).resolve_right hCj
    intro B
    rw [htotal,hcoef,zero_mul]
  · intro B
    apply Finset.sum_eq_zero
    intro i hi
    rw [hw i (fun hI=>hn ⟨i,hI⟩),zero_mul]

#print axioms MatrixTape.BrentExact.inactive_literal_proportional
#print axioms MatrixTape.BrentExact.inactive_beta_linear_combination
end M3Foundation
