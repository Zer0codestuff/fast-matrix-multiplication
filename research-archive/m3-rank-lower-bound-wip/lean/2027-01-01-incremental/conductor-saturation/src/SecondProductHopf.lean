import SecondConductorPhysical
/-! Full second-conductor product dimension from zero-free native
multiplication; no maximality premise on a subcode. -/
namespace M3Foundation
open M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.secondSubcode_product_hopf
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (Z:Submodule K (I→K)) (hZ:Z≤T.secondZ eta) (hZ0:Z≠⊥) :
    Module.finrank K Z+2≤Module.finrank K (productSpan (T.maskSpace eta) Z) := by
  let M:=T.maskSpace eta
  have hm:Module.finrank K M=3:=(h.finrank_maskSpace eta heta).trans (by simp)
  have hM:M≠⊥:=by intro he;rw [he,finrank_bot] at hm;omega
  have hzero:∀ a∈M,∀ b∈Z,a≠0→b≠0→a*b≠0:=by
    intro a ha b hb ha0 hb0 he
    obtain ⟨u,rfl⟩:=ha
    obtain ⟨B,hB',rfl⟩:=Submodule.mem_map.mp (conductor_le_of_one h1 (hZ hb))
    have hu:u≠0:=by intro hu;apply ha0;rw [hu,map_zero]
    have hz:=hnz u hu B (fun i=>congrFun he i)
    apply hb0
    rw [hz,map_zero]
  have hh:=productSpan_finrank_hopf M Z hM hZ0 hzero
  change Module.finrank K Z+2≤Module.finrank K (productSpan M Z)
  omega

#print axioms MatrixTape.BrentExact.secondSubcode_product_hopf
end M3Foundation
