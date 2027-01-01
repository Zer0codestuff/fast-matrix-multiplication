import SecondBlockBasis
/-! A rank-five t=2 second product supplies a nonzero relation of rank
exactly two: two independent physical input rows and the chosen basis
of second words. -/
namespace M3Foundation
open M3Conductor Module
variable {K I : Type*} [Field K] [Fintype I]

theorem MatrixTape.BrentExact.secondCode_mul_ne_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (u:Fin 3→K) (hu:u≠0) (z:T.secondZ eta) (hz:z≠0) :
    T.maskLin eta u*z.val≠0 := by
  intro he
  have hB := h.beta_secondRep eta u z
  rw [he,← map_zero T.betaLin] at hB
  have hz' : z.val≠0 := fun h0=>hz (Subtype.ext h0)
  exact h.secondRep_nonzero eta h1 hnz u hu z hz' (h.betaLin_injective hB)

theorem MatrixTape.BrentExact.second_rank_five_relation
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z0 z1:T.secondZ eta)
    (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (hZi:∀ a b:K,(a≠0∨b≠0)→a•z0+b•z1≠0)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=5) :
    ∃ u v:Fin 3→K, u≠0 ∧ v∉K∙u ∧ T.maskLin eta u*z0.val+T.maskLin eta v*z1.val=0 := by
  classical
  let f:=h.secondWordPairMatrix eta z0 z1
  have hd:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K (h.secondWordPairMatrix eta z0 z1).range+Module.finrank K f.ker=
    Module.finrank K ((Fin 3→K)×(Fin 3→K)) at hd
  rw [h.secondWordPairMatrix_range eta z0 z1 hZ,h.finrank_secondMatrixSpace,hq] at hd
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hk:f.ker≠⊥ := by intro hz; rw [hz,finrank_bot] at hd;omega
  obtain ⟨⟨u,v⟩,huv,huv0⟩:=(Submodule.ne_bot_iff _).mp hk
  change (h.secondRep eta u z0).val+(h.secondRep eta v z1).val=0 at huv
  have hrel:=congrArg T.betaLin huv
  rw [map_add,h.beta_secondRep,h.beta_secondRep,map_zero] at hrel
  have hz1:z1≠0 := by simpa using hZi 0 1 (Or.inr one_ne_zero)
  have hu:u≠0 := by
    intro hu
    have hv:v≠0:=by intro hv;exact huv0 (Prod.ext hu hv)
    apply h.secondCode_mul_ne_zero eta h1 hnz v hv z1 hz1
    simpa [hu] using hrel
  refine ⟨u,v,hu,?_,hrel⟩
  intro hv
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hv
  have hz:z0+c•z1≠0 := by simpa using hZi 1 c (Or.inl one_ne_zero)
  apply h.secondCode_mul_ne_zero eta h1 hnz u hu (z0+c•z1) hz
  rw [← hc,map_smul] at hrel
  change T.maskLin eta u*(z0.val+c•z1.val)=0
  rw [mul_add]
  convert hrel using 1
  funext i
  simp [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

#print axioms MatrixTape.BrentExact.second_rank_five_relation
end M3Foundation
