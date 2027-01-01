import RegularQ5CommonLeftConnector
import GenericPairProjection
import LiteralLineCapacity
/-! Inactive retained labels of a q5 two-word chart have proportional
literal V factors. The exact physical response bank is a hyperplane
of the full eta-annihilating six-space, and the original source's
generic wedge pair condition transports through every outer gauge. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.beta_nonzero_on_eta_kernel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (heta:eta≠0) (hgen:InactiveColumnGeneric T.V eta) (i:I) (hV:T.V i≠0):
    ∃ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0∧T.beta B i≠0:=by
  by_contra! hle
  have hrow (f:Fin 3→K) (hf:dotProduct f eta=0) : Matrix.vecMul f (T.V i)=0 := by
    funext j
    let B:=Matrix.vecMulVec (unitVec j) f
    have hB:B.mulVec eta=0:=by simp [B,Matrix.vecMulVec_mulVec,hf]
    have hh:=hle B hB
    change tracePairLin B (T.V i)=0 at hh
    change Matrix.trace (B*T.V i)=0 at hh
    rw [Matrix.trace_mul_comm] at hh
    change tracePairLin (T.V i) (Matrix.vecMulVec (unitVec j) f)=0 at hh
    rw [tracePairLin_outer] at hh
    simpa [unitVec,dotProduct_single_one] using hh
  have hf:=hrow c.f c.hfeta
  have hg:=hrow c.g c.hgeta
  apply generic_source_column_not_literal_point T.V eta heta hgen i hV
  intro j
  rw [←c.project_ker heta]
  apply LinearMap.mem_ker.mpr
  funext k
  fin_cases k
  · exact congrFun hf j
  · exact congrFun hg j

def BetaLiteralPairOnEta (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ i j, T.V j≠0→∀ c:K,
    (∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→T.beta B i=c*T.beta B j)→T.V i∈K∙T.V j

theorem betaLiteralPair_on_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hgen:MatrixPairProjectionGeneric T.V eta) (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hR:R*Ri=1):
    BetaLiteralPairOnEta (T.gaugePS L Li R Ri) eta:=by
  intro i j hj c he
  have hj0:T.V j≠0:=by intro hz;apply hj;change T.V j*R=0;rw [hz,Matrix.zero_mul]
  have hbeta:∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→T.beta B i=c*T.beta B j:=by
    intro B hB
    have hB':(Ri*B).mulVec eta=0:=by rw [←Matrix.mulVec_mulVec,hB,Matrix.mulVec_zero]
    have hh:=he (Ri*B) hB'
    rwa [T.gaugePS_beta,T.gaugePS_beta,←Matrix.mul_assoc,hR,Matrix.one_mul] at hh
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (T.beta_restriction_proportional_literal eta hgen i j hj0 c hbeta)
  exact Submodule.mem_span_singleton.mpr ⟨t,by change t•(T.V j*R)=T.V i*R;rw [←Matrix.smul_mul,ht]⟩

theorem response_hyperplane_inactive_literal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) (heta:eta≠0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:Module.finrank K E=5)
    (hEta:E≤(rightApply (S:=Fin 3) eta).ker) (hgen:BetaLiteralPairOnEta T eta)
    (Z:Finset I) (j:I) (hj:j∈Z) (hV:T.V j≠0)
    (hB:∃ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0∧T.beta B j≠0)
    (hz:∀ B∈E,∀ i∈Z,T.beta B i=0):
    ∀ i∈Z,T.V i∈K∙T.V j:=by
  obtain ⟨B0,hB0,hj0⟩:=hB
  let H:=(rightApply (S:=Fin 3) eta).ker
  let F:=((LinearMap.proj j).comp T.betaLin).domRestrict H
  have hFn:F.range≠⊥:=by
    intro he
    have hh:F ⟨B0,hB0⟩∈F.range:=⟨_,rfl⟩
    rw [he,Submodule.mem_bot] at hh
    exact hj0 hh
  have hFdim:Module.finrank K F.range=1:=by
    have hd:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
    have hp:0<Module.finrank K F.range:=Nat.pos_of_ne_zero (fun he=>hFn (Submodule.finrank_eq_zero.mp he))
    omega
  let E':=E.comap H.subtype
  have hE':Module.finrank K E'=5:=by
    let e:E'≃ₗ[K]E:={
      toFun :=fun B=>⟨B.val.val,B.property⟩
      invFun :=fun B=>⟨⟨B.val,hEta B.property⟩,B.property⟩
      left_inv :=fun _=>rfl
      right_inv :=fun _=>rfl
      map_add' :=fun _ _=>rfl
      map_smul' :=fun _ _=>rfl}
    rw [e.finrank_eq,hE]
  have hle:E'≤F.ker:=fun B hB=>hz B.val hB j hj
  have hK:=F.finrank_range_add_finrank_ker
  change Module.finrank K F.range+Module.finrank K F.ker=Module.finrank K ((rightApply (S:=Fin 3) eta).ker) at hK
  rw [rightApply_kernel_finrank_six h eta heta,hFdim] at hK
  have hEq:E'=F.ker:=Submodule.eq_of_le_of_finrank_le hle (by rw [hE'];omega)
  intro i hi
  apply hgen i j hV (T.beta B0 i/T.beta B0 j)
  intro B hB
  let t:=T.beta B j/T.beta B0 j
  let X:=B-t•B0
  have hX:X∈H:=by change (B-t•B0).mulVec eta=0;rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hB,hB0,smul_zero,sub_zero]
  have hX0:F ⟨X,hX⟩=0:=by
    change T.betaLin (B-t•B0) j=0
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,MatrixTape.betaLin_apply,MatrixTape.betaLin_apply,smul_eq_mul]
    dsimp [t];rw [div_mul_cancel₀ _ hj0,sub_self]
  have hX':(⟨X,hX⟩:H)∈E':=hEq.symm ▸ (show (⟨X,hX⟩:H)∈F.ker from hX0)
  have he:=hz X hX' i hi
  change T.betaLin (B-t•B0) i=0 at he
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,MatrixTape.betaLin_apply,MatrixTape.betaLin_apply,smul_eq_mul] at he
  rw [sub_eq_zero.mp he]
  dsimp [t]
  ring

theorem RegularResponseRows.q5_inactive_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (heta:eta≠0) (hi:Fintype.card I≤21) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G) (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hV:∀ i,T.V i≠0)
    (Z:Finset I) (hZ:Z⊆G) (hz:∀ i:Z,partialWordVector T eta G wf wg ⟨i.val,hZ i.property⟩=0):
    Z.card≤2∧∀ j∈Z,∀ i∈Z,T.V i∈K∙T.V j:=by
  let E:=partialResponseSpace T eta G hB
  have hE:Module.finrank K E=5:=by rw [show E=partialResponseSpace T eta G hB from rfl,partialResponseSpace_finrank,hq]
  have hProp:∀ j∈Z,∀ i∈Z,T.V i∈K∙T.V j:=by
    intro j hj
    apply response_hyperplane_inactive_literal h eta heta E hE (partialResponseSpace_input_zero T eta G hB) hpair Z j hj (hV j)
      (c.beta_nonzero_on_eta_kernel heta hgen j (hV j))
    intro B hBE i hi
    exact inactive_beta_zero_on_partial_space T eta G hB wf wg hframe ⟨i,hZ hi⟩ (hz ⟨i,hi⟩) B hBE
  refine ⟨?_,hProp⟩
  by_cases hn:Z.Nonempty
  · obtain ⟨j,hj⟩:=hn
    have hle:labelSpan (K:=K) T.V Z≤K∙T.V j:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hProp j hj i.val i.property
    apply literalLineCapacity_V h hi Z
    exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton (hV j)])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn];simp

#print axioms RegularResponseRows.q5_inactive_capacity
#print axioms betaLiteralPair_on_gauge
end M3Atoms
