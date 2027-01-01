import StationaryPairTwoTerminal
import NativeRowRankThree
/-! Aggregate dimension one of the partial row pencil would force a
stationary response row to vanish for every input, so the second
product is confined to a 2×2 literal matrix bank. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
namespace StationaryWordData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem station_response_nonzero (S:StationaryWordData T eta) (h:T.BrentExact) (heta:eta≠0)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))) :
    ∃ u:RowVector K, h.secondRowMap eta u S.s≠0 := by
  by_contra! hbad
  let H:=laneAnnihilator (K∙S.s)
  let L:=laneAnnihilator (K∙eta)
  have hH:Module.finrank K H=2:=by
    have hh:=laneAnnihilator_finrank (K∙S.s)
    rw [finrank_span_singleton S.hs,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hL:Module.finrank K L=2:=by
    have hh:=laneAnnihilator_finrank (K∙eta)
    rw [finrank_span_singleton heta,Fintype.card_fin] at hh
    change Module.finrank K L+1=3 at hh
    omega
  have hle:h.secondMatrixSpace eta≤doubleBank H L := by
    apply Submodule.span_le.mpr
    rintro M ⟨⟨u,z⟩,rfl⟩
    constructor
    · intro p
      change dotLin (fun s=>(h.secondRep eta u z).val s p)∈(K∙S.s).dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
      rw [←hc,map_smul]
      have he:=congrFun (LinearMap.congr_fun (hbad u) z) p
      change Matrix.vecMul S.s (h.secondRep eta u z).val p=0 at he
      change c*dotProduct (fun s=>(h.secondRep eta u z).val s p) S.s=0
      rw [dotProduct_comm]
      change c*Matrix.vecMul S.s (h.secondRep eta u z).val p=0
      rw [he,mul_zero]
    · intro s
      change dotLin (fun p=>(h.secondRep eta u z).val s p)∈(K∙eta).dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
      rw [←hc,map_smul]
      have he:=congrFun (h.secondRep_zero eta u z) s
      change c*dotProduct (fun p=>(h.secondRep eta u z).val s p) eta=0
      rw [show dotProduct (fun p=>(h.secondRep eta u z).val s p) eta=0 from he,mul_zero]
  have hd:=Submodule.finrank_mono hle
  rw [h.finrank_secondMatrixSpace,doubleBank_finrank_two_left H L hH,hL] at hd
  omega

theorem station_response_row_nonzero_at_full_mask (S:StationaryWordData T eta) (h:T.BrentExact)
    (heta:eta≠0) (u:RowVector K) (hm:∀ i,T.maskLin eta u i≠0)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))) :
    h.secondRowMap eta u S.s≠0 := by
  intro hzero
  obtain ⟨v,hv⟩:=S.station_response_nonzero h heta hq
  apply hv
  ext z p
  have he:=h.partial_pair_compatibility eta u v S.word z.val (dotProduct u S.a•S.test) (dotProduct v S.a•S.test)
    (h.secondRep eta u z).val (h.secondRep eta v z).val
    (fun i=>by change T.gammaLin (dotProduct u S.a•S.test) i=T.maskLin eta u i*S.word i;rw [map_smul];exact (S.station u i).symm)
    (fun i=>by change T.gammaLin (dotProduct v S.a•S.test) i=T.maskLin eta v i*S.word i;rw [map_smul];exact (S.station v i).symm)
    (fun i=>congrFun (h.beta_secondRep eta u z) i)
    (fun i=>congrFun (h.beta_secondRep eta v z) i)
  obtain ⟨q,hq0⟩:=M3Pointcap.exists_nonzero_coord S.ha
  have he0:=LinearMap.congr_fun hzero z
  change Matrix.vecMul S.s (h.secondRep eta u z).val=0 at he0
  change (dotProduct u S.a•Matrix.vecMulVec S.a S.s)*(h.secondRep eta v z).val=
    (dotProduct v S.a•Matrix.vecMulVec S.a S.s)*(h.secondRep eta u z).val at he
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,he0,Matrix.vecMulVec_zero,smul_zero] at he
  have hx:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M q p) he
  change dotProduct u S.a*(S.a q*Matrix.vecMul S.s (h.secondRep eta v z).val p)=0 at hx
  change Matrix.vecMul S.s (h.secondRep eta v z).val p=0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (S.mask_scalar_nonzero h u hm))).resolve_left hq0

theorem partial_aggregate_not_one (S:StationaryWordData T eta) (h:T.BrentExact) (heta:eta≠0)
    (u v:RowVector K) (hm:∀ i,T.maskLin eta u i≠0)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta)))
    (hL:Module.finrank K (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))=2) :
    Module.finrank K (rowPairAggregate (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)))≠1 := by
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  change Module.finrank K L=2 at hL
  intro hs
  change Module.finrank K (rowPairAggregate L)=1 at hs
  have hw:=S.station_row_pair_mem h u v hm
  have hS0:S.s∈rowPairAggregate L:=rowPair_first_mem L _ hw
  have he:K∙S.s=rowPairAggregate L:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hS0) (by rw [finrank_span_singleton S.hs,hs])
  let B:Submodule K (RowVector K×RowVector K):=(K∙S.s).prod (K∙S.s)
  have hLB:L≤B:=by
    intro w hw
    exact ⟨he.symm ▸ rowPair_first_mem L w hw,he.symm ▸ rowPair_second_mem L w hw⟩
  have hd:Module.finrank K B=2:=by
    rw [(Submodule.prodEquiv (K∙S.s) (K∙S.s)).finrank_eq,Module.finrank_prod,finrank_span_singleton S.hs]
  have hEq:L=B:=Submodule.eq_of_le_of_finrank_le hLB (by rw [hd,hL])
  have htest:((0:RowVector K),S.s)∈L:=by rw [hEq];exact ⟨Submodule.zero_mem _,Submodule.mem_span_singleton_self _⟩
  change h.secondRowMap eta v 0-h.secondRowMap eta u S.s=0 at htest
  rw [map_zero,zero_sub,neg_eq_zero] at htest
  exact S.station_response_row_nonzero_at_full_mask h heta u hm hq htest

#print axioms StationaryWordData.station_response_nonzero
#print axioms StationaryWordData.partial_aggregate_not_one
end StationaryWordData
end M3Foundation
