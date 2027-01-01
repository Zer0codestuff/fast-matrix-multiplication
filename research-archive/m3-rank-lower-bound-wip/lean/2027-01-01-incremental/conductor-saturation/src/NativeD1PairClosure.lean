import StationaryPairOneTerminal
/-! Native stationary d=1 partial conductor cannot have a four-
dimensional two-row-image sum, q>=5. Each possible aggregate
dimension is excluded by an elementary stationary pencil argument. -/
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
namespace StationaryWordData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem native_partial_no_four_d1 (S:StationaryWordData T eta) (h:T.BrentExact) (hI:Fintype.card I=21)
    (heta:eta≠0) (u v a:RowVector K) (ha:a≠0) (hua:dotProduct u a=0) (hva:dotProduct v a=0)
    (hm:∀ i,T.maskLin eta u i≠0) (hn:∀ i,T.maskLin eta v i≠0)
    (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (h0:∃ x:RowVector K,dotProduct v x=1∧dotProduct u x=0)
    (h1:∃ x:RowVector K,dotProduct v x=0∧dotProduct u x=1)
    (hq:5≤Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))) :
    Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range:
      Submodule K (T.secondZ eta→ₗ[K]RowVector K))≤3 := by
  let A0:=h.secondRowMap eta u
  let A1:=h.secondRowMap eta v
  let L:=rowPairKernel A0 A1
  let E:=(h.nativePairRep eta u v).range
  obtain ⟨hp,hE⟩:=h.native_partial_pair_budget hI eta u v heta hm hn h0 h1
  change Module.finrank K (A0.range⊔A1.range:Submodule K _)≤4 at hp
  change 3≤Module.finrank K E at hE
  by_contra! hbad
  change 3<Module.finrank K (A0.range⊔A1.range:Submodule K _) at hbad
  have hd:=rowPair_kernel_rank A0 A1
  change Module.finrank K (A0.range⊔A1.range:Submodule K _)+Module.finrank K L=6 at hd
  have hL:Module.finrank K L=2:=by omega
  have hS:=Submodule.finrank_le (rowPairAggregate L)
  have hV:Module.finrank K (RowVector K)=3:=by simp [Module.finrank_fintype_fun_eq_card]
  rw [hV] at hS
  have hS0:rowPairAggregate L≠⊥:=rowPairAggregate_nonzero L (fun hz=>by rw [hz,finrank_bot] at hL;omega)
  have hpos:0<Module.finrank K (rowPairAggregate L):=by by_contra! hn;exact hS0 (Submodule.finrank_eq_zero.mp (by omega))
  have hnot1:=S.partial_aggregate_not_one h heta u v hm hq hL
  have hnot2:=S.partial_aggregate_not_two h u v hm hg heta h0 h1 hL hE
  have hnot3:=S.partial_aggregate_not_three h u v a hm hg heta ha hua hva h0 h1 hL hE
  change Module.finrank K (rowPairAggregate L)≠1 at hnot1
  change Module.finrank K (rowPairAggregate L)≠2 at hnot2
  change Module.finrank K (rowPairAggregate L)≠3 at hnot3
  omega

#print axioms StationaryWordData.native_partial_no_four_d1
end StationaryWordData
end M3Foundation
