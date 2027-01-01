import NativeStationaryWord
import StationaryPencilNormal
import NativeD0PairConic
/-! Unique rank-one ray in a partial row pencil when the full first
conductor is the actual stationary word. The 3+2>4 intersection
is along the literal selected row direction, not an arbitrary pair. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem rankone_column_space_ge_two
    (L:Submodule K (RowVector K×RowVector K)) (u v:RowVector K) (w:L) (hw:w≠0)
    (hp:RankOneRowPair w.val) :
    ∃ B:Submodule K (Fin 3→L), B≤(rowRecip L u v).ker ∧ 2≤Module.finrank K B ∧ B≤(pairAlongColumn L w).range := by
  rcases hp with hp|⟨c,hc⟩
  · let D:=(dotFunctional u).ker
    let B:=D.map (pairAlongColumn L w)
    have he:Module.finrank K D=Module.finrank K B:=(Submodule.equivMapOfInjective _ (pairAlongColumn_injective L w hw) _).finrank_eq
    refine ⟨B,?_,by rw [←he];exact dotFunctional_kernel_ge_two u,?_⟩
    · rintro x ⟨a,ha,rfl⟩
      change rowRecip L u v (pairAlongColumn L w a)=0
      funext s
      change (∑ p,(v p*(a p*w.val.1 s)-u p*(a p*w.val.2 s)))=0
      have hd:dotProduct u a=0:=ha
      rw [hp]
      simp only [Pi.zero_apply,mul_zero,zero_mul,zero_sub,←mul_assoc,Finset.sum_neg_distrib,←Finset.sum_mul]
      change -(dotProduct u a*w.val.2 s)=0
      rw [hd,zero_mul,neg_zero]
    · rintro x ⟨a,ha,rfl⟩;exact ⟨a,rfl⟩
  · let D:=(dotFunctional (v-c•u)).ker
    let B:=D.map (pairAlongColumn L w)
    have he:Module.finrank K D=Module.finrank K B:=(Submodule.equivMapOfInjective _ (pairAlongColumn_injective L w hw) _).finrank_eq
    refine ⟨B,?_,by rw [←he];exact dotFunctional_kernel_ge_two _,?_⟩
    · rintro x ⟨a,ha,rfl⟩
      change rowRecip L u v (pairAlongColumn L w a)=0
      funext s
      change (∑ p,(v p*(a p*w.val.1 s)-u p*(a p*w.val.2 s)))=0
      have hd:dotProduct (v-c•u) a=0:=ha
      rw [hc]
      calc
        _ = ∑ p,((v p-c*u p)*a p)*w.val.1 s := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [Pi.smul_apply,smul_eq_mul] <;> ring
        _=0:=by rw [←Finset.sum_mul];change dotProduct (v-c•u) a*w.val.1 s=0;rw [hd,zero_mul]
    · rintro x ⟨a,ha,rfl⟩;exact ⟨a,rfl⟩

namespace StationaryWordData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem partial_unique_rankone (S:StationaryWordData T eta) (h:T.BrentExact) (u v:RowVector K)
    (hm:∀ i,T.maskLin eta u i≠0) (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (heta:eta≠0)
    (h0:∃ a:RowVector K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:RowVector K,dotProduct v a=0∧dotProduct u a=1)
    (hL:Module.finrank K (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))=2)
    (hE:3≤Module.finrank K (h.nativePairRep eta u v).range)
    (hs:2≤Module.finrank K (rowPairAggregate (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)))) :
    ∀ w∈rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v),RankOneRowPair w→w∈K∙(S.s,(dotProduct v S.a/dotProduct u S.a)•S.s) := by
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  let E:=(h.nativePairRep eta u v).range
  change Module.finrank K L=2 at hL
  change 3≤Module.finrank K E at hE
  change 2≤Module.finrank K (rowPairAggregate L) at hs
  intro w hw hp
  by_cases hw0:w=0
  · rw [hw0];exact Submodule.zero_mem _
  let W:L:=⟨w,hw⟩
  have hW:W≠0:=fun he=>hw0 (congrArg Subtype.val he)
  obtain ⟨B,hBR,hB,hBline⟩:=rankone_column_space_ge_two L u v W hW hp
  have hER:E≤(rowRecip L u v).ker:=h.nativePairRep_range_le eta u v heta
  have hd:=rowRecip_kernel_rank L u v h0 h1
  rw [hL] at hd
  have hcut:Module.finrank K (rowRecip L u v).ker<Module.finrank K E+Module.finrank K B:=by omega
  obtain ⟨x,hx,hxB,hx0⟩:=nonzero_intersection_of_rank_sum E B _ hER hBR hcut
  obtain ⟨a,ha⟩:=hBline hxB
  have ha0:a≠0:=by intro he;rw [he,map_zero] at ha;exact hx0 ha.symm
  obtain ⟨p,hp0⟩:=M3Pointcap.exists_nonzero_coord ha0
  have hxprop:(∀ p,(x p).val.1=0)∨∃ c:K,∀ p,(x p).val.2=c•(x p).val.1:=by
    rw [←ha]
    rcases hp with hP|⟨c,hc⟩
    · exact Or.inl (fun j=>by change a j•w.1=0;rw [hP,smul_zero])
    · refine Or.inr ⟨c,fun j=>?_⟩
      change a j•w.2=c•(a j•w.1)
      rw [hc,smul_smul,smul_smul,mul_comm]
  obtain ⟨lam,hlam⟩:=Submodule.mem_span_singleton.mp (S.proportional_native_pair_mem_station_line h u v hm hg x hx hxprop)
  have hEq: a p•w=lam•((dotProduct u S.a*S.a p)•(S.s,(dotProduct v S.a/dotProduct u S.a)•S.s)):=by
    have hh:=congrArg (fun y:Fin 3→L=>(y p).val) (hlam.trans ha.symm)
    change lam•(h.nativePairRep eta u v (S.pairWord u v) p).val=a p•w at hh
    rw [S.station_pair_prop h u v hm] at hh
    exact hh.symm
  refine Submodule.mem_span_singleton.mpr ⟨(a p)⁻¹*(lam*(dotProduct u S.a*S.a p)),?_⟩
  rw [←smul_smul,←smul_smul,←hEq,smul_smul,inv_mul_cancel₀ hp0,one_smul]

theorem partial_aggregate_not_three (S:StationaryWordData T eta) (h:T.BrentExact) (u v a:RowVector K)
    (hm:∀ i,T.maskLin eta u i≠0) (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (heta:eta≠0) (ha:a≠0) (hua:dotProduct u a=0) (hva:dotProduct v a=0)
    (h0:∃ a:RowVector K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:RowVector K,dotProduct v a=0∧dotProduct u a=1)
    (hL:Module.finrank K (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))=2)
    (hE:3≤Module.finrank K (h.nativePairRep eta u v).range) :
    Module.finrank K (rowPairAggregate (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)))≠3 := by
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  let E:=(h.nativePairRep eta u v).range
  change Module.finrank K L=2 at hL
  change 3≤Module.finrank K E at hE
  intro hs
  change Module.finrank K (rowPairAggregate L)=3 at hs
  have hER:E≤(rowRecip L u v).ker:=h.nativePairRep_range_le eta u v heta
  have hd:=rowRecip_kernel_rank L u v h0 h1
  change Module.finrank K (rowRecip L u v).ker+Module.finrank K (rowPairAggregate L)=3*Module.finrank K L at hd
  rw [hL,hs] at hd
  have hRR:Module.finrank K (rowRecip L u v).ker≤Module.finrank K E:=by omega
  have hEq:E=(rowRecip L u v).ker:=Submodule.eq_of_le_of_finrank_le hER hRR
  let c:=dotProduct v S.a/dotProduct u S.a
  let w:L:=⟨(S.s,c•S.s),S.station_row_pair_mem h u v hm⟩
  let x:=pairAlongColumn L w a
  have hx:x∈E:=by rw [hEq];exact pairAlongColumn_mem_recip_of_ann L w u v a hua hva
  have hxprop:(∀ p,(x p).val.1=0)∨∃ c:K,∀ p,(x p).val.2=c•(x p).val.1 :=
    Or.inr ⟨c,fun p=>by change a p•(c•S.s)=c•(a p•S.s);rw [smul_smul,smul_smul,mul_comm]⟩
  obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp (S.proportional_native_pair_mem_station_line h u v hm hg x hx hxprop)
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord S.hs
  have he:a=(l*dotProduct u S.a)•S.a:=by
    funext p
    have hh:=congrArg (fun y:Fin 3→L=>(y p).val.1 j) hl
    have hh' := congrArg (fun r:RowVector K×RowVector K=>r.1 j) (S.station_pair_prop h u v hm p)
    change l*((h.nativePairRep eta u v (S.pairWord u v) p).val.1 j)=a p*S.s j at hh
    change (h.nativePairRep eta u v (S.pairWord u v) p).val.1 j=(dotProduct u S.a*S.a p)*S.s j at hh'
    rw [hh'] at hh
    change a p=(l*dotProduct u S.a)*S.a p
    exact mul_right_cancel₀ hj (by linear_combination -hh)
  have hh:=congrArg (dotProduct u) he
  rw [hua,dotProduct_smul,smul_eq_mul] at hh
  have hl0:l=0:=(mul_eq_zero.mp hh.symm).resolve_right (S.mask_scalar_nonzero h u hm) |> fun e=>(mul_eq_zero.mp e).resolve_right (S.mask_scalar_nonzero h u hm)
  rw [hl0,zero_mul,zero_smul] at he
  exact ha he

#print axioms StationaryWordData.partial_unique_rankone
#print axioms StationaryWordData.partial_aggregate_not_three
end StationaryWordData
end M3Foundation
