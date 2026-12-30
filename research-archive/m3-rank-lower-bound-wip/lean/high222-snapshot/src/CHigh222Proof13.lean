import CHigh222Proof11
import FullPointFiveCapacity
import AtomGraph

/-! Canonical source body: HighMatchedPoint -/

/-! A nonzero shared pointline forces the two independent five-label
partitions to coincide. Each matched literal bank then contains the
same five-dimensional sum of the two native pointbanks. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem point_row_sum_lower_five (a r:(Fin 3 → K)) (ha:a≠0) (hr:r≠0):
    5≤Module.finrank K (pointBank (Q:=Fin 3) a⊔rowOnlyBank (P:=Fin 3) (K∙r):Submodule K (Matrix (Fin 3) (Fin 3) K)):=by
  let P:=pointBank (Q:=Fin 3) a
  let R:=rowOnlyBank (P:=Fin 3) (K∙r)
  have he:P⊓R≤K∙Matrix.vecMulVec a r:=by
    intro M hM
    exact in_two_pointBanks a r ha M hM.1 hM.2
  have hnon:Matrix.vecMulVec a r≠0:=by
    intro hz
    obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
    exact mul_ne_zero hi hj (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hz i) j)
  have hI:=Submodule.finrank_mono he
  rw [finrank_span_singleton hnon] at hI
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq P R
  have hP:Module.finrank K P=3:=by
    change Module.finrank K (pointBank (Q:=Fin 3) a)=3
    rw [pointBank_finrank a ha,Fintype.card_fin]
  have hR:Module.finrank K R=3:=by
    change Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙r))=3
    rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  change 5≤Module.finrank K (P⊔R:Submodule K (Matrix (Fin 3) (Fin 3) K))
  omega

theorem matched_point_saturation_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact) (hI:Fintype.card I≤21)
    (r a:(Fin 3 → K)) (hr:r≠0) (ha:a≠0)
    (G H:Fin 2 → Finset I) (he:G 0∪G 1=H 0∪H 1)
    (hG5:∀g,(G g).card=5) (hH5:∀h,(H h).card=5)
    (hGdis:Disjoint (G 0) (G 1)) (hHdis:Disjoint (H 0) (H 1))
    (hGdim:∀g,Module.finrank K (labelSpan (K:=K) T.U (G g))=5)
    (hGli:∀g,LinearIndependent K (fun i:{i // i∈G g}=>T.U i))
    (hHli:∀h,LinearIndependent K (fun i:{i // i∈H h}=>T.U i))
    (hGrow:∀g,rowOnlyBank (P:=Fin 3) (K∙r)≤labelSpan (K:=K) T.U (G g))
    (hHcol:∀h,pointBank (Q:=Fin 3) a≤labelSpan (K:=K) T.U (H h))
    (v w:Fin 2→(Fin 3 → K)) (hv:∀g,v g≠0) (hw:∀h,w h≠0)
    (hvd:∀g h:Fin 2,g≠h → v g∉K∙(v h)) (hwd:∀g h:Fin 2,g≠h → w g∉K∙(w h))
    (hV:∀g i,i∈G g → leftApply r (T.V i)≠0∧leftApply r (T.V i)∈K∙(v g))
    (hW:∀h i,i∈H h→(T.W i).mulVec a≠0∧(T.W i).mulVec a∈K∙(w h))
    (hKnown:∀i,i∉G 0∪G 1 → leftApply r (T.V i)=0∨(T.W i).mulVec a=0∨T.U i∈K∙Matrix.vecMulVec a r):False:=by
  classical
  let M₀:=Matrix.vecMulVec a r
  have hn:M₀≠0:=by
    intro hz
    obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
    exact mul_ne_zero hi hj (by simpa [M₀,Matrix.vecMulVec_apply] using congrFun (congrFun hz i) j)
  have hex (g h:Fin 2):∃c:I → K,(∀i∈cell G H g h,c i≠0)∧∑ i∈cell G H g h,c i • T.U i∈K∙M₀:=by
    apply isolated_sandwich_cell G H he (fun i=>leftApply r (T.V i)) (fun i=>(T.W i).mulVec a) v w T.U (K∙M₀)
      hv hw hvd hwd hV hW
    · intro x y;exact native_point_sandwich_U hT r a x y
    · intro i hi x y
      rcases hKnown i hi with hz|hz|hz
      · simp [hz]
      · simp [hz]
      · exact Submodule.smul_mem _ _ hz
  choose c hc hm using hex
  have hnoG (g:Fin 2):¬((cell G H g 0).Nonempty∧(cell G H g 1).Nonempty):=
    group_cannot_meet_two T.U G H hHdis g (hGli g) M₀ hn (c g) (hc g) (hm g)
  have hnoH (h:Fin 2):¬((cell H G h 0).Nonempty∧(cell H G h 1).Nonempty):=by
    apply group_cannot_meet_two T.U H G hGdis h (hHli h) M₀ hn (fun g=>c g h)
    · intro g i hi;exact hc g h i (by simpa [cell,Finset.inter_comm] using hi)
    · intro g; simpa only [cell,Finset.inter_comm] using hm g h
  have hGn:∀g,(G g).Nonempty:=fun g=>Finset.card_pos.mp (by rw [hG5 g];decide)
  have hmatch:=partition_groups_match G H he hGn hnoG hnoH
  let M:Submodule K (Matrix (Fin 3) (Fin 3) K):=pointBank (Q:=Fin 3) a⊔rowOnlyBank (P:=Fin 3) (K∙r)
  have hM5:5≤Module.finrank K M:=point_row_sum_lower_five a r ha hr
  have hEq:∀g,M=labelSpan (K:=K) T.U (G g):=by
    intro g
    obtain ⟨h,hh⟩:=hmatch g
    have hl:M≤labelSpan (K:=K) T.U (G g):=sup_le (by rw [hh];exact hHcol h) (hGrow g)
    apply Submodule.eq_of_le_of_finrank_le hl
    rw [hGdim g];exact hM5
  let L:=G 0∪G 1
  have hL:L.card=10:=by rw [show L=G 0∪G 1 from rfl,Finset.card_union_of_disjoint hGdis,hG5 0,hG5 1]
  have hMle:Module.finrank K M≤5:=by rw [hEq 0,hGdim 0]
  have hlabels:∀i∈L,T.U i∈M:=by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [hEq 0];exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    · rw [hEq 1];exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hcap:=exact_fullrow_five_capacity hT.rotate.rotate hI r hr M le_sup_right hMle L hlabels
  omega

#print axioms point_row_sum_lower_five
#print axioms matched_point_saturation_impossible
end M3High222
