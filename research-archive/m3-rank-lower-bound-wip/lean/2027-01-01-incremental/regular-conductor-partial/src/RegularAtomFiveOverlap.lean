import RegularI4AlphaInjective
import CommonRowReciprocal
/-! A support-five rank-one native slice cannot meet an actual
support-three atom twice unless its physical test is proportional.
The old independent pointbank and the new native pointbank saturate
one held bank, forcing the other into a pointbank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem support_five_old_atom_overlap_col_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (a s b r:Fin 3→K) (ha:a≠0) (hs:s≠0) (hb:b≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (h5:(activeSlice T (Matrix.vecMulVec b r)).card=5)
    (hMeet:2≤(activeSlice T (Matrix.vecMulVec a s)∩activeSlice T (Matrix.vecMulVec b r)).card)
    (hne:K∙a≠K∙b):False:=by
  let J:=activeSlice T (Matrix.vecMulVec a s)
  let G:=activeSlice T (Matrix.vecMulVec b r)
  let L:=J∩G
  have hJ:activeU T J=pointBank a:=rankOne_support3_bank h a s ha hs (by simp) h3
  have hJrank:Module.finrank K (activeU T J)=3:=by rw [hJ,pointBank_finrank a ha,Fintype.card_fin]
  have hLoss:=labelSpan_rank_loss (K:=K) T.U J L Finset.inter_subset_left
  change Module.finrank K (activeU T J)≤Module.finrank K (activeU T L)+(J.card-L.card) at hLoss
  change 2≤L.card at hMeet
  change J.card=3 at h3
  have hLc:L.card≤J.card:=Finset.card_le_card Finset.inter_subset_left
  have hLrank:2≤Module.finrank K (activeU T L):=by omega
  have hLJ:activeU T L≤activeU T J:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T J i.val (Finset.mem_inter.mp i.property).1
  have hLG:activeU T L≤activeU T G:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T G i.val (Finset.mem_inter.mp i.property).2
  rw [hJ] at hLJ
  have hd:Disjoint (activeU T L) (pointBank (Q:=Fin 3) b):=
    (pointBank_disjoint_of_distinct (Q:=Fin 3) a b ha hb hne).mono_left hLJ
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T L) (pointBank (Q:=Fin 3) b)
  rw [hd.eq_bot,finrank_bot,add_zero,pointBank_finrank b hb,Fintype.card_fin] at hdim
  have hl:=Submodule.finrank_mono (sup_le hLG (pointBank_le_activeU h b r hr))
  have hu:5≤Module.finrank K (activeU T G):=by omega
  have hsyl:=native_slice_sylvester h (Matrix.vecMulVec b r)
  have hRank:Module.finrank K (Matrix.vecMulVec b r).mulVecLin.range=1:=by rw [outer_range_eq_point b r hr,finrank_span_singleton hb]
  rw [hRank,Fintype.card_fin,mul_one] at hsyl
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3 at hsyl
  change G.card=5 at h5
  have hv:Module.finrank K (activeU T.reverse.rotate (activeSlice T.reverse.rotate (Matrix.vecMulVec r b)))≤3:=by
    rw [activeSlice_reverse_rotate_outer,activeU_reverse_rotate_rank]
    change Module.finrank K (activeV T G)≤3
    omega
  have hV:=activeU_eq_pointBank_of_rank_le h.reverse.rotate r b hr hb (by simpa using hv)
  rw [activeSlice_reverse_rotate_outer] at hV
  have hCap:=pointCapacity_actual_fin3 h.reverse.rotate hi r hr G (fun i hI=>hV ▸ activeU_mem T.reverse.rotate G i hI)
  omega

theorem support_five_old_atom_overlap_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (a s b r:Fin 3→K) (ha:a≠0) (hs:s≠0) (hb:b≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (h5:(activeSlice T (Matrix.vecMulVec b r)).card=5)
    (hMeet:2≤(activeSlice T (Matrix.vecMulVec a s)∩activeSlice T (Matrix.vecMulVec b r)).card)
    (hne:Matrix.vecMulVec b r∉K∙Matrix.vecMulVec a s):False:=by
  by_cases hc:K∙a=K∙b
  · have hrow:K∙s≠K∙r:=by
      intro he
      apply hne
      apply in_two_pointBanks a s ha
      · intro j
        rw [hc]
        exact Submodule.mem_span_singleton.mpr ⟨r j,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
      · intro j
        rw [he]
        exact Submodule.mem_span_singleton.mpr ⟨b j,by funext p;simp [Matrix.vecMulVec_apply]⟩
    exact support_five_old_atom_overlap_col_impossible h.reverse.rotate hi s a r b hs ha hr hb
      (by rwa [activeSlice_reverse_rotate_outer]) (by rwa [activeSlice_reverse_rotate_outer])
      (by rwa [activeSlice_reverse_rotate_outer,activeSlice_reverse_rotate_outer]) hrow
  · exact support_five_old_atom_overlap_col_impossible h hi a s b r ha hs hb hr h3 h5 hMeet hc

#print axioms support_five_old_atom_overlap_col_impossible
#print axioms support_five_old_atom_overlap_impossible
end M3Atoms
