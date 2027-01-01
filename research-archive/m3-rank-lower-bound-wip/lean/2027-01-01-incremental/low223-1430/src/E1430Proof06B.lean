import E1430Proof06A
import ChartSevenClosure730


/- Exact body of ASevenRank1430.lean; imports hoisted. -/
/-! An exact-seven A plane adds one label from CoreJ. The surviving
nine CoreJ labels span seven W dimensions, and old C0 contributes an
eighth independent direction outside that plane. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem SA_plane_misses_old_A1430 (R:Raw1430 K) (i:Fin 21) (hi:i∈A0set1430):
    i∉plane730 (SA1430 R) (R.A.row 0):=by
  intro hI
  have he:(SA1430 R).gamma (Matrix.vecMulVec (R.A.col 0) (R.A.row 0)) i≠0:=by
    have hh:i∈activeSlice (SA1430 R) (Matrix.vecMulVec (R.A.col 0) (R.A.row 0)):=by
      change i∈activeSlice R.T.rotate (Matrix.vecMulVec (R.A.col 0) (R.A.row 0))
      rw [R.A.support 0];exact hi
    simpa [activeSlice] using hh
  exact he (by rw [gamma_outer_wRow,(mem_plane730 _ _ _).mp hI,zero_dotProduct])

theorem A_extra_core1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (k:Fin 21) (hk:k∈plane730 (SA1430 R) (R.A.row 0)) (hn:k∉IA6_1430):
    k∈CoreJ1430:=by
  have ha:k∉A0set1430:=fun he=>SA_plane_misses_old_A1430 R k he hk
  have he:=SA_C0_outside_plane1430 R F
  have h3:k≠3:=fun hh=>he.1 (by rw [←hh];exact (mem_plane730 _ _ _).mp hk)
  have h9:k≠9:=fun hh=>he.2 (by rw [←hh];exact (mem_plane730 _ _ _).mp hk)
  exact (by decide:∀i:Fin 21,i∉IA6_1430→i∉A0set1430→i≠3→i≠9→i∈CoreJ1430) k hn ha h3 h9

theorem B_core_ann_C0_1430 (R:Raw1430 K):
    traceLinearMap (Matrix.vecMulVec (R.C.row 0) (R.C.col 0))∈
      (activeV (SB1430 R) CoreJ1430).dualAnnihilator:=by
  apply (betaRestrict_zero_iff_ann_V (SB1430 R) CoreJ1430 _).mp
  funext i
  have hi:i.val∉C0set1430:=fun he=>
    Finset.disjoint_left.mp (by decide:Disjoint CoreJ1430 C0set1430) i.property he
  have hh:i.val∉activeSlice (SB1430 R).rotate.rotate
      (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)):=by rw [SB_B_support1430 R 0];exact hi
  change (SB1430 R).beta (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)) i.val=0
  change (SB1430 R).rotate.rotate.gamma (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)) i.val=0
  simpa [activeSlice] using hh

theorem W3_off_core1430 (R:Raw1430 K):
    (SB1430 R).V 3∉activeV (SB1430 R) CoreJ1430:=by
  intro hmem
  have hz:traceLinearMap (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)) ((SB1430 R).V 3)=0:=
    (Submodule.mem_dualAnnihilator _).mp (B_core_ann_C0_1430 R) _ hmem
  have hh:(3:Fin 21)∈activeSlice (SB1430 R).rotate.rotate
      (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)):=by rw [SB_B_support1430 R 0];decide
  have hn:(SB1430 R).beta (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)) 3≠0:=by
    change (SB1430 R).rotate.rotate.gamma (Matrix.vecMulVec (R.C.row 0) (R.C.col 0)) 3≠0
    simpa [activeSlice] using hh
  exact hn hz

theorem A_exact7_rank_contrad1430 (R:Raw1430 K) (F:HeldFrames1430 R) (FB:FramesB1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (h7:(plane730 (SA1430 R) (R.A.row 0)).card=7):False:=by
  classical
  let T:=SA1430 R
  let S:=SB1430 R
  let r:=R.A.row 0
  let I₀:=plane730 T r
  let J:=Finset.univ\I₀
  have hT:T.BrentExact:=R.exact.rotate
  have hr:r≠0:=R.A.rowNZ 0
  have hsub:IA6_1430⊆I₀:=fun i hi=>(mem_plane730 T r i).mpr (SA_IA6_plane1430 R F i hi)
  obtain ⟨k,hk,hkn,hI⟩:=finset_one_extra730 IA6_1430 I₀ hsub (by rw [h7];decide)
  have hkCore:k∈CoreJ1430:=A_extra_core1430 R F k hk hkn
  have hd7:=B_core_delete_rank1430 R FB E k hkCore
  have hJ:CoreJ1430.erase k⊆J:=by
    intro i hi
    rw [show J=Finset.univ\I₀ from rfl,hI]
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hm
    rcases Finset.mem_insert.mp hm with he|he
    · exact (Finset.mem_erase.mp hi).1 he
    · exact Finset.disjoint_left.mp (by decide:Disjoint CoreJ1430 IA6_1430) (Finset.mem_of_mem_erase hi) he
  have h3:(3:Fin 21)∈J:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi=>(SA_C0_outside_plane1430 R F).1 ((mem_plane730 T r 3).mp hi)⟩
  let H:=activeV S (CoreJ1430.erase k)
  have hoff:S.V 3∉H:=fun hm=>W3_off_core1430 R (native_activeV_mono S (Finset.erase_subset _ _) hm)
  have hle:H⊔K∙S.V 3≤activeV S J:=sup_le (native_activeV_mono S hJ)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeV_mem _ _ _ h3))
  have hdim:=Submodule.finrank_mono hle
  have hdH:Module.finrank K H=7:=hd7
  rw [Submodule.finrank_sup_span_singleton hoff,hdH] at hdim
  have hlow:8≤Module.finrank K (activeV S J):=hdim
  have he:=activeU_reverse_rotate_rank S J
  change Module.finrank K (activeV T J)=Module.finrank K (activeV S J) at he
  have habove:8≤Module.finrank K (activeV T J):=by rw [he];exact hlow
  have hS:activeSlice T (Matrix.vecMulVec (R.A.col 0) r)=A0set1430:=R.A.support 0
  have h4:=exact_plane7_exterior_rank_four hT (by simp) (by simp) (by simp) (by simp)
    (exact_plane_capacity8 hT (by simp)) (exact_point_capacity3 hT.reverse.rotate (by simp))
    (exact_fullrow_four_capacity hT (by simp)) (exact_fullrow_five_capacity hT (by simp))
    (exact_thin_row_capacity hT (by simp)) (R.A.col 0) r (R.A.colNZ 0) hr
    (by rw [hS];decide) I₀ h7
    (fun i hi=>(mem_plane730 T r i).mp hi)
    (fun i hi hz=>(Finset.mem_sdiff.mp hi).2 ((mem_plane730 T r i).mpr hz))
  have hbound:=exterior_beta_rank_rowbank T r hr J
  rw [Fintype.card_fin,h4] at hbound
  have hle' : activeV T J≤rowOnlyBank (K∙r)⊔activeV T J:=le_sup_right
  have hh:=Submodule.finrank_mono hle'
  have hb:Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV T J)=7:=hbound
  have hcontra:8≤7:=calc
    _ ≤ Module.finrank K (activeV T J) := habove
    _ ≤ Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV T J) := hh
    _ =7:=hb
  omega

#print axioms A_extra_core1430
#print axioms B_core_ann_C0_1430
#print axioms W3_off_core1430
#print axioms A_exact7_rank_contrad1430
end M3Low1430
