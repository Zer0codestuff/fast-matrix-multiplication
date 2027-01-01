import E627FinalPack01


/- Exact body of PairedModeData627.lean; original imports hoisted. -/
/-! A zero native-extra parameter at an exact-seven plane propagates
to the opposite plane and forces four tests on at most eleven labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem SixData627.plane_five_or_seven {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    (E:SixData627 D) (h:S.BrentExact): P.I.card=5∨P.I.card=7:=by
  classical
  obtain ⟨hl,hu⟩:=P.plane_count h
  have hn:P.I.card≠6:=fun he=>P.exact6 h he (E.noSelector h he)
  omega

theorem SevenBase627.endpoint_support_sub {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E):
    activeSlice S.rotate.rotate (Matrix.vecMulVec Q.M.t Q.M.b)⊆P.I:=by
  rw [Q.M.hsupport]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact P.hsub_I5 (P.hsub Q.M.hl)
  · exact (Finset.mem_sdiff.mp hi).1

structure PairedModes627 {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    (N0:ModeData627 A0) (N1:ModeData627 A1) where
  ht:(P0.t=vec0∧P1.t=vec1)∨(P0.t=vec1∧P1.t=vec0)
  hOther:P0.Lmiss=P1.Lother
  hOther':P1.Lmiss=P0.Lother
  hAxis0:dotProduct P0.r (vec2:Vec3 K)=0
  hAxis1:dotProduct P1.r (vec2:Vec3 K)=0
  he:E0.e=E1.e
  hf0:E0.f∈P1.C2
  hf1:E1.f∈P0.C2
  hf0not:E0.f∉P1.I5
  hf1not:E1.f∉P0.I5
  hfne:E0.f≠E1.f

namespace PairedModes627
variable {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    {N0:ModeData627 A0} {N1:ModeData627 A1}
    (M:PairedModes627 N0 N1)

include M in
noncomputable def swap:PairedModes627 N1 N0:=by
  refine ⟨?_,M.hOther',M.hOther,M.hAxis1,M.hAxis0,M.he.symm,M.hf1,M.hf0,M.hf1not,M.hf0not,M.hfne.symm⟩
  rcases M.ht with h|h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

include M in
theorem zero_parameter_missing (hzero:N0.param=0):E0.f∈P1.I:=by
  have hline:=N0.hZero.mpr hzero
  have hp:S.W E0.f∈pointBank (Q:=Fin 3) (vec2:Vec3 K):=by
    rw [←pointBank_line_eq627 _ _ hline,N0.hf]
    exact pointBank_outer730 _ _
  obtain ⟨s,hs⟩:=pointBank_outer_exists vec2 (S.W E0.f) hp
  apply (mem_plane730 _ _ _).mpr
  rw [wRow_outer627 S E0.f vec2 P1.r s hs,M.hAxis1,zero_smul]


end PairedModes627
#print axioms SixData627.plane_five_or_seven
#print axioms PairedModes627.zero_parameter_missing
end M3Low627

/- Exact body of PairedAxis627.lean; original imports hoisted. -/
/-! A zero native-extra parameter at an exact-seven plane propagates
to the opposite plane and forces four tests on at most eleven labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

namespace PairedModes627
variable {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    {N0:ModeData627 A0} {N1:ModeData627 A1}
    (M:PairedModes627 N0 N1)

include M in
theorem paired_axis_impossible (h:S.BrentExact) (Q0:SevenBase627 E0) (Q1:SevenBase627 E1)
    (h7:P0.I.card=7) (h7':P1.I.card=7) (hzero:N0.param=0) (hzero':N1.param=0):False:=by
  classical
  have ht0:=Q0.param_zero_axis N0 h hzero
  have ht1:=Q1.param_zero_axis N1 h hzero'
  have he0:E0.e∈P0.I:=P0.hsub_I5 (by rw [D0.hO,E0.hO];simp)
  have he1:E0.e∈P1.I:=by rw [M.he];exact P1.hsub_I5 (by rw [D1.hO,E1.hO];simp)
  have hf0:E0.f∈P0.I:=P0.hsub_I5 (by rw [D0.hO,E0.hO];simp)
  have hf1:E1.f∈P1.I:=P1.hsub_I5 (by rw [D1.hO,E1.hO];simp)
  have hx0:E0.f∈P1.I:=M.zero_parameter_missing hzero
  have hx1:E1.f∈P0.I:=M.swap.zero_parameter_missing hzero'
  have hne:E0.e≠E1.f:=by rw [M.he];exact E1.hef
  have hsub:({E0.e,E0.f,E1.f}:Finset (Fin 21))⊆P0.I∩P1.I:=by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> exact Finset.mem_inter.mpr ⟨by assumption,by assumption⟩
  have h3:=Finset.card_le_card hsub
  have hh:({E0.e,E0.f,E1.f}:Finset (Fin 21)).card=3:=by simp [E0.hef,hne,M.hfne]
  rw [hh] at h3
  have hu:=Finset.card_union_add_card_inter P0.I P1.I
  rw [h7,h7'] at hu
  let G:=P0.I∪P1.I
  have hG:G.card≤11:=by dsimp [G];omega
  have hS0:activeSlice S.rotate.rotate (Matrix.vecMulVec vec2 Q0.M.b)⊆P0.I:=by
    rw [←activeSlice_outer_line627 Q0.M.t vec2 Q0.M.b Q0.M.b Q0.M.ht frame_vec2_ne730
      Q0.M.hb Q0.M.hb ht0 rfl]
    exact Q0.endpoint_support_sub
  have hS1:activeSlice S.rotate.rotate (Matrix.vecMulVec vec2 Q1.M.b)⊆P1.I:=by
    rw [←activeSlice_outer_line627 Q1.M.t vec2 Q1.M.b Q1.M.b Q1.M.ht frame_vec2_ne730
      Q1.M.hb Q1.M.hb ht1 rfl]
    exact Q1.endpoint_support_sub
  have hrows:K∙Q0.M.b≠K∙Q1.M.b:=by
    intro he
    have hh:Q0.M.l∈activeSlice S.rotate.rotate (Matrix.vecMulVec Q1.M.t Q1.M.b):=by
      rw [←activeSlice_outer_line627 Q0.M.t Q1.M.t Q0.M.b Q1.M.b Q0.M.ht Q1.M.ht Q0.M.hb Q1.M.hb
        (ht0.trans ht1.symm) he,Q0.M.hsupport]
      simp
    have hm:Q0.M.l∈P1.Lother:=M.hOther▸Q0.M.hl
    exact Finset.disjoint_left.mp (P1.other_misses_plane h A1.hcross) hm (Q1.endpoint_support_sub hh)
  have hOld0:activeSlice S.rotate.rotate (Matrix.vecMulVec P0.t P0.b)⊆G:=by
    rw [P0.hmiss];exact (P0.hsub.trans P0.hsub_I5).trans Finset.subset_union_left
  have hOld1:activeSlice S.rotate.rotate (Matrix.vecMulVec P1.t P1.b)⊆G:=by
    rw [P1.hmiss];exact (P1.hsub.trans P1.hsub_I5).trans Finset.subset_union_right
  rcases M.ht with ⟨he0,he1⟩|⟨he0,he1⟩
  · rw [he0] at hOld0;rw [he1] at hOld1
    exact four_three_col_impossible627 h.rotate.rotate P0.b P1.b Q0.M.b Q1.M.b P0.hb P1.hb
      Q0.M.hb Q1.M.hb hrows G hG hOld0 hOld1 (hS0.trans Finset.subset_union_left) (hS1.trans Finset.subset_union_right)
  · rw [he0] at hOld0;rw [he1] at hOld1
    exact four_three_col_impossible627 h.rotate.rotate P1.b P0.b Q0.M.b Q1.M.b P1.hb P0.hb
      Q0.M.hb Q1.M.hb hrows G hG hOld1 hOld0 (hS0.trans Finset.subset_union_left) (hS1.trans Finset.subset_union_right)


end PairedModes627
#print axioms PairedModes627.paired_axis_impossible
end M3Low627

/- Exact body of SevenPairedZero627.lean; original imports hoisted. -/
/-! A zero native-extra parameter at an exact-seven plane propagates
to the opposite plane and forces four tests on at most eleven labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

namespace PairedModes627
variable {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    {N0:ModeData627 A0} {N1:ModeData627 A1}
    (M:PairedModes627 N0 N1)

include M in
theorem seven_params_nonzero (h:S.BrentExact) (Q0:SevenBase627 E0) (h7:P0.I.card=7):
    N0.param≠0 ∧ N1.param≠0:=by
  have hprop (hz:N0.param=0):False:=by
    have hi:=M.zero_parameter_missing hz
    have hsub:insert E0.f P1.I5⊆P1.I:=Finset.insert_subset_iff.mpr ⟨hi,P1.hsub_I5⟩
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem M.hf0not,P1.h5] at hc
    have h7':P1.I.card=7:=by rcases E1.plane_five_or_seven h with he|he <;> omega
    obtain ⟨Q1⟩:=SevenBase627.exists_of_plane E1 h h7'
    have hzero':N1.param=0:=by
      by_contra hn
      have hcov:Q1.M.l=E1.l1∨Q1.M.l=E1.l2:=(Q1.covered_iff_param N1 h).mpr hn
      exact Q1.covered_missing_excluded h hcov E0.f hi M.hf0
    exact M.paired_axis_impossible h Q0 Q1 h7 h7' hz hzero'
  refine ⟨hprop,?_⟩
  intro hz
  have hi:=M.swap.zero_parameter_missing hz
  have hcov:Q0.M.l=E0.l1∨Q0.M.l=E0.l2:=(Q0.covered_iff_param N0 h).mpr hprop
  exact Q0.covered_missing_excluded h hcov E1.f hi M.hf1

end PairedModes627
#print axioms PairedModes627.seven_params_nonzero
end M3Low627

/- Exact body of CommonRowModes627.lean; original imports hoisted. -/
/-! Two exact-seven planes of the same original mode cannot coexist.
The shared literal solo forces equal new native row lines. Applying
either branch at the first plane contradicts the opposite missing
old A′ atom; no generic rank estimate is needed. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem same_rowBank_of_nonzero_literal627 (M:M3Low223.Mat3 (K:=K)) (hm:M≠0)
    (b c:Vec3 K) (hb:b≠0) (hc:c≠0)
    (h1:M∈rowOnlyBank (K∙b)) (h2:M∈rowOnlyBank (K∙c)):K∙b=K∙c:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hm
  have hi':M i≠0:=hi
  exact (same_line_of_nonzero_mem627 (M i) b hi' hb (h1 i)).symm.trans
    (same_line_of_nonzero_mem627 (M i) c hi' hc (h2 i))

theorem alpha_nonzero_row627 {S:Tape730 (K:=K)} (a r b:Vec3 K) (hb:b≠0) (i:Fin 21)
    (h:S.alpha (Matrix.vecMulVec a r) i≠0) (hrow:S.U i∈rowOnlyBank (K∙b)):
    dotProduct b a≠0:=by
  obtain ⟨c,hc⟩:=rowBank_outer627 b hb (S.U i) hrow
  intro hz
  apply h
  change tracePairLin (Matrix.vecMulVec a r) (S.U i)=0
  rw [hc,trace_outer_outer627,hz,mul_zero]

theorem beta_nonzero_col_axis627 {S:Tape730 (K:=K)} (a w t b:Vec3 K) (ht:t≠0)
    (hw:w 2≠0) (hline:K∙t=K∙(vec2:Vec3 K)) (hba:dotProduct b a≠0)
    (i:Fin 21) (hV:S.V i=Matrix.vecMulVec a w):
    S.beta (Matrix.vecMulVec t b) i≠0:=by
  have ht':t∈K∙(vec2:Vec3 K):=by rw [←hline];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ht'
  have hc0:c≠0:=by intro hz;apply ht;simpa [hz] using hc.symm
  have hw':dotProduct w t≠0:=by
    rw [←hc,dotProduct_smul]
    exact mul_ne_zero hc0 (by simpa [dotProduct,Fin.sum_univ_three,vec2] using hw)
  change tracePairLin (Matrix.vecMulVec t b) (S.V i)≠0
  rw [hV,trace_outer_outer627]
  exact mul_ne_zero hba hw'

theorem pure_augmented_row_obstruction627 (b b0 a u v:Vec3 K) (hu:u≠0)
    (hba:dotProduct b a≠0) (h0:dotProduct b0 a=0) (hv:dotProduct v a=0)
    (hv0:v∉K∙b0) (L:M3Low223.Mat3 (K:=K)) (hL:L∈rowOnlyBank (K∙b0))
    (hM:(Matrix.vecMulVec u v).transpose∈pointBank b⊔K∙L.transpose):False:=by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hu
  obtain ⟨X,hX,Y,hY,hXY⟩:=Submodule.mem_sup.mp hM
  have hx:(fun k=>X k j)∈K∙b:=hX j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hY
  obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp (hL j)
  have he:u j•v=c•b+(d*z)•b0:=by
    funext k
    have h1:=congrFun (congrFun hXY k) j
    have h2:=congrFun hc k
    have h3:=congrFun (congrFun hd k) j
    have h4:=congrFun hz k
    simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] at h1 h2 h3 h4 ⊢
    linear_combination -h1-h2-h3-d*h4
  have hdot:=congrArg (fun w:Vec3 K=>dotProduct w a) he
  simp only [add_dotProduct,smul_dotProduct,hv,h0,smul_eq_mul,mul_zero,add_zero] at hdot
  have hc0:c=0:=(mul_eq_zero.mp hdot.symm).resolve_right hba
  rw [hc0,zero_smul,zero_add] at he
  apply hv0
  apply (Submodule.smul_mem_iff _ hj).mp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

structure CommonModeGeometry627 {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    {N0:ModeData627 A0} {N1:ModeData627 A1}
    (M:PairedModes627 N0 N1) where
  w:Vec3 K
  hw:w 2≠0
  hV:S.V E1.f=Matrix.vecMulVec P0.a2 w
  u:Vec3 K
  v:Vec3 K
  hu:u≠0
  hU:S.U A0.X=Matrix.vecMulVec u v
  h0:dotProduct P0.b P0.a2=0
  hv:dotProduct v P0.a2=0
  hv0:v∉K∙P0.b

theorem CommonModeGeometry627.no_both_seven
    {S:Tape730 (K:=K)} {P0 P1:PlaneIncidence627 S} {D0:FiveData627 P0} {D1:FiveData627 P1}
    {E0:SixData627 D0} {E1:SixData627 D1}
    {A0:OppositeData627R E0} {A1:OppositeData627R E1}
    {N0:ModeData627 A0} {N1:ModeData627 A1} {M:PairedModes627 N0 N1}
    (C:CommonModeGeometry627 M) (h:S.BrentExact) (h7:P0.I.card=7) (h7':P1.I.card=7):False:=by
  classical
  obtain ⟨Q0⟩:=SevenBase627.exists_of_plane E0 h h7
  obtain ⟨Q1⟩:=SevenBase627.exists_of_plane E1 h h7'
  obtain ⟨hn0,hn1⟩:=M.seven_params_nonzero h Q0 h7
  have hcov0:Q0.M.l=E0.l1∨Q0.M.l=E0.l2:=(Q0.covered_iff_param N0 h).mpr hn0
  have hcov1:Q1.M.l=E1.l1∨Q1.M.l=E1.l2:=(Q1.covered_iff_param N1 h).mpr hn1
  obtain ⟨he0,hf0⟩:=Q0.covered_extra_U_pure h hcov0
  obtain ⟨he1,hf1⟩:=Q1.covered_extra_U_pure h hcov1
  rw [←M.he] at he1
  have hne:S.U E0.e≠0:=minimal_U_nonzero (exact_minimal21 h (by simp)) E0.e
  have hrows:=same_rowBank_of_nonzero_literal627 _ hne Q0.M.b Q1.M.b Q0.M.hb Q1.M.hb he0 he1
  rw [←hrows] at hf1
  have hg:S.alpha (Matrix.vecMulVec P0.a2 P0.r2) E1.f≠0:=by
    have hm:E1.f∈activeSlice S.rotate (Matrix.vecMulVec P0.a2 P0.r2):=P0.hC2.symm▸M.hf1
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hm
  have hba:=alpha_nonzero_row627 P0.a2 P0.r2 Q0.M.b Q0.M.hb E1.f hg hf1
  rcases hcov0 with h1|h2
  · obtain ⟨_,j,hj,hcut⟩:=Q0.f_native_result N0 h h1
    have hx:A0.X∈Q0.cut:=by rw [hcut];simp
    have hU:(S.U A0.X).transpose∈pointBank Q0.M.b⊔K∙(S.U Q0.M.l).transpose:=by
      rw [←Q0.M.hUspan]
      exact activeU_mem S.rotate.rotate.reverse.rotate _ _ (Finset.mem_sdiff.mp hx).1
    have hl:S.U Q0.M.l∈rowOnlyBank (K∙P0.b):=
      rankOne_support3_transpose_bank h.rotate.rotate P0.t P0.b P0.ht P0.hb (by simp)
        (by rw [P0.hmiss];exact P0.hmiss3) _ (P0.hmiss.symm▸Q0.M.hl)
    rw [C.hU] at hU
    exact pure_augmented_row_obstruction627 Q0.M.b P0.b P0.a2 C.u C.v C.hu hba C.h0 C.hv C.hv0 _ hl hU
  · have ht:K∙Q0.M.t=K∙(vec2:Vec3 K):=(Q0.e_native_result N0 h h2).1
    have hn:=beta_nonzero_col_axis627 P0.a2 C.w Q0.M.t Q0.M.b Q0.M.ht C.hw ht hba E1.f C.hV
    have hm:E1.f∈activeSlice S.rotate.rotate (Matrix.vecMulVec Q0.M.t Q0.M.b):=by
      simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.beta] using hn
    exact Q0.covered_missing_excluded h (Or.inr h2) E1.f (Q0.endpoint_support_sub hm) M.hf1

#print axioms same_rowBank_of_nonzero_literal627
#print axioms alpha_nonzero_row627
#print axioms beta_nonzero_col_axis627
#print axioms pure_augmented_row_obstruction627
#print axioms CommonModeGeometry627.no_both_seven
end M3Low627

/- Exact body of SameModeChart627.lean; original imports hoisted. -/
/-! The two same-mode paired charts: A0/A1 and B0/B1. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

noncomputable def pairA_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    PairedModes627 (modeA0_data627 C) (modeA1_data627 C):=by
  refine ⟨Or.inr ⟨rfl,rfl⟩,rfl,rfl,?_,?_,rfl,?_,?_,?_,?_,?_⟩
  · change dotProduct (vec0:Vec3 K) vec2=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec2]
  · change dotProduct (vec1:Vec3 K) vec2=0
    simp [dotProduct,Fin.sum_univ_three,vec1,vec2]
  · change (12:Fin 21)∈C2set627;decide
  · change (11:Fin 21)∈C1set627;decide
  · change (12:Fin 21)∉I5A1627;decide
  · change (11:Fin 21)∉I5A0627;decide
  · change (12:Fin 21)≠11;decide

noncomputable def pairB_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    PairedModes627 (modeB0_data627 C) (modeB1_data627 C):=by
  refine ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl,?_,?_,rfl,?_,?_,?_,?_,?_⟩
  · change dotProduct (vec1:Vec3 K) vec2=0
    simp [dotProduct,Fin.sum_univ_three,vec1,vec2]
  · change dotProduct (vec0:Vec3 K) vec2=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec2]
  · change (12:Fin 21)∈C2set627;decide
  · change (11:Fin 21)∈C1set627;decide
  · change (12:Fin 21)∉I5B1627;decide
  · change (11:Fin 21)∉I5B0627;decide
  · change (12:Fin 21)≠11;decide

noncomputable def commonA_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    CommonModeGeometry627 (pairA_data627 C):=by
  classical
  refine ⟨![0,C.p.z5,1],by simp,?_,p1_627,![-1,0,1],p1_ne730,?_,?_,?_,?_⟩
  · change (T.V 11).transpose=Matrix.vecMulVec vec1 ![0,C.p.z5,1]
    rw [C.V 11 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Vtable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,vec1]
  · change (T.W 7).transpose=Matrix.vecMulVec p1_627 ![-1,0,1]
    rw [C.W 7 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Wtable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,p1_627]
  · change dotProduct (vec0:Vec3 K) vec1=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
  · change dotProduct (![-1,0,1]:Vec3 K) vec1=0
    simp [dotProduct,Fin.sum_univ_three,vec1]
  · change (![-1,0,1]:Vec3 K)∉K∙(vec0:Vec3 K)
    intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have hh:=congrFun hc 2
    simpa [vec0] using hh

noncomputable def commonB_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    CommonModeGeometry627 (pairB_data627 C):=by
  classical
  refine ⟨![-C.p.z7,0,1],by simp,?_,vec1,vec2,frame_vec1_ne730,?_,?_,?_,?_⟩
  · change T.U 11=Matrix.vecMulVec vec1 ![-C.p.z7,0,1]
    exact C.U 11 (by decide)
  · change T.W 9=Matrix.vecMulVec vec1 vec2
    exact C.W 9 (by decide)
  · change dotProduct (p0_627:Vec3 K) vec1=0
    simp [dotProduct,Fin.sum_univ_three,p0_627,vec1]
  · change dotProduct (vec2:Vec3 K) vec1=0
    simp [dotProduct,Fin.sum_univ_three,vec2,vec1]
  · change (vec2:Vec3 K)∉K∙(p0_627:Vec3 K)
    intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have hc0:c=0:=by simpa [vec2,p0_627] using congrFun hc 0
    have hh:=congrFun hc 2
    simpa [hc0,p0_627,vec2] using hh

theorem sameA_seven_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (h0:(planeA0_data627 C).I.card=7) (h1:(planeA1_data627 C).I.card=7):False:=
  (commonA_data627 C).no_both_seven C.exact.reverse h0 h1

theorem sameB_seven_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (h0:(planeB0_data627 C).I.card=7) (h1:(planeB1_data627 C).I.card=7):False:=
  (commonB_data627 C).no_both_seven C.exact.rotate.rotate h0 h1

#print axioms pairA_data627
#print axioms pairB_data627
#print axioms commonA_data627
#print axioms commonB_data627
#print axioms sameA_seven_impossible627
#print axioms sameB_seven_impossible627
end M3Low627
