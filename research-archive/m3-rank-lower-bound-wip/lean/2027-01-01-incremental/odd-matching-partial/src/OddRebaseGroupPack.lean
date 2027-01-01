import OddExactSix
import OddRebaseCover
import RegularPartialCount
import OddOldEmptyFramePack
import FullPointSixCapacity
import OddOldEmptyBasePack

/-! Exact source body: OddRebaseSix.lean -/

/-! The exact same one-index-preserving exchange, now applied to an old
saturated six-plane. The resulting seventh label contradicts plane7. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 900000 in
theorem odd_common_U_pair_rebase_six666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h6:I₀.card=6) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (i j:Fin 21) (hij:i≠j) (hi:i∉I₀) (d lam:K) (hd:d≠0)
    (hU:R.T.U j=d•R.T.U i)
    (hcomb:wRow R.T (basisE 2) i+lam•wRow R.T (basisE 2) j=0):
    ∃R':NormalOdd666 K,∃H:Finset (Fin 21),H.card=7∧(∀l,oddSetsB l⊆H)∧
      ∀k∈H,wRow R'.T (basisE 2) k=0:=by
  classical
  let S:=R.T.rotate.rotate
  let c:Fin 21→K:=Pi.single i 1+Pi.single j (lam/d)
  let X:=S.U i+lam•S.U j
  let Y:=S.V i
  have hci:c i=1:=by simp [c,Pi.single_apply,hij]
  have hpair (p q q' s:Fin 3):∑k,c k*(S.U k p q*S.V k q' s)=X p q*Y q' s:=by
    have hV:S.V j=d•S.V i:=hU
    simp only [c,Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply]
    simp [X,Y,hV,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp [hd] <;> ring
  let S':=S.exchange i c X Y
  let T':=S'.rotate
  have he:S'.BrentExact:=R.exact.rotate.rotate.exchange i c X Y (by rw [hci];exact one_ne_zero) hpair
  have hExact:T'.BrentExact:=he.rotate
  have hUeq(k:Fin 21):T'.U k=R.T.U k:=by
    change S'.V k=S.V k
    by_cases hk:k=i <;> simp [S',MatrixTape.exchange,Y,hk]
  have hVeq(k:Fin 21) (hk:k≠j):T'.V k=R.T.V k:=by
    change S'.W k=S.W k
    by_cases hi':k=i
    · subst k
      simp [S',MatrixTape.exchange,hci]
    · have hck:c k=0:=by simp [c,Pi.single_apply,hk,hi']
      simp [S',MatrixTape.exchange,hi',hck]
  have hWeq(k:Fin 21) (hk:k≠i):T'.W k=R.T.W k:=by
    change S'.U k=S.U k
    simp [S',MatrixTape.exchange,hk]
  have hAe (l:Fin 2):activeSlice T'.rotate (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsA l:=by
    rw [←R.Aeq l]
    exact slice3_eq_agree_away666 hExact.rotate i _ _ (oddBasisNZ _) (oddBasisNZ _) (R.A3 l)
      (fun k hk=>by change tracePairLin _ (R.T.U k)=tracePairLin _ (T'.U k);rw [hUeq])
  have hBe (l:Fin 2):activeSlice T'.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsB l:=by
    rw [←R.Beq l]
    exact slice3_eq_agree_away666 hExact.rotate.rotate j _ _ (oddBasisNZ _) (oddBasisNZ _) (R.B3 l)
      (fun k hk=>by change tracePairLin _ (R.T.V k)=tracePairLin _ (T'.V k);rw [hVeq k hk])
  have hCe (l:Fin 2):activeSlice T' (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsC l:=by
    rw [←R.Ceq l]
    exact slice3_eq_agree_away666 hExact i _ _ (oddBasisNZ _) (oddBasisNZ _) (R.C3 l)
      (fun k hk=>by change tracePairLin _ (R.T.W k)=tracePairLin _ (T'.W k);rw [hWeq k hk])
  obtain ⟨R',hR'⟩:=normal_of_six_supports666 T' hExact (hmax T' hExact) hAe hBe hCe
  let H:=insert i I₀
  refine ⟨R',H,by rw [Finset.card_insert_of_notMem hi,h6],fun l=>Finset.Subset.trans (hB l) (Finset.subset_insert _ _),?_⟩
  intro k hk
  rw [hR']
  by_cases hk':k=i
  · subst k
    change Matrix.vecMul (basisE 2) (S'.U i)=0
    simp only [S',MatrixTape.exchange,ite_true,X]
    rw [Matrix.vecMul_add,Matrix.vecMul_smul]
    exact hcomb
  · have hm:k∈I₀:=(Finset.mem_insert.mp hk).resolve_left hk'
    change wRow T' (basisE 2) k=0
    unfold wRow
    rw [hWeq k hk']
    exact hplane k hm

#print axioms odd_common_U_pair_rebase_six666
end M3Odd222


/-! Exact source body: OddSixGroupGuard.lean -/

/-! Two proportional U factors with proportional central W rows
would put a seventh label into an old exact-six plane. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem plane6_group_Uspan_ge_two666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h6:I₀.card=6) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (G:Finset (Fin 21)) (hG:G⊆Finset.univ\I₀) (hG2:2≤G.card)
    (w:V) (hw:w≠0) (hLine:∀i∈G,wRow R.T (basisE 2) i∈K∙w):
    2≤Module.finrank K (activeU R.T G):=by
  classical
  by_contra! hsmall
  obtain ⟨i,hi,j,hj,hij⟩:=Finset.one_lt_card.mp hG2
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have he:activeU R.T G=K∙R.T.U i:=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T G i hi)) (by
      rw [finrank_span_singleton (hUnz i)];omega)).symm
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp
    (show R.T.U j∈K∙R.T.U i by rw [←he];exact activeU_mem R.T G j hj)
  have hd0:d≠0:=by intro he';exact hUnz j (by rw [←hd,he',zero_smul])
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hLine i hi)
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hLine j hj)
  have hb0:b≠0:=by intro he';exact hn j (hG hj) (by rw [←hb,he',zero_smul])
  let lam:K:=-a/b
  have hcomb:wRow R.T (basisE 2) i+lam•wRow R.T (basisE 2) j=0:=by
    rw [←ha,←hb,smul_smul,←add_smul]
    have he':a+lam*b=0:=by dsimp [lam];field_simp [hb0] <;> ring
    rw [he',zero_smul]
  obtain ⟨S,H,h7,hB',hpl⟩:=odd_common_U_pair_rebase_six666 R hmax I₀ h6 hB hplane i j hij
    (Finset.mem_sdiff.mp (hG hi)).2 d lam hd0 hd.symm hcomb
  exact odd_old_axis_W_plane7_impossible666 S hmax H h7 hB' hpl

#print axioms plane6_group_Uspan_ge_two666
end M3Odd222


/-! Exact source body: OddInvariantGroupSizes.lean -/

/-! Literal invariant group sizes. Pure axes need at least two unknown
labels because their image is an old C-solo physical direction. A mixed
rank-one gamma fibre supplies a relation, and a proportional U pair
would rebase a seventh label into the original old W-plane. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem literal_axis_group_at_least_two666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (j:Fin 2):
    2≤(H.group (if j=0 then 0 else H.c⁻¹)).card:=by
  classical
  let l:K:=if j=0 then 0 else H.c⁻¹
  let G:=H.group l
  let a:=basisE (K:=K) (oldAxis (flipOld666 j))
  let c:=oddCsolo666 (flipOld666 j)
  have hc:c∈oddSetsC (flipOld666 j):=by fin_cases j <;> decide
  have hC:R.T.U c∈pointBank a:=R.oldC_U_point666 _ _ hc
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have hmem:R.T.U c∈activeU R.T G:=pure_axis_U_image666 R D H j
  have hGsub:G⊆oddUnknown666:=groupLabels_subset _ _ _
  have hl:l∈H.tags:=by
    obtain ⟨h0,h1⟩:=old_empty_pure_tags666 R D H
    fin_cases j
    · exact h0
    · exact h1
  have hpos:0<G.card:=Finset.card_pos.mpr (H.group_nonempty l hl)
  change 2≤G.card
  by_contra! hsmall
  have h1:G.card=1:=by omega
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp h1
  have hiG:i∈G:=by rw [hi];simp
  have hiN:i∈oddUnknown666:=hGsub hiG
  have hspan:activeU R.T G=K∙R.T.U i:=(Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T G i hiG)) (by
      rw [finrank_span_singleton (hUnz i)];have hh:=activeU_cap_card730 R.T G;omega)).symm
  rw [hspan] at hmem
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hmem
  have hd0:d≠0:=by intro he;exact hUnz c (by rw [←hd,he,zero_smul])
  have hiC:R.T.U i∈pointBank a:=by
    have he:R.T.U i=d⁻¹•R.T.U c:=by rw [←hd,smul_smul,inv_mul_cancel₀ hd0,one_smul]
    rw [he];exact Submodule.smul_mem _ _ hC
  let L:=insert i (oddSetsC (flipOld666 j))
  have hnot:i∉oddSetsC (flipOld666 j):=fun h=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) hiN
    (by fin_cases j;exact Finset.mem_union_right _ h;exact Finset.mem_union_left _ h)
  have h4:L.card=4:=by rw [Finset.card_insert_of_notMem hnot,oddSetsC_card]
  have hcap:=exact_point_capacity3 R.exact (by simp) a (oddBasisNZ _) L (fun k hk=>by
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hiC
    · exact R.oldC_U_point666 _ _ hk)
  omega

theorem invariant_generic_group_at_least_three666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (H:OldEmptyInvariant666 R.T) (l:K) (hl:l∈H.tags) (h1:H.n l=1) (hl0:l≠0) (hl1:l≠H.c⁻¹):
    3≤(H.group l).card:=by
  classical
  let G:=H.group l
  let f:=unknownUMap666 R.T
  let L:=fibreSupported H.τ l
  obtain ⟨v,hv,hvs⟩:=generic_old_fibre_relation_full666 R D H l hl h1 hl0 hl1
  obtain ⟨i,hi⟩:=H.group_nonempty l hl
  obtain ⟨j,rfl,hj⟩:=(mem_groupLabels oddUnknown666 H.τ l i).mp hi
  have hv0:v≠0:=fun he=>(hvs j).mpr hj (congrFun he j)
  have hvl:v∈L:=by intro k hk;by_contra hbad;exact hk ((hvs k).mp hbad)
  have hspan:K∙v≤L⊓f.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hvl,hv⟩
  have hker:=Submodule.finrank_mono hspan
  rw [finrank_span_singleton hv0] at hker
  have hsys:=finrank_map_inf_ker L f
  rw [show L.map f=activeU R.T G from fibre_U_image R.T oddUnknown666 H.τ l,fibreSupported_finrank,←groupLabels_card] at hsys
  change Module.finrank K (activeU R.T G)+Module.finrank K ↥(L⊓f.ker)=G.card at hsys
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp)) j
  have hU1:1≤Module.finrank K (activeU R.T G):=by
    have he:K∙R.T.U j≤activeU R.T G:=(Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T G j hi)
    have hh:=Submodule.finrank_mono he
    rw [finrank_span_singleton hUnz] at hh
    exact hh
  have hgcard:2≤G.card:=by omega
  have hrow: wRow R.T (basisE 2) j.val≠0:=fun hz=>Finset.disjoint_left.mp
    (by decide : Disjoint oddUnknown666 oddBunion) j.property ((D.Wrow j).mp hz)
  have hU2:=plane6_group_Uspan_ge_two666 R hmax oddBunion oddBunion_card666
    (fun j=>by fin_cases j;exact Finset.subset_union_left;exact Finset.subset_union_right)
    (fun i hi=>(D.Wrow i).mpr hi)
    (fun i hi hz=>(Finset.mem_sdiff.mp hi).2 ((D.Wrow i).mp hz)) G
    (fun i hi=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hiB=>Finset.disjoint_left.mp
       (by decide : Disjoint oddUnknown666 oddBunion) (groupLabels_subset _ _ _ hi) hiB⟩)
    hgcard _ hrow (fun k hk=>H.literal_row_line l hl h1 k j hk hi hrow)
  change 3≤G.card
  omega

#print axioms literal_axis_group_at_least_two666
#print axioms invariant_generic_group_at_least_three666
end M3Odd222


/-! Exact source body: OddInvariantGroupCaps.lean -/

/-! Capacity for a literal central gamma row bank, retaining all four
old non-C labels whose gamma vanishes. No generic projection rank is
substituted for the literal coefficient-span bound. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Integration M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem old_gamma_group_lift666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (G:Finset (Fin 21)) (hG:G⊆oddUnknown666) (P:Submodule K V)
    (hrow:∀i∈G,wRow R.T (basisE 2) i∈P):
    ∀i∈G∪oldB_nonC666,R.T.W i∈oldGammaLift666 P:=by
  intro i hi
  have hC:i∉oddCunion:=by
    rcases Finset.mem_union.mp hi with h|h
    · exact fun hz=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) (hG h) hz
    · exact (Finset.mem_sdiff.mp h).2
  refine ⟨?_,old_w_entry_zero666 R i hC⟩
  have he:(fun j=>R.T.W i 2 j)=wRow R.T (basisE 2) i:=by
    funext j;simp [wRow,Matrix.vecMul,dotProduct,basisE]
  rw [he]
  rcases Finset.mem_union.mp hi with h|h
  · exact hrow i h
  · rw [(D.Wrow i).mpr (Finset.mem_sdiff.mp h).1]
    exact Submodule.zero_mem _

theorem old_gamma_group_count666 (G:Finset (Fin 21)) (hG:G⊆oddUnknown666):
    (G∪oldB_nonC666).card=G.card+4:=by
  have hd:Disjoint G oldB_nonC666:=Finset.disjoint_left.mpr fun i hi hj=>Finset.disjoint_left.mp
    (by decide : Disjoint oddUnknown666 oldB_nonC666) (hG hi) hj
  rw [Finset.card_union_of_disjoint hd]
  rfl

theorem old_gamma_group_line_cap666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (G:Finset (Fin 21)) (hG:G⊆oddUnknown666) (P:Submodule K V)
    (hP:Module.finrank K P≤1) (hrow:∀i∈G,wRow R.T (basisE 2) i∈P):G.card≤5:=by
  let L:=G∪oldB_nonC666
  have hdim:=oldGammaLift_rank666 P
  have hcap:=literalFiveCapacity_W R.exact (by simp) (by simp) (by simp) (by simp) L (by
    have he:activeU R.T.rotate.rotate L≤oldGammaLift666 P:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact old_gamma_group_lift666 R D G hG P hrow i i.property
    have hh:=Submodule.finrank_mono he
    change Module.finrank K (labelSpan (K:=K) R.T.W L)≤5
    change Module.finrank K (labelSpan (K:=K) R.T.W L)≤Module.finrank K (oldGammaLift666 P) at hh
    omega)
  change (G∪oldB_nonC666).card≤9 at hcap
  rw [old_gamma_group_count666 G hG] at hcap
  omega

theorem old_gamma_group_plane_cap666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (G:Finset (Fin 21)) (hG:G⊆oddUnknown666) (P:Submodule K V)
    (hP:Module.finrank K P≤2) (hc:(basisE (2:Fin 3):V)∈P)
    (hrow:∀i∈G,wRow R.T (basisE 2) i∈P):G.card≤6:=by
  let L:=G∪oldB_nonC666
  have hdim:=oldGammaLift_rank666 P
  have h6:Module.finrank K (oldGammaLift666 P)≤6:=hdim.trans (Nat.add_le_add_left hP 4)
  have hcap:=exact_fullrow_six_capacity R.T.rotate R.exact.rotate (by simp) (basisE 2) (oddBasisNZ _) (oldGammaLift666 P)
    (oldGammaLift_fullrow666 _ hc) h6 L (old_gamma_group_lift666 R D G hG P hrow)
  change (G∪oldB_nonC666).card≤10 at hcap
  rw [old_gamma_group_count666 G hG] at hcap
  omega

theorem invariant_group_cap_five666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (l:K) (hl:l∈H.tags) (h1:H.n l=1):(H.group l).card≤5:=by
  apply old_gamma_group_line_cap666 R D (H.group l) (groupLabels_subset _ _ _) (H.rowSpan l)
  · rw [H.group_row_rank l hl,h1]
  · intro i hi;exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem literal_axis_group_at_most_four666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (j:Fin 2):
    (H.group (if j=0 then 0 else H.c⁻¹)).card≤4:=by
  classical
  let l:K:=if j=0 then 0 else H.c⁻¹
  let G:=H.group l
  let Q:=oddBetaWord666 R.T (flipOld666 j)
  have hQ:5≤Q.card:=old_beta_word_support_five666 R D _
  have hd:Disjoint G Q:=Finset.disjoint_left.mpr fun i hi hj=>by
    obtain ⟨k,rfl,hk⟩:=(mem_groupLabels oddUnknown666 H.τ l i).mp hi
    have hz:unknownBeta666 R.T (flipOld666 j) k=0:=by
      fin_cases j
      · exact H.beta1_zero_at_axis0 k hk
      · exact H.beta0_zero_at_axis1 k hk
    exact (Finset.mem_filter.mp hj).2 hz
  have hle:G∪Q⊆oddUnknown666:=Finset.union_subset (groupLabels_subset _ _ _) (Finset.filter_subset _ _)
  have hcard:=Finset.card_le_card hle
  rw [Finset.card_union_of_disjoint hd,oddUnknown_card666] at hcard
  change G.card≤4
  omega

#print axioms old_gamma_group_lift666
#print axioms old_gamma_group_line_cap666
#print axioms old_gamma_group_plane_cap666
#print axioms invariant_group_cap_five666
#print axioms literal_axis_group_at_most_four666
end M3Odd222


/-! Exact source body: OddInvariantFrameCount.lean -/

/-! Exact disjoint cover and cardinal of the three noempty groups. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace ThreeInvariantFrame666

theorem group_sub666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {H:M3Odd222.OldEmptyInvariant666 T} (F:M3Odd222.ThreeInvariantFrame666 H) (j:Fin 3):ThreeInvariantFrame666.group F j⊆oddUnknown666:=by
  rw [F.groupEq j]
  exact groupLabels_subset _ _ _

theorem group_disjoint666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {H:M3Odd222.OldEmptyInvariant666 T} (F:M3Odd222.ThreeInvariantFrame666 H) (j k:Fin 3) (hjk:j≠k):Disjoint (ThreeInvariantFrame666.group F j) (ThreeInvariantFrame666.group F k):=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  let x:OddN:=⟨i,F.group_sub666 j hi⟩
  have ht:H.τ x=F.tag j:=(groupLabels_mem_iff _ _ _ x).mp (by change i∈H.group (F.tag j);rw [←F.groupEq];exact hi)
  have ht':H.τ x=F.tag k:=(groupLabels_mem_iff _ _ _ x).mp (by change i∈H.group (F.tag k);rw [←F.groupEq];exact hj)
  exact hjk (F.tagInj (ht.symm.trans ht'))

theorem group_card_sum666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {H:M3Odd222.OldEmptyInvariant666 T} (F:M3Odd222.ThreeInvariantFrame666 H) (he:oldEmpty666 T=∅):∑j:Fin 3,(ThreeInvariantFrame666.group F j).card=9:=by
  classical
  have hu:ThreeInvariantFrame666.group F 0∪ThreeInvariantFrame666.group F 1∪ThreeInvariantFrame666.group F 2=oddUnknown666:=by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hi|hi
      · rcases Finset.mem_union.mp hi with hi|hi
        · exact F.group_sub666 _ hi
        · exact F.group_sub666 _ hi
      · exact F.group_sub666 _ hi
    · intro hi
      obtain ⟨j,hj⟩:=F.cover i (by simp [oldNonempty666,he,hi])
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)
      · exact Finset.mem_union_right _ hj
  have hd:Disjoint (ThreeInvariantFrame666.group F 0∪ThreeInvariantFrame666.group F 1) (ThreeInvariantFrame666.group F 2):=Finset.disjoint_union_left.mpr
    ⟨F.group_disjoint666 0 2 (by decide),F.group_disjoint666 1 2 (by decide)⟩
  have hs:=congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint (F.group_disjoint666 0 1 (by decide)),oddUnknown_card666] at hs
  rw [Fin.sum_univ_three]
  exact hs

theorem group_card_sum_empty666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {H:M3Odd222.OldEmptyInvariant666 T} (F:M3Odd222.ThreeInvariantFrame666 H): (∑j:Fin 3,(ThreeInvariantFrame666.group F j).card)+(oldEmpty666 T).card=9:=by
  classical
  have hsub(j:Fin 3):ThreeInvariantFrame666.group F j⊆oldNonempty666 T:=by
    rw [F.groupEq]
    exact H.group_old_nonempty _ (by rw [←F.tagRange];exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hu:ThreeInvariantFrame666.group F 0∪ThreeInvariantFrame666.group F 1∪ThreeInvariantFrame666.group F 2=oldNonempty666 T:=by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hi|hi
      · rcases Finset.mem_union.mp hi with hi|hi
        · exact hsub _ hi
        · exact hsub _ hi
      · exact hsub _ hi
    · intro hi
      obtain ⟨j,hj⟩:=F.cover i hi
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)
      · exact Finset.mem_union_right _ hj
  have hd:Disjoint (ThreeInvariantFrame666.group F 0∪ThreeInvariantFrame666.group F 1) (ThreeInvariantFrame666.group F 2):=Finset.disjoint_union_left.mpr
    ⟨F.group_disjoint666 0 2 (by decide),F.group_disjoint666 1 2 (by decide)⟩
  have hs:=congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint (F.group_disjoint666 0 1 (by decide))] at hs
  rw [Fin.sum_univ_three]
  have he:=old_nonempty_card666 T
  omega

end ThreeInvariantFrame666

#print axioms ThreeInvariantFrame666.group_card_sum666
#print axioms ThreeInvariantFrame666.group_card_sum_empty666
end M3Odd222

