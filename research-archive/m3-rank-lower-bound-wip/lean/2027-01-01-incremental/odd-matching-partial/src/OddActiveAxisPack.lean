import OddRebaseGroupPack
import OddOldEmptyRankPack
import OddColoopRankPack

/-! Exact source body: OddActiveAxisSupport.lean -/

/-! Native support of an active pure-original-axis Γ word. The input
is a physical tester itself (not just a projected codeword). Only the
selected C-solo and zero, one, or two complete old A exterior pairs
can occur outside its unknown support. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddActiveUnknown666 (T:Tape) (a:V):Finset (Fin 21):=
  oddUnknown666.filter (fun i=>dotProduct (wRow T (basisE 2) i) a≠0)

def oddActivePairs666 (a:V):Finset (Fin 21):=
  (if dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 then ∅ else oddA_pair666 0)∪
  (if dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 then ∅ else oddA_pair666 1)

def oddActivePairCount666 (a:V):Nat:=
  (if dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 then 0 else 1)+
  (if dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 then 0 else 1)

theorem odd_active_pairs_count666 (a:V):(oddActivePairs666 a).card=2*oddActivePairCount666 a∧oddActivePairCount666 a≤2:=by
  classical
  by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 <;>
    by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 <;>
    simp [oddActivePairs666,oddActivePairCount666,h0,h1,show (oddA_pair666 0∪oddA_pair666 1).card=4 from by decide,oddA_pair_card666]

theorem old_axis_support_Csolo666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (j:Fin 2)
    (hActive:unknownUMap666 R.T (unknownBeta666 R.T j*unknownGamma666 R.T a)≠0)
    (hKill:unknownBeta666 R.T (flipOld666 j)*unknownGamma666 R.T a=0):
    oddCsolo666 (flipOld666 j)∈activeSlice R.T (Matrix.vecMulVec a (basisE 2))∧
      oddCsolo666 j∉activeSlice R.T (Matrix.vecMulVec a (basisE 2)):=by
  have h1:=directed_native_sum666 R D j a
  have h2:=directed_native_sum666 R D (flipOld666 j) a
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have hj:flipOld666 (flipOld666 j)=j:=by fin_cases j <;>rfl
  rw [hj,hKill] at h2
  have hc:dotProduct (wRow R.T (basisE 2) (oddCsolo666 (flipOld666 j))) a≠0:=by
    intro hz;apply hActive;rw [h1,hz,mul_zero,neg_zero,zero_smul]
  have hk:dotProduct (wRow R.T (basisE 2) (oddCsolo666 j)) a=0:=by
    by_contra hn
    have hb:oddBetaRow666 R.T (oddCsolo666 j) (oldAxis (flipOld666 j))≠0:=by
      simpa only [hj] using old_Csolo_beta_nonzero666 R D (flipOld666 j)
    have he:-(oddBetaRow666 R.T (oddCsolo666 j) (oldAxis (flipOld666 j))*dotProduct (wRow R.T (basisE 2) (oddCsolo666 j)) a)≠0:=neg_ne_zero.mpr (mul_ne_zero hb hn)
    exact smul_ne_zero he (hUnz (oddCsolo666 j)) (by simpa only [map_zero] using h2.symm)
  exact ⟨by simpa [activeSlice,gamma_outer_wRow] using hc,by simpa [activeSlice,gamma_outer_wRow] using hk⟩

theorem old_axis_support_exact666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (j:Fin 2)
    (hActive:unknownUMap666 R.T (unknownBeta666 R.T j*unknownGamma666 R.T a)≠0)
    (hKill:unknownBeta666 R.T (flipOld666 j)*unknownGamma666 R.T a=0):
    activeSlice R.T (Matrix.vecMulVec a (basisE 2))=
      oddActiveUnknown666 R.T a∪{oddCsolo666 (flipOld666 j)}∪oddActivePairs666 a:=by
  classical
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  obtain ⟨hC,hC'⟩:=old_axis_support_Csolo666 R D a j hActive hKill
  have hB(i:Fin 21)(hi:i∈oddBunion):i∉G:=by simp [G,activeSlice,gamma_outer_wRow,(D.Wrow i).mpr hi]
  have hPair(k:Fin 2)(i:Fin 21)(hi:i∈oddA_pair666 k):i∈G↔i∈oddActivePairs666 a:=by
    rw [old_A_pair_activity666 R D a k i hi]
    have hd:Disjoint (oddA_pair666 0) (oddA_pair666 1):=by decide
    fin_cases k
    · change i∈oddA_pair666 0 at hi
      have hnot:i∉oddA_pair666 1:=fun h=>Finset.disjoint_left.mp hd hi h
      by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 <;> by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 <;>
        simp [oddActivePairs666,h0,h1,hi,hnot]
    · change i∈oddA_pair666 1 at hi
      have hnot:i∉oddA_pair666 0:=fun h=>Finset.disjoint_left.mp hd h hi
      by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 <;> by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 <;>
        simp [oddActivePairs666,h0,h1,hi,hnot]
  ext i
  constructor
  · intro hi
    rcases known_directed_support666 i with hN|hA|hB'|h0|h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,by simpa [G,activeSlice,gamma_outer_wRow] using hi⟩))
    · have hp:i∈oldA_nonB666:=Finset.mem_sdiff.mpr ⟨hA,fun hb=>hB i hb hi⟩
      rw [←oddA_pair_union666 0] at hp
      rcases Finset.mem_union.mp hp with hp|hp
      · exact Finset.mem_union_right _ ((hPair 0 i hp).mp hi)
      · exact Finset.mem_union_right _ ((hPair (flipOld666 0) i hp).mp hi)
    · exact False.elim (hB i hB' hi)
    · subst i;fin_cases j
      · exact False.elim (hC' hi)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
    · subst i;fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
      · exact False.elim (hC' hi)
  · intro hi
    rcases Finset.mem_union.mp hi with h|h
    · rcases Finset.mem_union.mp h with hN|hc
      · simpa [G,activeSlice,gamma_outer_wRow] using (Finset.mem_filter.mp hN).2
      · have he:i=oddCsolo666 (flipOld666 j):=Finset.mem_singleton.mp hc
        exact he.symm ▸ hC
    · have hp:i∈oddA_pair666 0∪oddA_pair666 1:=by
        unfold oddActivePairs666 at h
        by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 <;> by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 <;> simp_all
      rcases Finset.mem_union.mp hp with hp|hp
      · exact (hPair 0 i hp).mpr h
      · exact (hPair 1 i hp).mpr h

theorem old_axis_support_count666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (j:Fin 2)
    (hActive:unknownUMap666 R.T (unknownBeta666 R.T j*unknownGamma666 R.T a)≠0)
    (hKill:unknownBeta666 R.T (flipOld666 j)*unknownGamma666 R.T a=0):
    (activeSlice R.T (Matrix.vecMulVec a (basisE 2))).card=
      (oddActiveUnknown666 R.T a).card+1+2*oddActivePairCount666 a:=by
  classical
  have hp0:oddA_pair666 0⊆oldA_nonB666:=by rw [←oddA_pair_union666 0];exact Finset.subset_union_left
  have hp1:oddA_pair666 1⊆oldA_nonB666:=by rw [←oddA_pair_union666 0];exact Finset.subset_union_right
  have hsub:oddActivePairs666 a⊆oldA_nonB666:=by
    unfold oddActivePairs666
    apply Finset.union_subset
    · split
      · exact Finset.empty_subset _
      · exact hp0
    · split
      · exact Finset.empty_subset _
      · exact hp1
  have hd:Disjoint (oddActiveUnknown666 R.T a) {oddCsolo666 (flipOld666 j)}:=Finset.disjoint_left.mpr fun i hi hj=>by
    have hN: i∈oddUnknown666:=(Finset.mem_filter.mp hi).1
    have he:=Finset.mem_singleton.mp hj
    subst i
    exact (by fin_cases j <;> decide : oddCsolo666 (flipOld666 j)∉oddUnknown666) hN
  have hd2:Disjoint (oddActiveUnknown666 R.T a∪{oddCsolo666 (flipOld666 j)}) (oddActivePairs666 a):=by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_left.mpr fun i hi hj=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oldA_nonB666) (Finset.mem_filter.mp hi).1 (hsub hj),
      Finset.disjoint_left.mpr fun i hi hj=>by
        have he:=Finset.mem_singleton.mp hi
        subst i
        exact (by fin_cases j <;> decide : oddCsolo666 (flipOld666 j)∉oldA_nonB666) (hsub hj)⟩
  rw [old_axis_support_exact666 R D a j hActive hKill,Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd,Finset.card_singleton,(odd_active_pairs_count666 a).1]

#print axioms old_axis_support_Csolo666
#print axioms old_axis_support_exact666
#print axioms old_axis_support_count666
end M3Odd222


/-! Exact source body: OddActiveAxisBankRank.lean -/

/-! Native rank budgets and the exact old reciprocal coefficient
banks used in the active-axis support-four proof. All dimensions
are literal physical matrices, including the native pointbank. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem independent_two_old_Ustations666 {T:Tape} (h:T.BrentExact)
    (H:Fin 2→Finset (Fin 21)) (hH:∀j,(H j).card=3)
    (hTest:∀j,activeSlice T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=H j)
    (h6:(H 0∪H 1).card=6):LinearIndependent K (fun i:{i // i∈H 0∪H 1}=>T.U i.val):=by
  classical
  let E:=activeU T (H 0∪H 1)
  have hp(j:Fin 2):pointBank (Q:=Fin 3) (basisE (oldAxis j):V)≤E:=by
    have he:=pointBank_le_activeU h (basisE (oldAxis j)) (basisE (oppositeAxis j)) (oddBasisNZ _)
    rw [hTest] at he
    exact he.trans (SevenFourRows666.activeU_mono666 T (H j) (H 0∪H 1) (by fin_cases j;exact Finset.subset_union_left;exact Finset.subset_union_right))
  have hline:(K∙(basisE (oldAxis 0):V))≠K∙basisE (oldAxis 1):=by
    intro he
    exact oddBasisDistinct (oldAxis 0) (oldAxis 1) (by decide) (by rw [←he];exact Submodule.mem_span_singleton_self _)
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE (oldAxis 0):V) (basisE (oldAxis 1)) (oddBasisNZ _) (oddBasisNZ _) hline
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) (basisE (oldAxis 0):V)) (pointBank (Q:=Fin 3) (basisE (oldAxis 1):V))
  rw [hd.eq_bot,finrank_bot,pointBank_finrank _ (oddBasisNZ _),pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin] at hh
  have hlo:=Submodule.finrank_mono (sup_le (hp 0) (hp 1))
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {i // i∈H 0∪H 1}≤Module.finrank K E
  rw [Fintype.card_coe,h6]
  omega

theorem oldC_U_all_independent666 (R:NormalOdd666 K):
    LinearIndependent K (fun i:{i // i∈oddCunion}=>R.T.U i.val):=
  independent_two_old_Ustations666 R.exact oddSetsC oddSetsC_card R.Ceq (by decide)

theorem oldA_V_all_independent666 (R:NormalOdd666 K):
    LinearIndependent K (fun i:{i // i∈oddAunion}=>R.T.V i.val):=
  independent_two_old_Ustations666 R.exact.rotate oddSetsA oddSetsA_card R.Aeq (by decide)

theorem literal_bank_sub_independent666 {T:Tape} (G H:Finset (Fin 21)) (hG:G⊆H)
    (h:LinearIndependent K (fun i:{i // i∈H}=>T.U i.val)):
    Module.finrank K (activeU T G)=G.card:=by
  let e:{i // i∈G}→{i // i∈H}:=fun i=>⟨i.val,hG i.property⟩
  have he:Function.Injective e:=fun i j h=>Subtype.ext (congrArg (fun x:{i // i∈H}=>x.val) h)
  have hh:=h.comp e he
  change LinearIndependent K (fun i:{i // i∈G}=>T.U i.val) at hh
  unfold activeU
  rw [finrank_span_eq_card hh,Fintype.card_coe]

theorem native_slice_rank_three_budget666 (R:NormalOdd666 K) (a:V) (ha:a≠0):
    let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
    Module.finrank K (activeU R.T G)+Module.finrank K (activeV R.T G)≤G.card+3:=by
  have hSyl:=native_slice_sylvester R.exact (Matrix.vecMulVec a (basisE 2))
  dsimp only at hSyl
  rw [outer_range_eq_point a (basisE 2) (oddBasisNZ _),finrank_span_singleton ha,Fintype.card_fin,mul_one] at hSyl
  exact hSyl

theorem native_U_rank_four_of_five666 (R:NormalOdd666 K) (a:V) (ha:a≠0)
    (hG:5≤(activeSlice R.T (Matrix.vecMulVec a (basisE 2))).card):
    4≤Module.finrank K (activeU R.T (activeSlice R.T (Matrix.vecMulVec a (basisE 2)))):=by
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  change 5≤G.card at hG
  change 4≤Module.finrank K (activeU R.T G)
  have hpoint:pointBank a≤activeU R.T G:=pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)
  by_contra! hsmall
  have hEq:activeU R.T G=pointBank a:=(Submodule.eq_of_le_of_finrank_le hpoint (by
    rw [pointBank_finrank a ha,Fintype.card_fin];omega)).symm
  have hcap:=exact_point_capacity3 R.exact (by simp) a ha G (fun i hi=>hEq ▸ activeU_mem R.T G i hi)
  omega

theorem native_U_rank_five_of_six666 (R:NormalOdd666 K) (a:V) (ha:a≠0)
    (hG:6≤(activeSlice R.T (Matrix.vecMulVec a (basisE 2))).card):
    5≤Module.finrank K (activeU R.T (activeSlice R.T (Matrix.vecMulVec a (basisE 2)))):=by
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  change 6≤G.card at hG
  change 5≤Module.finrank K (activeU R.T G)
  have hpoint:pointBank a≤activeU R.T G:=pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)
  by_contra! hsmall
  have hcap:=fullpointU_four666 R.exact a ha (activeU R.T G) hpoint (by omega) G (fun i hi=>activeU_mem R.T G i hi)
  omega

theorem native_V_rank_five_of_six666 (R:NormalOdd666 K) (a:V) (ha:a≠0)
    (hG:6≤(activeSlice R.T (Matrix.vecMulVec a (basisE 2))).card):
    5≤Module.finrank K (activeV R.T (activeSlice R.T (Matrix.vecMulVec a (basisE 2)))):=by
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  change 6≤G.card at hG
  change 5≤Module.finrank K (activeV R.T G)
  have hpoint:=rowpoint_native_in_V666 R.exact a (basisE 2) ha G le_rfl
  by_contra! hsmall
  have hcap:=exact_fullrow_four_capacity R.exact (by simp) (basisE 2) (oddBasisNZ _) (activeV R.T G) hpoint (by omega) G
    (fun i hi=>activeU_mem R.T.rotate G i hi)
  omega

theorem native_C_support_not_346666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (ha:a≠0):
    let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
    G.card≠3∧G.card≠4∧G.card≠6:=by
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  refine ⟨?_,?_,?_⟩
  · intro h3
    exact R.oldC_row_excluded (basisE 2) oddBunion (fun j=>by fin_cases j <;> decide)
      (fun i hi=>(D.Wrow i).mpr hi) a ha (oddBasisNZ _) h3
  · exact noSupportFour_of_pointCapacity R.exact (by simp) (exact_point_capacity3 R.exact (by simp))
      (exact_point_capacity3 R.exact.reverse.rotate (by simp)) a (basisE 2) ha (oddBasisNZ _)
  · intro h6
    change G.card=6 at h6
    have hU:=native_U_rank_five_of_six666 R a ha (by change 6≤G.card;omega)
    have hV:=native_V_rank_five_of_six666 R a ha (by change 6≤G.card;omega)
    change 5≤Module.finrank K (activeU R.T G) at hU
    change 5≤Module.finrank K (activeV R.T G) at hV
    have hSyl:=native_slice_rank_three_budget666 R a ha
    change Module.finrank K (activeU R.T G)+Module.finrank K (activeV R.T G)≤G.card+3 at hSyl
    omega

#print axioms independent_two_old_Ustations666
#print axioms oldC_U_all_independent666
#print axioms oldA_V_all_independent666
#print axioms native_slice_rank_three_budget666
#print axioms native_C_support_not_346666
end M3Odd222


/-! Exact source body: OddActiveAxisVMass.lean -/

/-! Old AC/C-solo factors add two independent V dimensions outside
the native row pointbank. If both A exterior pairs are present, their
four literal V factors plus the selected C-solo and the native E22
force six independent V dimensions. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddAC_A_index666 (j:Fin 2):Fin 21:=if j=0 then 1 else 3

theorem rank_add_outside_line666 (E H:Submodule K M) (hHE:H≤E) (x:M) (hx:x∈E) (hn:x∉H):
    Module.finrank K H+1≤Module.finrank K E:=by
  have hx0:x≠0:=fun he=>hn (he.symm ▸ Submodule.zero_mem _)
  have hd:Disjoint H (K∙x):=Submodule.disjoint_def.mpr fun y hy hline=>by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hline
    by_cases hc0:c=0
    · rw [←hc,hc0,zero_smul]
    · exact False.elim (hn (by rw [show x=c⁻¹•y from by rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]];exact Submodule.smul_mem _ _ hy))
  have he:=Submodule.finrank_sup_add_finrank_inf_eq H (K∙x)
  rw [hd.eq_bot,finrank_bot,finrank_span_singleton hx0] at he
  have hh:=Submodule.finrank_mono (sup_le hHE ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
  omega

theorem rowbank_central_disjoint_right_kernel666:
    Disjoint (rowOnlyBank (K∙(basisE (2:Fin 3):V))) (rightApply (S:=Fin 3) (basisE 2)).ker:=by
  apply Submodule.disjoint_def.mpr
  intro X hx hk
  have hz:X.mulVec (basisE 2)=0:=LinearMap.mem_ker.mp hk
  ext p q
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hx p)
  have hc0:c=0:=by
    have he:=congrFun hz p
    have hcp:=congrFun hc 2
    simp [Pi.smul_apply,basisE] at hcp
    rw [show X p 2=0 by simpa [Matrix.mulVec,dotProduct,basisE] using he] at hcp
    exact hcp
  have he:=congrFun hc q
  simpa [hc0] using he.symm

theorem old_axis_V_two_extras666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (ha:a≠0)
    (G:Finset (Fin 21)) (hG:activeSlice R.T (Matrix.vecMulVec a (basisE 2))⊆G)
    (j k:Fin 2) (hAC:oddAC_A_index666 k∈G) (hSolo:oddCsolo666 j∈G):
    5≤Module.finrank K (activeV R.T G):=by
  classical
  let X:=R.T.V (oddAC_A_index666 k)
  let Y:=R.T.V (oddCsolo666 j)
  let E:=activeV R.T G
  let H:=Submodule.span K ({X,Y}:Set M)
  let P:Submodule K M:=rowOnlyBank (K∙(basisE (2:Fin 3):V))
  have hX:E≥K∙X:=(Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T.rotate G _ hAC)
  have hY:Y∈E:=activeU_mem R.T.rotate G _ hSolo
  have hXz:X≠0:=minimal_U_nonzero (minimal_rotate (exact_minimal21 R.exact (by simp))) _
  have hYz:Y≠0:=minimal_U_nonzero (minimal_rotate (exact_minimal21 R.exact (by simp))) _
  have hXrow:Matrix.vecMul (basisE 2) X=0:=(D.Vrow _).mpr (by fin_cases k <;> decide)
  have hYrow:Matrix.vecMul (basisE 2) Y≠0:=fun hz=>(by fin_cases j <;> decide : oddCsolo666 j∉oddAunion) ((D.Vrow _).mp hz)
  have hli:LinearIndependent K (![X,Y]:Fin 2→M):=by
    apply linearIndependent_fin2.mpr
    refine ⟨hYz,fun c hc=>?_⟩
    change c•Y=X at hc
    have he:=congrArg (Matrix.vecMul (basisE 2)) hc
    rw [Matrix.vecMul_smul,hXrow] at he
    have hz:c=0:= (smul_eq_zero.mp he).resolve_right hYrow
    exact hXz (by rw [←hc,hz,zero_smul])
  have hH2:Module.finrank K H=2:=by rw [show H=Submodule.span K ({X,Y}:Set M) from rfl,←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  have hH:E≥H:=by
    apply Submodule.span_le.mpr
    rintro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl|hZ
    · exact hX (Submodule.mem_span_singleton_self _)
    · exact (Set.mem_singleton_iff.mp hZ).symm ▸ hY
  have hHker:H≤(rightApply (S:=Fin 3) (basisE 2)).ker:=by
    apply Submodule.span_le.mpr
    rintro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl|hZ
    · exact LinearMap.mem_ker.mpr ((D.Vcol _).mpr (by fin_cases k <;> decide))
    · rw [Set.mem_singleton_iff.mp hZ]
      exact LinearMap.mem_ker.mpr ((D.Vcol _).mpr (by fin_cases j <;> decide))
  have hP:P≤E:=rowpoint_native_in_V666 R.exact a (basisE 2) ha G hG
  have hdis:Disjoint P H:=rowbank_central_disjoint_right_kernel666.mono_right hHker
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq P H
  rw [hdis.eq_bot,finrank_bot,hH2,show Module.finrank K P=3 from by
    rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton (oddBasisNZ _)]] at hsum
  have hh:=Submodule.finrank_mono (sup_le hP hH)
  change 5≤Module.finrank K E
  omega

theorem old_axis_V_five_known666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (ha:a≠0)
    (G:Finset (Fin 21)) (hG:activeSlice R.T (Matrix.vecMulVec a (basisE 2))⊆G)
    (j:Fin 2) (hPair:oldA_nonB666⊆G) (hSolo:oddCsolo666 j∈G):
    6≤Module.finrank K (activeV R.T G):=by
  classical
  let E:=activeV R.T G
  let H:=activeV R.T oldA_nonB666
  let Y:=R.T.V (oddCsolo666 j)
  let J:=H⊔K∙Y
  have hH4:Module.finrank K H=4:=by
    have he:=literal_bank_sub_independent666 (T:=R.T.rotate) oldA_nonB666 oddAunion (Finset.sdiff_subset)
      (oldA_V_all_independent666 R)
    rw [show oldA_nonB666.card=4 from by decide] at he
    exact he
  have hH:E≥H:=SevenFourRows666.activeU_mono666 R.T.rotate oldA_nonB666 G hPair
  have hHrow:H≤(leftApply (Q:=Fin 3) (basisE 2)).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change R.T.V i.val∈(leftApply (Q:=Fin 3) (basisE 2)).ker
    rw [LinearMap.mem_ker,leftApply_eq_vecMul]
    exact (D.Vrow _).mpr (Finset.mem_sdiff.mp i.property).1
  have hYrow:Matrix.vecMul (basisE 2) Y≠0:=fun hz=>(by fin_cases j <;> decide : oddCsolo666 j∉oddAunion) ((D.Vrow _).mp hz)
  have hYnot:Y∉H:=fun h=>hYrow (by have hh:=LinearMap.mem_ker.mp (hHrow h);rwa [leftApply_eq_vecMul] at hh)
  have hJ5:=rank_add_outside_line666 J H le_sup_left Y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hYnot
  have hJ:J≤E:=sup_le hH ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T.rotate G _ hSolo))
  let F:M→ₗ[K]K:=LinearMap.proj 2 ∘ₗ leftApply (Q:=Fin 3) (basisE 2)
  have hF(X:M):F X=X 2 2:=by simp [F,LinearMap.comp_apply,leftApply_eq_vecMul,Matrix.vecMul,dotProduct,basisE]
  have hJker:J≤F.ker:=by
    apply sup_le
    · intro X hX
      have he:=LinearMap.mem_ker.mp (hHrow hX)
      apply LinearMap.mem_ker.mpr
      change (leftApply (Q:=Fin 3) (basisE 2) X) 2=0
      rw [he];rfl
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [LinearMap.mem_ker,hF]
      have hz:(Y.mulVec (basisE 2)) 2=0:=congrFun ((D.Vcol _).mpr (by fin_cases j <;> decide)) 2
      simpa [Matrix.mulVec,dotProduct,basisE] using hz
  let Z:=Matrix.vecMulVec (basisE (2:Fin 3):V) (basisE 2)
  have hZ:E≥K∙Z:=by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply rowpoint_native_in_V666 R.exact a (basisE 2) ha G hG
    intro p
    exact Submodule.mem_span_singleton.mpr ⟨basisE 2 p,by funext q; rfl⟩
  have hNZ:Z∉J:=fun hz=>by
    have he:=LinearMap.mem_ker.mp (hJker hz)
    rw [hF] at he
    simpa [Z,Matrix.vecMulVec_apply,basisE] using he
  have hdim:=rank_add_outside_line666 E J hJ Z (hZ (Submodule.mem_span_singleton_self _)) hNZ
  change 6≤Module.finrank K E
  omega

#print axioms rank_add_outside_line666
#print axioms rowbank_central_disjoint_right_kernel666
#print axioms old_axis_V_two_extras666
#print axioms old_axis_V_five_known666
end M3Odd222


/-! Exact source body: OddActiveAxisUMass.lean -/

/-! If both old A pairs are active, both old AC U factors and the
C-solo factor are present. Outside the old C plane these give three
independent new dimensions beyond the native pointbank. Inside that
plane, the same-C pair gives two; a rank-five saturated native U bank
then contains no unknown labels, by the exact old-six plane. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem pointbank_disjoint_central_row_kernel666 (a:V) (ha:a 2≠0):
    Disjoint (pointBank (Q:=Fin 3) a) (leftApply (Q:=Fin 3) (basisE 2)).ker:=by
  apply Submodule.disjoint_def.mpr
  intro X hx hk
  obtain ⟨w,hw⟩:=pointBank_outer_exists a X hx
  have hz:=LinearMap.mem_ker.mp hk
  rw [leftApply_eq_vecMul,hw,Matrix.vecMul_vecMulVec] at hz
  have he:dotProduct (basisE 2) a≠0:=by simpa [basisE,dotProduct] using ha
  have hw0:w=0:=(smul_eq_zero.mp hz).resolve_left he
  rw [hw,hw0,Matrix.vecMulVec_zero]

theorem oldC_bank_row_zero666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:Finset (Fin 21)) (hH:H⊆oddCunion):
    activeU R.T H≤(leftApply (Q:=Fin 3) (basisE 2)).ker:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change R.T.U i.val∈(leftApply (Q:=Fin 3) (basisE 2)).ker
  rw [LinearMap.mem_ker,leftApply_eq_vecMul]
  exact (D.Urow i).mpr (hH i.property)

theorem old_axis_U_three_extras666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (ha:a 2≠0)
    (G:Finset (Fin 21)) (hG:activeSlice R.T (Matrix.vecMulVec a (basisE 2))⊆G)
    (j:Fin 2) (hPair:oldA_nonB666⊆G) (hSolo:oddCsolo666 j∈G):
    6≤Module.finrank K (activeU R.T G):=by
  let E:=activeU R.T G
  let P:=pointBank (Q:=Fin 3) a
  let L:Finset (Fin 21):={1,3,oddCsolo666 j}
  let H:=activeU R.T L
  have hL:L⊆oddCunion:=by fin_cases j <;> decide
  have hLG:L⊆G:=by
    intro i hi
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hPair (by decide)
    · exact hPair (by decide)
    · exact hSolo
  have hH3:Module.finrank K H=3:=by
    have hh:=literal_bank_sub_independent666 (T:=R.T) L oddCunion hL (oldC_U_all_independent666 R)
    rw [show L.card=3 by fin_cases j <;> decide] at hh
    exact hh
  have hP:P≤E:=(pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)).trans (SevenFourRows666.activeU_mono666 _ _ _ hG)
  have hH:H≤E:=SevenFourRows666.activeU_mono666 _ _ _ hLG
  have hdis:Disjoint P H:=(pointbank_disjoint_central_row_kernel666 a ha).mono_right (oldC_bank_row_zero666 R D L hL)
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq P H
  rw [hdis.eq_bot,finrank_bot,hH3,show Module.finrank K P=3 from by rw [pointBank_finrank a (fun hz=>ha (by rw [hz];rfl)),Fintype.card_fin]] at hsum
  have hh:=Submodule.finrank_mono (sup_le hP hH)
  change 6≤Module.finrank K E
  omega

theorem old_axis_U_two_extras_plane666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V)
    (ha0:a 0≠0) (ha1:a 1≠0) (ha2:a 2=0)
    (G:Finset (Fin 21)) (hG:activeSlice R.T (Matrix.vecMulVec a (basisE 2))⊆G)
    (j:Fin 2) (hPair:oldA_nonB666⊆G) (hSolo:oddCsolo666 j∈G)
    (hU5:Module.finrank K (activeU R.T G)≤5):∀i∈G,i∈oddCunion:=by
  classical
  let E:=activeU R.T G
  let P:=pointBank (Q:=Fin 3) a
  let L:Finset (Fin 21):={oddAC_C666 j,oddCsolo666 j}
  let H:=activeU R.T L
  have ha:a≠0:=fun he=>ha0 (by rw [he];rfl)
  have hL:L⊆oddSetsC j:=by fin_cases j <;> decide
  have hLC:L⊆oddCunion:=hL.trans (by fin_cases j;exact Finset.subset_union_left;exact Finset.subset_union_right)
  have hLG:L⊆G:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hPair (by fin_cases j <;> decide)
    · exact (Finset.mem_singleton.mp hi).symm ▸ hSolo
  have hH2:Module.finrank K H=2:=by
    have hh:=literal_bank_sub_independent666 (T:=R.T) L oddCunion hLC (oldC_U_all_independent666 R)
    rw [show L.card=2 by fin_cases j <;> decide] at hh
    exact hh
  have hP:P≤E:=(pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)).trans (SevenFourRows666.activeU_mono666 _ _ _ hG)
  have hH:H≤E:=SevenFourRows666.activeU_mono666 _ _ _ hLG
  have hHpoint:H≤pointBank (basisE (oldAxis j)):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact R.oldC_U_point666 j i (hL i.property)
  have hline:(K∙a)≠K∙(basisE (oldAxis j):V):=by
    intro he
    have hm:a∈K∙(basisE (oldAxis j):V):=he ▸ Submodule.mem_span_singleton_self a
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    fin_cases j
    · exact ha1 (by simpa [basisE,oldAxis,←hc])
    · exact ha0 (by simpa [basisE,oldAxis,←hc])
  have hdis:Disjoint P H:=(pointBank_disjoint_of_distinct (Q:=Fin 3) a (basisE (oldAxis j)) ha (oddBasisNZ _) hline).mono_right hHpoint
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq P H
  rw [hdis.eq_bot,finrank_bot,hH2,show Module.finrank K P=3 from by rw [pointBank_finrank a ha,Fintype.card_fin]] at hsum
  change Module.finrank K E≤5 at hU5
  have he:P⊔H=E:=Submodule.eq_of_le_of_finrank_le (sup_le hP hH) (by omega)
  have hPker:P≤(leftApply (Q:=Fin 3) (basisE 2)).ker:=by
    intro X hx
    obtain ⟨w,hw⟩:=pointBank_outer_exists a X hx
    rw [LinearMap.mem_ker,leftApply_eq_vecMul,hw,Matrix.vecMul_vecMulVec]
    have hz:dotProduct (basisE 2) a=0:=by simpa [basisE,dotProduct] using ha2
    rw [hz,zero_smul]
  have hEker:E≤(leftApply (Q:=Fin 3) (basisE 2)).ker:=by rw [←he];exact sup_le hPker (oldC_bank_row_zero666 R D L hLC)
  intro i hi
  have hz:=LinearMap.mem_ker.mp (hEker (activeU_mem R.T G i hi))
  rw [leftApply_eq_vecMul] at hz
  exact (D.Urow i).mp hz

#print axioms pointbank_disjoint_central_row_kernel666
#print axioms old_axis_U_three_extras666
#print axioms old_axis_U_two_extras_plane666
end M3Odd222


/-! Exact source body: OddActiveAxisTerminal.lean -/

/-! Universal active original-axis word support-four theorem. No
growth-one hypothesis: the representative is a literal physical Γ
word, its opposite old beta product vanishes, and its own native
product is nonzero. The exact-six planes and maximal old atoms are
already encoded in the physical normal chart and D. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem active_axis_unknown_bounds666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (j:Fin 2)
    (hActive:unknownUMap666 R.T (unknownBeta666 R.T j*unknownGamma666 R.T a)≠0)
    (hKill:unknownBeta666 R.T (flipOld666 j)*unknownGamma666 R.T a=0):
    2≤(oddActiveUnknown666 R.T a).card∧(oddActiveUnknown666 R.T a).card≤4:=by
  classical
  let T:=R.T
  let G:=oddActiveUnknown666 T a
  let c:=oddCsolo666 (flipOld666 j)
  let x:=unknownBeta666 T j*unknownGamma666 T a
  let f:=unknownUMap666 T
  have hz(i:OddN)(hi:i.val∉G):x i=0:=by
    have he:unknownGamma666 T a i=0:=by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨i.property,hn⟩)
    change unknownBeta666 T j i*unknownGamma666 T a i=0
    rw [he,mul_zero]
  have hmem:f x∈activeU T G:=by
    change (∑i:OddN,x i•T.U i.val)∈activeU T G
    apply Submodule.sum_mem
    intro i _
    by_cases hi:i.val∈G
    · exact Submodule.smul_mem _ _ (activeU_mem T G _ hi)
    · rw [hz i hi,zero_smul];exact Submodule.zero_mem _
  have he:=directed_native_sum666 R D j a
  let t:K:=-(oddBetaRow666 T c (oldAxis j)*dotProduct (wRow T (basisE 2) c) a)
  change f x=t•T.U c at he
  have ht:t≠0:=fun ht=>hActive (by rw [show unknownUMap666 T x=f x from rfl,he,ht,zero_smul])
  have hC:T.U c∈activeU T G:=by
    have h:t⁻¹•f x=T.U c:=by rw [he,smul_smul,inv_mul_cancel₀ ht,one_smul]
    rw [←h];exact Submodule.smul_mem _ _ hmem
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have hcNZ:T.U c≠0:=hUnz c
  have hpos:0<G.card:=by
    have h:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hC)
    rw [finrank_span_singleton hcNZ] at h
    have hG:=activeU_cap_card730 T G
    omega
  have hlow:2≤G.card:=by
    by_contra! hsmall
    obtain ⟨i,hi⟩:=Finset.card_eq_one.mp (show G.card=1 by omega)
    have hiG:i∈G:=by rw [hi];simp
    have hiN:i∈oddUnknown666:=(Finset.mem_filter.mp hiG).1
    have hspan:activeU T G=K∙T.U i:=(Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T G i hiG)) (by
        rw [finrank_span_singleton (hUnz i)];have hh:=activeU_cap_card730 T G;omega)).symm
    rw [hspan] at hC
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hC
    have hd0:d≠0:=fun ht=>hcNZ (by rw [←hd,ht,zero_smul])
    let v:=basisE (K:=K) (oldAxis (flipOld666 j))
    have hcPoint:T.U c∈pointBank v:=R.oldC_U_point666 _ _ (by fin_cases j <;> decide)
    have hiPoint:T.U i∈pointBank v:=by
      rw [show T.U i=d⁻¹•T.U c from by rw [←hd,smul_smul,inv_mul_cancel₀ hd0,one_smul]]
      exact Submodule.smul_mem _ _ hcPoint
    let L:=insert i (oddSetsC (flipOld666 j))
    have hn:i∉oddSetsC (flipOld666 j):=fun h=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) hiN
      (by fin_cases j;exact Finset.mem_union_right _ h;exact Finset.mem_union_left _ h)
    have hL:L.card=4:=by rw [Finset.card_insert_of_notMem hn,oddSetsC_card]
    have hcap:=exact_point_capacity3 R.exact (by simp) v (oddBasisNZ _) L (fun k hk=>by
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hiPoint
      · exact R.oldC_U_point666 _ _ hk)
    omega
  let Q:=oddBetaWord666 T (flipOld666 j)
  have hQ:=old_beta_word_support_five666 R D (flipOld666 j)
  have hd:Disjoint G Q:=Finset.disjoint_left.mpr fun i hi hq=>by
    let k:OddN:=⟨i,(Finset.mem_filter.mp hi).1⟩
    have he:=congrFun hKill k
    change unknownBeta666 T (flipOld666 j) k*unknownGamma666 T a k=0 at he
    exact (mul_ne_zero (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hi).2) he
  have hc:=Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : G∪Q⊆oddUnknown666)
  rw [Finset.card_union_of_disjoint hd,oddUnknown_card666] at hc
  change 5≤Q.card at hQ
  change 2≤G.card ∧ G.card≤4
  exact ⟨hlow,by omega⟩

set_option maxHeartbeats 1300000 in
theorem active_original_axis_support_four666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V) (j:Fin 2)
    (hActive:unknownUMap666 R.T (unknownBeta666 R.T j*unknownGamma666 R.T a)≠0)
    (hKill:unknownBeta666 R.T (flipOld666 j)*unknownGamma666 R.T a=0):
    (oddActiveUnknown666 R.T a).card=4:=by
  classical
  let M0:=oddActiveUnknown666 R.T a
  let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
  let k:=oddActivePairCount666 a
  have ha:a≠0:=fun he=>hActive (by rw [he,map_zero,mul_zero,map_zero])
  have hm:=active_axis_unknown_bounds666 R D a j hActive hKill
  have hG:=old_axis_support_count666 R D a j hActive hKill
  have hK: k≤2:=(odd_active_pairs_count666 a).2
  have hno:=native_C_support_not_346666 R D a ha
  have hSyl:=native_slice_rank_three_budget666 R a ha
  have hSolo:oddCsolo666 (flipOld666 j)∈G:=(old_axis_support_Csolo666 R D a j hActive hKill).1
  have hN:M0⊆G:=by intro i hi;simpa [G,activeSlice,gamma_outer_wRow] using (Finset.mem_filter.mp hi).2
  have hPair(p:Fin 2)(hn:dotProduct (basisE (oppositeAxis p)) a≠0):oddA_pair666 p⊆G:=
    fun i hi=>(old_A_pair_activity666 R D a p i hi).mpr hn
  have hNonempty:k≠0→∃p:Fin 2,dotProduct (basisE (oppositeAxis p)) a≠0:=by
    intro hn
    by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0
    · by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0
      · exact False.elim (hn (by simp [k,oddActivePairCount666,h0,h1]))
      · exact ⟨1,h1⟩
    · exact ⟨0,h0⟩
  have hBoth:k=2→∀p:Fin 2,dotProduct (basisE (oppositeAxis p)) a≠0:=by
    intro h2 p hz
    fin_cases p
    · change dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 at hz
      by_cases h1:dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 <;> simp [k,oddActivePairCount666,hz,h1] at h2
    · change dotProduct (basisE (oppositeAxis (1:Fin 2))) a=0 at hz
      by_cases h0:dotProduct (basisE (oppositeAxis (0:Fin 2))) a=0 <;> simp [k,oddActivePairCount666,h0,hz] at h2
  change 2≤M0.card ∧ M0.card≤4 at hm
  change M0.card=4
  by_contra hn
  have hm23:M0.card=2∨M0.card=3:=by omega
  change G.card=M0.card+1+2*k at hG
  change G.card≠3∧G.card≠4∧G.card≠6 at hno
  change Module.finrank K (activeU R.T G)+Module.finrank K (activeV R.T G)≤G.card+3 at hSyl
  rcases hm23 with hm2|hm3
  · have hk:k=1∨k=2:=by omega
    rcases hk with hk1|hk2
    · have h5:G.card=5:=by omega
      obtain ⟨p,hp⟩:=hNonempty (by omega)
      have hAC:oddAC_A_index666 p∈G:=hPair p hp (by fin_cases p <;> decide)
      have hu:=native_U_rank_four_of_five666 R a ha (by change _≤G.card;omega)
      have hv:=old_axis_V_two_extras666 R D a ha G le_rfl (flipOld666 j) p hAC hSolo
      change 4≤Module.finrank K (activeU R.T G) at hu
      omega
    · have h7:G.card=7:=by omega
      have hp:oldA_nonB666⊆G:=by
        rw [←oddA_pair_union666 0]
        exact Finset.union_subset (hPair _ (hBoth hk2 0)) (hPair _ (hBoth hk2 _))
      have hu:=native_U_rank_five_of_six666 R a ha (by change _≤G.card;omega)
      have hv:=old_axis_V_five_known666 R D a ha G le_rfl (flipOld666 j) hp hSolo
      change 5≤Module.finrank K (activeU R.T G) at hu
      omega
  · have hk2:k=2:=by omega
    have h8:G.card=8:=by omega
    have hp:oldA_nonB666⊆G:=by
      rw [←oddA_pair_union666 0]
      exact Finset.union_subset (hPair _ (hBoth hk2 0)) (hPair _ (hBoth hk2 _))
    have hv:=old_axis_V_five_known666 R D a ha G le_rfl (flipOld666 j) hp hSolo
    have hU5:Module.finrank K (activeU R.T G)≤5:=by omega
    by_cases ha2:a 2=0
    · have ha0:a 0≠0:=by simpa [oppositeAxis,basisE,dotProduct] using hBoth hk2 1
      have ha1:a 1≠0:=by simpa [oppositeAxis,basisE,dotProduct] using hBoth hk2 0
      obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0<M0.card by omega)
      exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) (Finset.mem_filter.mp hi).1
        (old_axis_U_two_extras_plane666 R D a ha0 ha1 ha2 G le_rfl (flipOld666 j) hp hSolo hU5 i (hN hi))
    · have hu:=old_axis_U_three_extras666 R D a ha2 G le_rfl (flipOld666 j) hp hSolo
      omega

#print axioms active_axis_unknown_bounds666
#print axioms active_original_axis_support_four666
end M3Odd222

