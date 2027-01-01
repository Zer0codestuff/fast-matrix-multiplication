import OddOldEmptyBasePack

/-! Exact source body: OddCsoloGamma.lean -/

/-! The two literal C-solo central W rows lie in the actual span of
the nonempty unknown central W rows. A separating functional gives
a native old-coordinate word contradiction if this fails. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem Csolo_gamma_in_nonempty666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    wRow R.T (basisE 2) (oddCsolo666 j)∈oldGammaSpan666 R.T:=by
  classical
  by_contra hn
  obtain ⟨f,hfn,hf⟩:=Submodule.exists_le_ker_of_notMem hn
  obtain ⟨a,ha⟩:=dotLin_surjective f
  let k:=flipOld666 j
  have he:flipOld666 k=j:=flipOld_involutive666 j
  have hβ:oddBetaRow666 R.T (oddCsolo666 j) (oldAxis k)≠0:=by
    have hh:=old_Csolo_beta_nonzero666 R D k
    rwa [he] at hh
  have hγ:dotProduct (wRow R.T (basisE 2) (oddCsolo666 j)) a≠0:=by
    rw [dotProduct_comm]
    intro hz
    apply hfn
    rw [←ha]
    exact hz
  have hz:unknownBeta666 R.T k*unknownGamma666 R.T a=0:=by
    funext i
    by_cases hE:i.val∈oldEmpty666 R.T
    · have hβi:unknownBeta666 R.T k i=0:=by
        have hzero:oddBetaRow666 R.T i 0=0∧oddBetaRow666 R.T i 1=0:=(Finset.mem_filter.mp hE).2
        fin_cases j
        · exact hzero.2
        · exact hzero.1
      change unknownBeta666 R.T k i*unknownGamma666 R.T a i=0
      rw [hβi,zero_mul]
    · have hiN:i.val∈oldNonempty666 R.T:=Finset.mem_sdiff.mpr ⟨i.property,hE⟩
      have hmem:wRow R.T (basisE 2) i.val∈oldGammaSpan666 R.T:=Submodule.subset_span ⟨⟨i.val,hiN⟩,rfl⟩
      have hh:=LinearMap.mem_ker.mp (hf hmem)
      rw [←ha] at hh
      have hγi:unknownGamma666 R.T a i=0:=by
        change dotProduct (wRow R.T (basisE 2) i.val) a=0
        rw [dotProduct_comm]
        exact hh
      change unknownBeta666 R.T k i*unknownGamma666 R.T a i=0
      rw [hγi,mul_zero]
  have hsum:=directed_native_sum666 R D k a
  rw [hz,map_zero,he] at hsum
  exact (smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hβ hγ))
    (minimal_U_nonzero (exact_minimal21 R.exact (by simp)) (oddCsolo666 j))) hsum.symm

theorem common_col_support_eight666 {T:Tape} (h:T.BrentExact) (a r s:V) (ha:a≠0)
    (hli:LinearIndependent K (![r,s]:Fin 2→V))
    (G:Finset (Fin 21)) (hG:G=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s)):
    8≤G.card:=by
  classical
  have hr:r≠0:=hli.ne_zero 0
  have hpoint:pointBank a≤activeU T G:=(pointBank_le_activeU h a r hr).trans
    (by apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;exact activeU_mem T G _ (by rw [hG];exact Finset.mem_union_left _ i.property))
  have hrow:=common_col_union_rowbank666 h a r s ha G hG
  have hd:Module.finrank K (Submodule.span K ({r,s}:Set V))=2:=by
    rw [←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  have hlo:=Submodule.finrank_mono hrow
  rw [rowOnlyBank_finrank,Fintype.card_fin,hd] at hlo
  have hG6:6≤G.card:=hlo.trans (show Module.finrank K (activeV T G)≤G.card from activeU_cap_card730 T.rotate G)
  by_contra! hsmall
  have hSyl:=common_col_union_rank_syl666 h a r s ha G hG (Finset.card_pos.mp (by omega))
  have hU4:Module.finrank K (activeU T G)≤4:=by omega
  have hcap:=fullpointU_four666 h a ha (activeU T G) hpoint hU4 G (fun i hi=>activeU_mem T G i hi)
  omega

#print axioms Csolo_gamma_in_nonempty666
#print axioms common_col_support_eight666
end M3Odd222


/-! Exact source body: OddOldEmptyRankOne.lean -/

/-! Old-empty complement with one-dimensional central W row span.
The exact thirteen-label thin space leaves eight labels for two
independent common-row native tests. Their native held U plane
must contain both old C column axes, contradicting exact six. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddCsolos666:Finset (Fin 21):={oddCsolo666 0,oddCsolo666 1}

set_option maxHeartbeats 1300000 in
theorem old_empty_rank_one_impossible666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h1:Module.finrank K (oldGammaSpan666 R.T)=1):False:=by
  classical
  let T:=R.T
  let Γ:=oldGammaSpan666 T
  have he4:=old_gamma_rank_one_empty_four666 R D h1
  change (oldEmpty666 T).card=4 at he4
  have hN:=old_nonempty_card666 T
  have hN5:(oldNonempty666 T).card=5:=by omega
  have hne:Γ≠⊥:=by intro he;change Module.finrank K Γ=1 at h1;rw [he,finrank_bot] at h1;omega
  obtain ⟨p,hp,hp0⟩:=(Submodule.ne_bot_iff _).mp hne
  have hΓ:Γ=K∙p:=(Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp) (by rw [finrank_span_singleton hp0];exact h1.le)).symm
  let L:=oddBunion∪oddCsolos666∪oldNonempty666 T
  let G:=Finset.univ\L
  have hD1:Disjoint oddBunion oddCsolos666:=by decide
  have hD2:Disjoint (oddBunion∪oddCsolos666) (oldNonempty666 T):=Finset.disjoint_left.mpr
    (fun i hi hj=>Finset.disjoint_left.mp (by decide : Disjoint (oddBunion∪oddCsolos666) oddUnknown666) hi (Finset.mem_sdiff.mp hj).1)
  have hc:oddCsolos666.card=2:=by decide
  have hL13:L.card=13:=by rw [show L=oddBunion∪oddCsolos666∪oldNonempty666 T from rfl,
    Finset.card_union_of_disjoint hD2,Finset.card_union_of_disjoint hD1,oddBunion_card666,hc,hN5]
  have hG8:G.card=8:=by simp [G,Finset.card_sdiff,hL13]
  have hLine(i:Fin 21) (hi:i∈L):wRow T (basisE 2) i∈K∙p:=by
    rcases Finset.mem_union.mp hi with hbc|hn
    · rcases Finset.mem_union.mp hbc with hb|hc
      · rw [(D.Wrow i).mpr hb];exact Submodule.zero_mem _
      · rw [←hΓ]
        rcases Finset.mem_insert.mp hc with he|hf
        · exact he.symm ▸ Csolo_gamma_in_nonempty666 R D 0
        · have he:i=oddCsolo666 1:=Finset.mem_singleton.mp hf
          exact he.symm ▸ Csolo_gamma_in_nonempty666 R D 1
    · rw [←hΓ]
      exact Submodule.subset_span ⟨⟨i,hn⟩,rfl⟩
  let E:=(dotLin p).ker
  have hE2:Module.finrank K E=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin p) (fun hz=>hp0 (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K E+1=3 at hh
    omega
  obtain ⟨v,hv⟩ : ∃ v:Fin 2→E,LinearIndependent K v:=exists_linearIndependent_of_le_finrank hE2.ge
  let a:V:=(v 0).val
  let b:V:=(v 1).val
  have hli:LinearIndependent K (![a,b]:Fin 2→V):=by
    have hh:=hv.map' E.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    convert hh using 1
    funext j
    fin_cases j <;>rfl
  have hPa:dotProduct p a=0:=LinearMap.mem_ker.mp (v 0).property
  have hPb:dotProduct p b=0:=LinearMap.mem_ker.mp (v 1).property
  let S:=T.reverse.rotate
  have hS:S.BrentExact:=R.exact.reverse.rotate
  let r:V:=basisE 2
  let H:=activeSlice S (Matrix.vecMulVec r a)∪activeSlice S (Matrix.vecMulVec r b)
  have hHsub:H⊆G:=by
    intro i hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hiL
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hLine i hiL)
    rcases Finset.mem_union.mp hi with ha|hb
    · change i∈activeSlice T.reverse.rotate (Matrix.vecMulVec r a) at ha
      rw [activeSlice_reverse_rotate_outer T a r] at ha
      have hh:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using ha
      exact hh (by rw [gamma_outer_wRow,←hc,smul_dotProduct,hPa,smul_zero])
    · change i∈activeSlice T.reverse.rotate (Matrix.vecMulVec r b) at hb
      rw [activeSlice_reverse_rotate_outer T b r] at hb
      have hh:T.gamma (Matrix.vecMulVec b r) i≠0:=by simpa [activeSlice] using hb
      exact hh (by rw [gamma_outer_wRow,←hc,smul_dotProduct,hPb,smul_zero])
  have hlo:=common_col_support_eight666 hS r a b (oddBasisNZ _) hli H rfl
  have hHG:H=G:=Finset.eq_of_subset_of_card_le hHsub (by omega)
  have hpoint:pointBank r≤activeU S H:=(pointBank_le_activeU hS r a (hli.ne_zero 0)).trans
    (by apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;exact activeU_mem S H _ (Finset.mem_union_left _ i.property))
  have hV:=common_col_union_rowplane666 hS r a b (oddBasisNZ _) hli H (by rw [hHG,hG8]) rfl hpoint
  have hSpan:Submodule.span K ({a,b}:Set V)=E:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact (v 0).property
      · have he:x=b:=Set.mem_singleton_iff.mp hx
        rw [he];exact (v 1).property
    · rw [hE2,←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  have hUzero(i:Fin 21) (hi:i∈G):Matrix.vecMul p (T.U i)=0:=by
    have hmem:(T.U i).transpose∈rowOnlyBank E:=by
      rw [←hSpan,←hV,hHG]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    funext q
    have hh:=LinearMap.mem_ker.mp (hmem q)
    exact hh
  have haxis(j:Fin 2):dotProduct p (basisE (oldAxis j))=0:=by
    let i:Fin 21:=if j=0 then 3 else 1
    have hiC:i∈oddSetsC j:=by fin_cases j <;> decide
    have hiG:i∈G:=by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hh
      rcases Finset.mem_union.mp hh with hbc|hn
      · have hd:i∉oddBunion∪oddCsolos666:=by fin_cases j <;> decide
        exact hd hbc
      · have hd:i∉oddUnknown666:=by fin_cases j <;> decide
        exact hd (Finset.mem_sdiff.mp hn).1
    obtain ⟨u,hu⟩:=pointBank_outer_exists (basisE (oldAxis j)) (T.U i) (R.oldC_U_point666 j i hiC)
    have hu0:u≠0:=by
      intro hz
      exact minimal_U_nonzero (exact_minimal21 R.exact (by simp)) i (by rw [hu,hz,Matrix.vecMulVec_zero])
    have hh:=hUzero i hiG
    rw [hu,Matrix.vecMul_vecMulVec] at hh
    exact (smul_eq_zero.mp hh).resolve_right hu0
  have hp0':p 0=0:=by simpa [basisE,dotProduct,oldAxis,Fin.sum_univ_three] using haxis 0
  have hp1':p 1=0:=by simpa [basisE,dotProduct,oldAxis,Fin.sum_univ_three] using haxis 1
  have hpE:p=p 2•(basisE (2:Fin 3):V):=by funext j;fin_cases j <;> simp [basisE,hp0',hp1']
  have hp2:p 2≠0:=by intro hz;apply hp0;rw [hpE,hz,zero_smul]
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega : 0<(oldEmpty666 T).card)
  have hiN:i∈oddUnknown666:=(Finset.mem_filter.mp hi).1
  have hiG:i∈G:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hh
    rcases Finset.mem_union.mp hh with hb|hn
    · exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 (oddBunion∪oddCsolos666)) hiN hb
    · exact (Finset.mem_sdiff.mp hn).2 hi
  have hh:=hUzero i hiG
  rw [hpE,Matrix.smul_vecMul] at hh
  have hzero:wRow T.rotate (basisE 2) i=0:=(smul_eq_zero.mp hh).resolve_left hp2
  exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) hiN ((D.Urow i).mp hzero)

#print axioms old_empty_rank_one_impossible666
end M3Odd222


/-! Exact source body: OddOldEmptyParitySupport.lean -/

/-! Exact support of the rank-one native C test annihilating the
nonempty Gamma plane. Old A exterior pairs are active together; an
old-empty class of size at most two cannot hide a support-three,
support-four, or six-label case. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddA_pair666 (j:Fin 2):Finset (Fin 21):=oddSetsA j\oddBunion

theorem oddA_pair_card666 (j:Fin 2):(oddA_pair666 j).card=2:=by fin_cases j <;> decide
theorem oddA_pair_union666 (j:Fin 2):oddA_pair666 j∪oddA_pair666 (flipOld666 j)=oldA_nonB666:=by fin_cases j <;> decide

theorem old_empty_test_support666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (a:V) (ha:a∈laneAnnihilator (oldGammaSpan666 R.T)):
    activeSlice R.T (Matrix.vecMulVec a (basisE 2))⊆oldEmpty666 R.T∪oldA_nonB666:=by
  intro i hi
  have hn:R.T.gamma (Matrix.vecMulVec a (basisE 2)) i≠0:=by simpa [activeSlice] using hi
  have hdot:dotProduct (wRow R.T (basisE 2) i) a≠0:=by rw [←gamma_outer_wRow];exact hn
  have hann (x:V) (hx:x∈oldGammaSpan666 R.T):dotProduct x a=0:=by
    rw [dotProduct_comm]
    exact (Submodule.mem_dualAnnihilator _).mp ha _ hx
  rcases known_directed_support666 i with hN|hA|hB|h0|h1
  · by_cases hE:i∈oldEmpty666 R.T
    · exact Finset.mem_union_left _ hE
    · have hNon:i∈oldNonempty666 R.T:=Finset.mem_sdiff.mpr ⟨hN,hE⟩
      exact False.elim (hdot (hann _ (Submodule.subset_span ⟨⟨i,hNon⟩,rfl⟩)))
  · have hB':i∉oddBunion:=fun he=>hdot (by rw [(D.Wrow i).mpr he,zero_dotProduct])
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA,hB'⟩)
  · exact False.elim (hdot (by rw [(D.Wrow i).mpr hB,zero_dotProduct]))
  · subst i
    exact False.elim (hdot (hann _ (Csolo_gamma_in_nonempty666 R D 0)))
  · subst i
    exact False.elim (hdot (hann _ (Csolo_gamma_in_nonempty666 R D 1)))

theorem old_A_pair_activity666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (a:V)
    (j:Fin 2) (i:Fin 21) (hi:i∈oddA_pair666 j):
    i∈activeSlice R.T (Matrix.vecMulVec a (basisE 2))↔dotProduct (basisE (oppositeAxis j)) a≠0:=by
  obtain ⟨w,hw⟩:=atom_held_right_dyad R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (R.A3 j) i (by change i∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))); rw [R.Aeq];exact (Finset.mem_sdiff.mp hi).1)
  have he:wRow R.T (basisE 2) i=dotProduct (basisE 2) w•basisE (oppositeAxis j):=wRow_outer _ _ _ _ _ hw
  have hcoef:dotProduct (basisE (2:Fin 3)) w≠0:=by
    intro hz
    exact (Finset.mem_sdiff.mp hi).2 ((D.Wrow i).mp (by rw [he,hz,zero_smul]))
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,gamma_outer_wRow,he,smul_dotProduct,smul_eq_mul,mul_ne_zero_iff,true_and]
  exact ⟨fun h=>h.2,fun h=>⟨hcoef,h⟩⟩

theorem old_empty_test_five666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (a:V) (ha0:a≠0) (ha:a∈laneAnnihilator (oldGammaSpan666 R.T))
    (he:(oldEmpty666 R.T).card≤2):
    let G:=activeSlice R.T (Matrix.vecMulVec a (basisE 2))
    G.card=5∧(∀j,oddA_pair666 j⊆G):=by
  classical
  let T:=R.T
  change (oldEmpty666 T).card≤2 at he
  let r:V:=basisE 2
  let G:=activeSlice T (Matrix.vecMulVec a r)
  have hr:r≠0:=oddBasisNZ _
  have hsub:=old_empty_test_support666 R D a ha
  have hG6:G.card≤6:=by
    have hc:=Finset.card_le_card hsub
    have hu:=Finset.card_union_le (oldEmpty666 T) oldA_nonB666
    have hcard:oldA_nonB666.card=4:=by decide
    rw [hcard] at hu
    change G.card≤(oldEmpty666 T∪oldA_nonB666).card at hc
    omega
  have hlo:=rankOne_support_mass R.exact a r ha0 hr
  rw [Fintype.card_fin] at hlo
  change 3≤G.card at hlo
  have h3:G.card≠3:=by
    intro h3
    exact R.oldC_row_excluded r oddBunion (fun j=>by fin_cases j <;> decide)
      (fun i hi=>(D.Wrow i).mpr hi) a ha0 hr h3
  have h4:G.card≠4:=noSupportFour_of_pointCapacity R.exact (by simp)
    (exact_point_capacity3 R.exact (by simp)) (exact_point_capacity3 R.exact.reverse.rotate (by simp)) a r ha0 hr
  have h5:G.card=5:=by
    by_contra ht
    have h6:G.card=6:=by omega
    have hpoint:=pointBank_le_activeU R.exact a r hr
    change pointBank a≤activeU T G at hpoint
    have hrow:=rowpoint_native_in_V666 R.exact a r ha0 G le_rfl
    have hu5:5≤Module.finrank K (activeU T G):=by
      by_contra! hsmall
      have hh:=fullpointU_four666 R.exact a ha0 (activeU T G) hpoint (by omega) G (fun i hi=>activeU_mem T G i hi)
      omega
    have hv5:5≤Module.finrank K (activeV T G):=by
      by_contra! hsmall
      have hh:=exact_fullrow_four_capacity R.exact (by simp) r hr (activeV T G) hrow (by omega) G
        (fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
      omega
    have hSyl:=native_slice_sylvester R.exact (Matrix.vecMulVec a r)
    dsimp only at hSyl
    rw [outer_range_eq_point a r hr,finrank_span_singleton ha0,Fintype.card_fin,mul_one] at hSyl
    change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3 at hSyl
    omega
  refine ⟨h5,?_⟩
  intro j i hi
  by_contra hni
  have hkill:dotProduct (basisE (oppositeAxis j)) a=0:=by
    by_contra hne
    exact hni ((old_A_pair_activity666 R D a j i hi).mpr hne)
  have hGsmall:G⊆oldEmpty666 T∪oddA_pair666 (flipOld666 j):=by
    intro k hk
    rcases Finset.mem_union.mp (hsub hk) with hE|hA
    · exact Finset.mem_union_left _ hE
    · rw [←oddA_pair_union666 j] at hA
      rcases Finset.mem_union.mp hA with hpair|hother
      · exact False.elim (((old_A_pair_activity666 R D a j k hpair).mp hk) hkill)
      · exact Finset.mem_union_right _ hother
  have hc:=Finset.card_le_card hGsmall
  have hu:=Finset.card_union_le (oldEmpty666 T) (oddA_pair666 (flipOld666 j))
  rw [oddA_pair_card666] at hu
  omega

#print axioms old_empty_test_support666
#print axioms old_A_pair_activity666
#print axioms old_empty_test_five666
end M3Odd222


/-! Exact source body: OddOldEmptyParityTerminal.lean -/

/-! Two old-axis extras add two independent literal dimensions to a
native pointbank outside the old plane. Applied to both held banks,
this excludes the five-label parity case for central Gamma rank two
and at most two old-empty unknowns. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K

theorem pointBank_two_old_extras666 (a:V) (ha:a 2≠0) (E:Submodule K M)
    (hpoint:pointBank a≤E) (u v:M) (hu:u∈E) (hv:v∈E) (hu0:u≠0) (hv0:v≠0)
    (hU:u∈pointBank (basisE (0:Fin 3))) (hV:v∈pointBank (basisE (1:Fin 3))):
    5≤Module.finrank K E:=by
  classical
  have ha0:a≠0:=fun he=>ha (by rw [he];rfl)
  let H:=Submodule.span K ({u,v}:Set M)
  have hlines:(K∙(basisE (0:Fin 3):V))≠K∙basisE (1:Fin 3):=by
    intro he
    exact oddBasisDistinct (K:=K) 0 1 (by decide) (by rw [←he];exact Submodule.mem_span_singleton_self _)
  have hdis:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE (0:Fin 3):V) (basisE 1)
    (oddBasisNZ _) (oddBasisNZ _) hlines
  have hli:LinearIndependent K (![u,v]:Fin 2→M):=by
    apply linearIndependent_fin2.mpr
    refine ⟨hv0,fun c hc=>?_⟩
    change c•v=u at hc
    have hh:u∈pointBank (basisE (1:Fin 3)):=hc ▸ Submodule.smul_mem _ c hV
    exact hu0 (Submodule.disjoint_def.mp hdis _ hU hh)
  have hH2:Module.finrank K H=2:=by
    rw [show H=Submodule.span K ({u,v}:Set M) from rfl,←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  have hrowU(q:Fin 3):u 2 q=0:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU q)
    simpa [basisE] using (congrFun hc (2:Fin 3)).symm
  have hrowV(q:Fin 3):v 2 q=0:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hV q)
    simpa [basisE] using (congrFun hc (2:Fin 3)).symm
  have hHrow(X:M) (hX:X∈H) (q:Fin 3):X 2 q=0:=by
    obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp hX
    have he:=congrArg (fun A:M=>A 2 q) hcd
    simpa [hrowU q,hrowV q] using he.symm
  have hD:Disjoint (pointBank (Q:=Fin 3) a) H:=by
    apply Submodule.disjoint_def.mpr
    intro X hX hX'
    obtain ⟨w,hw⟩:=pointBank_outer_exists a X hX
    have hw0:w=0:=by
      funext q
      have hh:=hHrow X hX' q
      rw [hw,Matrix.vecMulVec_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left ha
    rw [hw,hw0,Matrix.vecMulVec_zero]
  have hH:E≥H:=by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hu
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hv
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) a) H
  rw [hD.eq_bot,finrank_bot,add_zero,pointBank_finrank a ha0,Fintype.card_fin,hH2] at hdim
  have he:=Submodule.finrank_mono (sup_le hpoint hH)
  omega

set_option maxHeartbeats 1300000 in
theorem old_empty_rank_two_small_impossible666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h2:Module.finrank K (oldGammaSpan666 R.T)=2)
    (he:(oldEmpty666 R.T).card≤2):False:=by
  classical
  let T:=R.T
  let Γ:=oldGammaSpan666 T
  change Module.finrank K Γ=2 at h2
  have hAnn:=laneAnnihilator_finrank Γ
  rw [Fintype.card_fin] at hAnn
  have hAnn0:laneAnnihilator Γ≠⊥:=by intro hz;rw [hz,finrank_bot] at hAnn;omega
  obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hAnn0
  have hΓ:Γ=(dotLin a).ker:=by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      exact LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp ha _ hv)
    · have hdim:=nonzeroForm_ker_finrank (dotLin a) (fun hz=>ha0 (dotLin_injective (by simpa using hz)))
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
      omega
  have ha2:a 2≠0:=by
    intro hz
    have hcentr:(basisE (2:Fin 3):V)∈Γ:=by
      rw [hΓ]
      apply LinearMap.mem_ker.mpr
      change dotProduct a (basisE 2)=0
      simpa [basisE,dotProduct,Fin.sum_univ_three] using hz
    have hh:=old_gamma_plane_central_guard666 R D h2 hcentr
    omega
  let r:V:=basisE 2
  let G:=activeSlice T (Matrix.vecMulVec a r)
  obtain ⟨h5,hA⟩:=old_empty_test_five666 R D a ha0 ha he
  change G.card=5 at h5
  have h3G:(3:Fin 21)∈G:=hA 1 (by decide)
  have h1G:(1:Fin 21)∈G:=hA 0 (by decide)
  have hpt:pointBank a≤activeU T G:=pointBank_le_activeU R.exact a r (oddBasisNZ _)
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have hU5:=pointBank_two_old_extras666 a ha2 (activeU T G) hpt (T.U 3) (T.U 1)
    (activeU_mem T G _ h3G) (activeU_mem T G _ h1G) (hUnz _) (hUnz _)
    (R.oldC_U_point666 0 3 (by decide)) (R.oldC_U_point666 1 1 (by decide))
  let S:=T.reverse.rotate
  have hS:S.BrentExact:=R.exact.reverse.rotate
  have hs:activeSlice S (Matrix.vecMulVec r a)=G:=activeSlice_reverse_rotate_outer T a r
  have hptV:=pointBank_le_activeU hS r a ha0
  rw [hs] at hptV
  have hVnz:=minimal_U_nonzero (exact_minimal21 hS (by simp))
  have hV0:(T.V 1).transpose∈pointBank (basisE (0:Fin 3)):=rankOne_support3_transpose_bank R.exact
    (basisE (oldAxis 1)) (basisE (oppositeAxis 1)) (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.C3 1) 1 (by rw [R.Ceq];decide)
  have hV1:(T.V 3).transpose∈pointBank (basisE (1:Fin 3)):=rankOne_support3_transpose_bank R.exact
    (basisE (oldAxis 0)) (basisE (oppositeAxis 0)) (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.C3 0) 3 (by rw [R.Ceq];decide)
  have hV5:=pointBank_two_old_extras666 r (by simp [r,basisE]) (activeU S G) hptV (S.U 1) (S.U 3)
    (activeU_mem S G _ h1G) (activeU_mem S G _ h3G) (hVnz _) (hVnz _) hV0 hV1
  change 5≤Module.finrank K (activeU T.reverse.rotate G) at hV5
  rw [activeU_reverse_rotate_rank] at hV5
  have hSyl:=native_slice_sylvester R.exact (Matrix.vecMulVec a r)
  dsimp only at hSyl
  rw [outer_range_eq_point a r (oddBasisNZ _),finrank_span_singleton ha0,Fintype.card_fin,mul_one] at hSyl
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3 at hSyl
  omega

#print axioms pointBank_two_old_extras666
#print axioms old_empty_rank_two_small_impossible666
end M3Odd222

