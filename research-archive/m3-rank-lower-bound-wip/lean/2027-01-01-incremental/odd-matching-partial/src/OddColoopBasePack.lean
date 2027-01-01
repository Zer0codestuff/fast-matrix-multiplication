import OddOldEmptyRankPack
import OddBIndependence

/-! Exact source body: OddColoopSelector.lean -/

/-! A coordinate coloop in the literal unknown U bank has a
canonical physical rank-one selector after killing the two old
A-solo coefficients. Its factors are the central V column and W
row of that exact label. No support conclusion is imposed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def unknownUColoop666 (T:Tape) (i:OddN):Prop:=
  ∀v∈(unknownUMap666 T).ker,v i=0

structure ColoopSelector666 (T:Tape) (i:OddN) where
  test : M
  select : ∀j:OddN,T.alpha test j=if j=i then 1 else 0
  AsoloKill : ∀j:Fin 2,T.alpha test (oddAsolo666 j)=0
  outer : test=Matrix.vecMulVec ((T.V i).mulVec (basisE 2)) (wRow T (basisE 2) i)
  qNZ : (T.V i).mulVec (basisE 2)≠0
  pNZ : wRow T (basisE 2) i≠0

theorem oldA_test_solo_nonzero666 (R:NormalOdd666 K) (j:Fin 2):
    R.T.alpha (oldATest666 j) (oddAsolo666 j)≠0:=by
  have hh:oddAsolo666 j∈activeSlice R.T.rotate (oldATest666 j):=by
    change oddAsolo666 j∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))
    rw [R.Aeq]
    fin_cases j <;> decide
  change R.T.rotate.gamma (oldATest666 j) (oddAsolo666 j)≠0
  simpa [activeSlice] using hh

theorem oldA_test_solo_other666 (R:NormalOdd666 K) (j k:Fin 2) (hjk:j≠k):
    R.T.alpha (oldATest666 j) (oddAsolo666 k)=0:=by
  have hh:oddAsolo666 k∉activeSlice R.T.rotate (oldATest666 j):=by
    change oddAsolo666 k∉activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))
    rw [R.Aeq]
    fin_cases j <;> fin_cases k <;> simp_all [oddAsolo666,oddSetsA]
  change R.T.rotate.gamma (oldATest666 j) (oddAsolo666 k)=0
  simpa [activeSlice] using hh

theorem oldA_test_unknown_zero666 (R:NormalOdd666 K) (j:Fin 2) (i:OddN):
    R.T.alpha (oldATest666 j) i=0:=by
  have hh:i.val∉activeSlice R.T.rotate (oldATest666 j):=by
    change i.val∉activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))
    rw [R.Aeq]
    exact unknown_not_A666 _ i.property j
  change R.T.rotate.gamma (oldATest666 j) i=0
  simpa [activeSlice] using hh

set_option maxHeartbeats 1300000 in
theorem unknown_colooop_selector666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (i:OddN) (hi:unknownUColoop666 R.T i):Nonempty (ColoopSelector666 R.T i):=by
  classical
  let T:=R.T
  let z:OddN→K:=Pi.single i 1
  have hz:∀v∈exteriorRelations T oddUnknown666,dotProduct z v=0:=by
    intro v hv
    have hh:=hi v hv
    simpa [z,single_dotProduct] using hh
  obtain ⟨A0,hA0⟩:=exterior_dual_lift T oddUnknown666 z hz
  let c:Fin 2→K:=fun j=>T.alpha A0 (oddAsolo666 j)/T.alpha (oldATest666 j) (oddAsolo666 j)
  let A:=A0-c 0•oldATest666 0-c 1•oldATest666 1
  have he (k:Fin 21):T.alpha A k=T.alpha A0 k-c 0*T.alpha (oldATest666 0) k-c 1*T.alpha (oldATest666 1) k:=by
    change T.alphaLin A k=_
    simp only [A,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.alphaLin_apply]
  have hsel(j:OddN):T.alpha A j=if j=i then 1 else 0:=by
    rw [he,oldA_test_unknown_zero666 R 0 j,oldA_test_unknown_zero666 R 1 j,mul_zero,sub_zero,mul_zero,sub_zero]
    have hh:=hA0 j
    change T.alpha A0 j=z j at hh
    simpa [z,Pi.single_apply] using hh
  have hsolo(j:Fin 2):T.alpha A (oddAsolo666 j)=0:=by
    rw [he]
    fin_cases j
    · change T.alpha A0 (oddAsolo666 0)-c 0*T.alpha (oldATest666 0) (oddAsolo666 0)-c 1*T.alpha (oldATest666 1) (oddAsolo666 0)=0
      rw [oldA_test_solo_other666 R 1 0 (by decide),mul_zero,sub_zero]
      dsimp [c]
      rw [div_mul_cancel₀ _ (show T.alpha (oldATest666 0) (oddAsolo666 0)≠0 from oldA_test_solo_nonzero666 R 0),sub_self]
    · change T.alpha A0 (oddAsolo666 1)-c 0*T.alpha (oldATest666 0) (oddAsolo666 1)-c 1*T.alpha (oldATest666 1) (oddAsolo666 1)=0
      rw [oldA_test_solo_other666 R 0 1 (by decide),mul_zero,sub_zero]
      dsimp [c]
      rw [div_mul_cancel₀ _ (show T.alpha (oldATest666 1) (oddAsolo666 1)≠0 from oldA_test_solo_nonzero666 R 1),sub_self]
  let q:V:=(T.V i).mulVec (basisE 2)
  let p:V:=wRow T (basisE 2) i
  have houter:A=Matrix.vecMulVec q p:=by
    have hs:=central_alpha_native666 R.exact A
    rw [Finset.sum_eq_single i.val (by
      intro k _ hki
      rcases oddUnknown_coverage666 k with hN|hB|hC|h6|h7
      · have hk:T.alpha A k=0:=by
          have hh:=hsel ⟨k,hN⟩
          simpa [show (⟨k,hN⟩:OddN)≠i from fun he=>hki (congrArg Subtype.val he)] using hh
        rw [hk,zero_smul]
      · rw [(D.Wrow k).mpr hB,Matrix.vecMulVec_zero,smul_zero]
      · rw [(D.Vcol k).mpr hC,Matrix.zero_vecMulVec,smul_zero]
      · subst k;rw [show T.alpha A 6=0 from hsolo 0,zero_smul]
      · subst k;rw [show T.alpha A 7=0 from hsolo 1,zero_smul]) (by simp)] at hs
    have hi1:T.alpha A i=1:=by simpa using hsel i
    rw [hi1,one_smul] at hs
    exact hs.symm
  have hq:q≠0:=by
    intro he
    have hz:T.alpha A i=0:=by rw [houter,he,Matrix.zero_vecMulVec,←T.alphaLin_apply,map_zero];rfl
    have hi1:T.alpha A i=1:=by simpa using hsel i
    exact one_ne_zero (hi1.symm.trans hz)
  have hp:p≠0:=by
    intro he
    have hz:T.alpha A i=0:=by rw [houter,he,Matrix.vecMulVec_zero,←T.alphaLin_apply,map_zero];rfl
    have hi1:T.alpha A i=1:=by simpa using hsel i
    exact one_ne_zero (hi1.symm.trans hz)
  exact ⟨⟨A,hsel,hsolo,houter,hq,hp⟩⟩

#print axioms unknown_colooop_selector666
end M3Odd222


/-! Exact source body: OddColoopDualBanks.lean -/

/-! Exact dual selectors on the two known six-label literal banks,
and the central nonzero coordinate of an old-empty coloop. The
C-solo coefficients vanish by the directed native product identity. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem independent_literal_alpha_selector666 (T:Tape) (J:Finset (Fin 21))
    (hli:LinearIndependent K (fun i:{i // i∈J}=>T.U i.val))
    (i:Fin 21) (hi:i∈J):
    ∃A:M,T.alpha A i=1∧∀j∈J,j≠i→T.alpha A j=0:=by
  obtain ⟨A,hA,hrest⟩:=exterior_coordinate_selector T J ⟨i,hi⟩ (by
    intro v hv
    have hh:∑j:{i // i∈J},v j•T.U j=0:=LinearMap.mem_ker.mp hv
    exact Fintype.linearIndependent_iff.mp hli v hh ⟨i,hi⟩)
  exact ⟨A,hA,fun j hj hne=>hrest ⟨j,hj⟩ (fun h=>hne (congrArg Subtype.val h))⟩

theorem oldB_W_independent666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    LinearIndependent K (fun i:{i // i∈oddBunion}=>R.T.W i.val):=by
  have hz:wRow R.T (basisE 2) (12:Fin 21)≠0:=fun he=>(by decide : (12:Fin 21)∉oddBunion) ((D.Wrow 12).mp he)
  exact oldB_exterior_subset_W_independent666 R oddBunion
    (fun j=>by fin_cases j <;> decide) (fun i hi=>(D.Wrow i).mpr hi) 12 hz oddBunion (Finset.subset_insert _ _)

theorem oldC_V_independent666 (R:NormalOdd666 K):
    LinearIndependent K (fun i:{i // i∈oddCunion}=>R.T.V i.val):=by
  classical
  let S:=R.T.reverse.rotate
  have hS:S.BrentExact:=R.exact.reverse.rotate
  have hs(j:Fin 2):activeSlice S (Matrix.vecMulVec (basisE (oppositeAxis j)) (basisE (oldAxis j)))=oddSetsC j:=
    (activeSlice_reverse_rotate_outer R.T _ _).trans (R.Ceq j)
  let H:=activeU S oddCunion
  have hp(j:Fin 2):pointBank (Q:=Fin 3) (basisE (oppositeAxis j):V)≤H:=by
    have hh:=rankOne_support3_bank hS (basisE (oppositeAxis j)) (basisE (oldAxis j))
      (oddBasisNZ _) (oddBasisNZ _) (by simp) (by rw [hs];exact oddSetsC_card _)
    rw [hs] at hh
    rw [←hh]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem S _ i (by
      fin_cases j
      · exact Finset.mem_union_left _ i.property
      · exact Finset.mem_union_right _ i.property)
  have hn:(K∙(basisE (oppositeAxis 0):V))≠K∙basisE (oppositeAxis 1):=by
    intro he
    exact oddBasisDistinct (K:=K) (oppositeAxis 0) (oppositeAxis 1) (by decide)
      (by rw [←he];exact Submodule.mem_span_singleton_self _)
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE (oppositeAxis 0):V) (basisE (oppositeAxis 1))
    (oddBasisNZ _) (oddBasisNZ _) hn
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) (basisE (oppositeAxis 0):V))
    (pointBank (Q:=Fin 3) (basisE (oppositeAxis 1):V))
  rw [hd.eq_bot,finrank_bot,pointBank_finrank _ (oddBasisNZ _),pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin] at hh
  have hlo:=Submodule.finrank_mono (sup_le (hp 0) (hp 1))
  have h6:6≤Module.finrank K H:=by omega
  have hli:LinearIndependent K (fun i:{i // i∈oddCunion}=>S.U i.val):=by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card {i // i∈oddCunion}≤Module.finrank K H
    rw [Fintype.card_coe,show oddCunion.card=6 from by decide]
    exact h6
  apply LinearIndependent.of_comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  exact hli

theorem oldempty_col_q_central666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (i:OddN)
    (hi:i.val∈oldEmpty666 R.T):((R.T.V i).mulVec (basisE 2)) 2≠0:=by
  have hh:oddBetaRow666 R.T i 0=0∧oddBetaRow666 R.T i 1=0:=(Finset.mem_filter.mp hi).2
  have hβnz:oddBetaRow666 R.T i≠0:=fun he=>Finset.disjoint_left.mp
    (by decide : Disjoint oddUnknown666 oddAunion) i.property ((D.Vrow i).mp he)
  have he:oddBetaRow666 R.T i 2=((R.T.V i).mulVec (basisE 2)) 2:=by
    change (Matrix.vecMul (basisE 2) (R.T.V i)) 2=((R.T.V i).mulVec (basisE 2)) 2
    simp [Matrix.vecMul,Matrix.mulVec,dotProduct,basisE,Fin.sum_univ_three]
  intro hz
  apply hβnz
  funext k
  fin_cases k
  · exact hh.1
  · exact hh.2
  · exact he.trans hz

theorem coloop_trace_eval666 (T:Tape) (i:OddN) (A:ColoopSelector666 T i) (v:OddN→K):
    traceLinearMap A.test (unknownUMap666 T v)=v i:=by
  have he:=LinearMap.congr_fun (LinearMap.congr_fun (betaRestrict_in_bank_dual T.rotate.rotate oddUnknown666) A.test) v
  change dotProduct (exteriorAlpha T oddUnknown666 A.test) v=tracePairLin A.test (unknownUMap666 T v) at he
  change tracePairLin A.test (unknownUMap666 T v)=v i
  rw [←he]
  have hsel:exteriorAlpha T oddUnknown666 A.test=Pi.single i (1:K):=by
    funext j
    change T.alpha A.test j.val= (Pi.single i (1:K):OddN→K) j
    rw [A.select j]
    simp [Pi.single_apply,eq_comm]
  rw [hsel]
  simp [single_dotProduct]

theorem oldempty_Csolo_kill666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (i:OddN)
    (hi:i.val∈oldEmpty666 R.T) (A:ColoopSelector666 R.T i) (j:Fin 2):
    R.T.alpha A.test (oddCsolo666 j)=0:=by
  classical
  let T:=R.T
  let k:=flipOld666 j
  have he:flipOld666 k=j:=flipOld_involutive666 j
  have hβ:oddBetaRow666 T (oddCsolo666 j) (oldAxis k)≠0:=by
    have hh:=old_Csolo_beta_nonzero666 R D k
    rwa [he] at hh
  have hnot:oddCsolo666 j∉oddBunion:=by fin_cases j <;> decide
  have hp:wRow T (basisE 2) (oddCsolo666 j)≠0:=fun hz=>hnot ((D.Wrow _).mp hz)
  obtain ⟨p,hp'⟩:=M3Pointcap.exists_nonzero_coord hp
  let a:V:=basisE p
  have ha:dotProduct (wRow T (basisE 2) (oddCsolo666 j)) a≠0:=by simpa [a,basisE,dotProduct] using hp'
  have hb:unknownBeta666 T k i=0:=by
    have hh:oddBetaRow666 T i 0=0∧oddBetaRow666 T i 1=0:=(Finset.mem_filter.mp hi).2
    fin_cases j
    · exact hh.2
    · exact hh.1
  let v:=unknownBeta666 T k*unknownGamma666 T a
  let c:K:=-(oddBetaRow666 T (oddCsolo666 j) (oldAxis k)*dotProduct (wRow T (basisE 2) (oddCsolo666 j)) a)
  have hv:unknownUMap666 T v=c•T.U (oddCsolo666 j):=by
    have hh:=directed_native_sum666 R D k a
    rwa [he] at hh
  have htrace:=coloop_trace_eval666 T i A v
  rw [hv,map_smul] at htrace
  have hv0:v i=0:=by change unknownBeta666 T k i*unknownGamma666 T a i=0;rw [hb,zero_mul]
  rw [hv0] at htrace
  change c*T.alpha A.test (oddCsolo666 j)=0 at htrace
  exact (mul_eq_zero.mp htrace).resolve_left (neg_ne_zero.mpr (mul_ne_zero hβ ha))

#print axioms independent_literal_alpha_selector666
#print axioms oldB_W_independent666
#print axioms oldC_V_independent666
#print axioms coloop_trace_eval666
#print axioms oldempty_Csolo_kill666
end M3Odd222


/-! Exact source body: OddColoopSupportProjection.lean -/

/-! Native projected sandwiches give exact known-label annihilation
for a canonical old-empty coloop selector. AB terms vanish because
its central physical column is outside the old plane. Any active AC
term requires the selector's row to be its precise old axis. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddAB666:Finset (Fin 21):={0,2}
def oddAC666:Finset (Fin 21):={1,3}
def oddBC666:Finset (Fin 21):={4,5}

theorem isolated_sum_term_mem666 {X:Type*} [AddCommGroup X] [Module K X]
    (P:Submodule K X) (v:Fin 21→X) (i:Fin 21)
    (hs:(∑j,v j)∈P) (hother:∀j,j≠i→v j∈P):v i∈P:=by
  classical
  have hrest:(∑j∈Finset.univ.erase i,v j)∈P:=Submodule.sum_mem _ (fun j hj=>hother j (Finset.mem_erase.mp hj).1)
  have he:=Finset.sum_erase_add (Finset.univ:Finset (Fin 21)) v (Finset.mem_univ i)
  rw [←he] at hs
  have hh:=Submodule.sub_mem P hs hrest
  simpa [add_sub_cancel_left] using hh

set_option maxHeartbeats 1300000 in
theorem oldempty_AB_kill666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (i:OddN)
    (hi:i.val∈oldEmpty666 R.T) (A:ColoopSelector666 R.T i) (j:Fin 21) (hj:j∈oddAB666):
    R.T.alpha A.test j=0:=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  let q:V:=(T.V i).mulVec r
  let p:V:=wRow T r i
  have hjB:j∈oddBunion:=by fin_cases j <;> simp [oddAB666,oddBunion,oddSetsB] at hj ⊢
  have hjA:j∈oddAunion:=by fin_cases j <;> simp [oddAB666,oddAunion,oddSetsA] at hj ⊢
  have hjC:j∉oddCunion:=by fin_cases j <;> simp [oddAB666,oddCunion,oddSetsC] at hj ⊢
  obtain ⟨C,hC,hCrest⟩:=independent_literal_alpha_selector666 T.rotate.rotate oddBunion (oldB_W_independent666 R D) j hjB
  have hγ:T.gamma C j=1:=hC
  have hγ' (k:Fin 21) (hk:k∈oddBunion) (hne:k≠j):T.gamma C k=0:=hCrest k hk hne
  let z:Fin 21→V:=fun k=>(T.gamma C k*T.alpha A.test k)•((T.V k).mulVec r)
  have hsum:∑k:Fin 21,z k=(A.test*C).mulVec r:=by
    have hh:=congrArg (rightApply r) (R.exact.rotate.mul_cycleCB A.test C)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh
  have hnative:(A.test*C).mulVec r∈K∙q:=by
    rw [A.outer,←Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem (K∙q) _ (Submodule.mem_span_singleton_self q)
  have hs:(∑k:Fin 21,z k)∈K∙q:=hsum.symm ▸ hnative
  have hrest(k:Fin 21) (hne:k≠j):z k∈K∙q:=by
    rcases oddUnknown_coverage666 k with hN|hB|hC|h6|h7
    · by_cases hk:k=i.val
      · subst k
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · have hz:T.alpha A.test k=0:=by
          have hh:=A.select ⟨k,hN⟩
          simpa [show (⟨k,hN⟩:OddN)≠i from fun he=>hk (congrArg Subtype.val he)] using hh
        simp [z,hz]
    · simp [z,hγ' k hB hne]
    · simp [z,show (T.V k).mulVec r=0 from (D.Vcol k).mpr hC]
    · subst k
      simp [z,show T.alpha A.test 6=0 from A.AsoloKill 0]
    · subst k
      simp [z,show T.alpha A.test 7=0 from A.AsoloKill 1]
  have hterm:=isolated_sum_term_mem666 (K∙q) z j hs hrest
  change (T.gamma C j*T.alpha A.test j)•((T.V j).mulVec r)∈K∙q at hterm
  rw [hγ,one_mul] at hterm
  by_contra hα
  have hvec:(T.V j).mulVec r∈K∙q:=(Submodule.smul_mem_iff _ hα).mp hterm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hvec
  have hrow:((T.V j).mulVec r) 2=0:=by
    have hz:=congrFun ((D.Vrow j).mpr hjA) (2:Fin 3)
    change (Matrix.vecMul (basisE 2) (T.V j)) 2=0 at hz
    simpa [Matrix.vecMul,Matrix.mulVec,dotProduct,r,basisE,Fin.sum_univ_three] using hz
  have hcq:=congrFun hc (2:Fin 3)
  rw [hrow,Pi.smul_apply,smul_eq_mul] at hcq
  have hc0:c=0:=(mul_eq_zero.mp hcq).resolve_right (oldempty_col_q_central666 R D i hi)
  have hzero:(T.V j).mulVec r=0:=by rw [←hc,hc0,zero_smul]
  exact hjC ((D.Vcol j).mp hzero)

set_option maxHeartbeats 1300000 in
theorem active_AC_row_constraint666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (i:OddN)
    (A:ColoopSelector666 R.T i) (j:Fin 21) (hj:j∈oddAC666) (h:Fin 2) (hjA:j∈oddSetsA h)
    (hα:R.T.alpha A.test j≠0):
    wRow R.T (basisE 2) i∈K∙(basisE (oppositeAxis h):V):=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  let q:V:=(T.V i).mulVec r
  let p:V:=wRow T r i
  have hjC:j∈oddCunion:=by fin_cases j <;> simp [oddAC666,oddCunion,oddSetsC] at hj ⊢
  have hjB:j∉oddBunion:=by fin_cases j <;> simp [oddAC666,oddBunion,oddSetsB] at hj ⊢
  obtain ⟨B,hB,hBrest⟩:=independent_literal_alpha_selector666 T.rotate oddCunion (oldC_V_independent666 R) j hjC
  have hβ:T.beta B j=1:=hB
  have hβ' (k:Fin 21) (hk:k∈oddCunion) (hne:k≠j):T.beta B k=0:=hBrest k hk hne
  let z:Fin 21→V:=fun k=>(T.alpha A.test k*T.beta B k)•wRow T r k
  have hsum:∑k:Fin 21,z k=Matrix.vecMul r (B*A.test):=by
    have hh:=congrArg (leftApply r) (R.exact.mul_eq A.test B)
    rw [map_sum] at hh
    simp only [map_smul,leftApply_eq_vecMul] at hh
    exact hh
  have hnative:Matrix.vecMul r (B*A.test)∈K∙p:=by
    rw [A.outer,←Matrix.vecMul_vecMul,Matrix.vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hs:(∑k:Fin 21,z k)∈K∙p:=hsum.symm ▸ hnative
  have hrest(k:Fin 21) (hne:k≠j):z k∈K∙p:=by
    rcases oddUnknown_coverage666 k with hN|hB|hC|h6|h7
    · by_cases hk:k=i.val
      · subst k
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · have hz:T.alpha A.test k=0:=by
          have hh:=A.select ⟨k,hN⟩
          simpa [show (⟨k,hN⟩:OddN)≠i from fun he=>hk (congrArg Subtype.val he)] using hh
        simp [z,hz]
    · simp [z,show wRow T r k=0 from (D.Wrow k).mpr hB]
    · simp [z,hβ' k hC hne]
    · subst k;simp [z,show T.alpha A.test 6=0 from A.AsoloKill 0]
    · subst k;simp [z,show T.alpha A.test 7=0 from A.AsoloKill 1]
  have hterm:=isolated_sum_term_mem666 (K∙p) z j hs hrest
  change (T.alpha A.test j*T.beta B j)•wRow T r j∈K∙p at hterm
  rw [hβ,mul_one] at hterm
  have hrow:wRow T r j∈K∙p:=(Submodule.smul_mem_iff _ hα).mp hterm
  obtain ⟨w,hw⟩:=atom_held_right_dyad R.exact.rotate (basisE (oldAxis h)) (basisE (oppositeAxis h))
    (oddBasisNZ _) (oddBasisNZ _) (R.A3 h) j (by change j∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis h)) (basisE (oppositeAxis h)));rw [R.Aeq];exact hjA)
  have hh:wRow T r j∈K∙(basisE (oppositeAxis h):V):=by
    rw [wRow_outer _ _ _ _ _ hw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hn:wRow T r j≠0:=fun hz=>hjB ((D.Wrow j).mp hz)
  exact common_nonzero_line _ p _ hn hrow hh

#print axioms isolated_sum_term_mem666
#print axioms oldempty_AB_kill666
#print axioms active_AC_row_constraint666
end M3Odd222

