import OddResidualFramePack
import NormalGeometry
import LiteralLineCapacity
import LiteralFiveCapacity

/-! Exact source body: OddOldZeroSolo.lean -/

/-! If an old B-solo has both old central beta coordinates zero,
the rank-one A test of central row annihilates the entire literal
residual U bank. Its two-test union with the corresponding old A
station has at most eight labels and forces the forbidden companion
A-solo physical row. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem trace_outer_outer666 (q p a b:V):
    traceLinearMap (Matrix.vecMulVec q p) (Matrix.vecMulVec a b)=
      dotProduct p a*dotProduct b q:=by
  rw [trace_outer_normal,Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul]

def centralAtest666 (j:Fin 2):M:=Matrix.vecMulVec (basisE (oppositeAxis j)) (basisE 2)

theorem old_zero_solo_residual_ann666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (F:∀j:Fin 2,OddBFrame666 R j) (j:Fin 2)
    (hli:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val))
    (hown:R.T.beta (newBtest666 j) (oddBsolo666 j)=0)
    (hcross:R.T.beta (newBtest666 (flipOld666 j)) (oddBsolo666 j)=0):
    activeU R.T (oldResidual666 R.T)≤(traceLinearMap (centralAtest666 j)).ker:=by
  classical
  let f:=traceLinearMap (centralAtest666 (K:=K) j)
  have hc:∀k∈(Finset.univ:Finset (Fin 2)),oldResidualCorrectionBank666 R.T k≤f.ker:=by
    intro k _
    rw [(F k).correction_space_eq D]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      apply LinearMap.mem_ker.mpr
      change traceLinearMap (centralAtest666 j) ((F k).ownCorrection l)=0
      rw [centralAtest666,OddBFrame666.ownCorrection,trace_outer_outer666]
      by_cases hk:k=j
      · subst k
        fin_cases l
        · change dotProduct (basisE 2) ((F j).normalizedCol 0)*dotProduct (basisE 2-(F j).ratio 0•basisE (oppositeAxis j)) (basisE (oppositeAxis j))=0
          rw [(F j).ratio_AB_zero D]
          fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct,Fin.sum_univ_three]
        · change dotProduct (basisE 2) ((F j).normalizedCol 1)*dotProduct (basisE 2-(F j).ratio 1•basisE (oppositeAxis j)) (basisE (oppositeAxis j))=0
          obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ((F j).col_BC_point)
          rw [←hc]
          have hz:dotProduct (basisE 2:V) (c•basisE (oldAxis (flipOld666 j)))=0:=by
            fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
          rw [hz,zero_mul]
        · change dotProduct (basisE 2) ((F j).normalizedCol 2)*dotProduct (basisE 2-(F j).ratio 2•basisE (oppositeAxis j)) (basisE (oppositeAxis j))=0
          have hz:(F j).ratio 2=0:=by rw [OddBFrame666.ratio,oddBindex_solo666,hown,zero_div]
          rw [hz]
          fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct,Fin.sum_univ_three]
      · have hk':k=flipOld666 j:=by fin_cases j <;> fin_cases k <;> first | contradiction | rfl
        subst k
        have hz:dotProduct (basisE 2-(F (flipOld666 j)).ratio l•basisE (oppositeAxis (flipOld666 j))) (basisE (oppositeAxis j):V)=0:=by
          fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        rw [hz,mul_zero]
    · by_cases hk:k=j
      · subst k
        by_cases he:(F j).crossCoeff=0
        · rw [OddBFrame666.crossSpace,if_pos he];exact bot_le
        · rw [OddBFrame666.crossSpace,if_neg he]
          apply (Submodule.span_singleton_le_iff_mem _ _).mpr
          apply LinearMap.mem_ker.mpr
          change traceLinearMap (centralAtest666 j) (R.T.U (oddBsolo666 (flipOld666 j)))=0
          rw [←oddBindex_solo666,(F (flipOld666 j)).Ueq,centralAtest666,trace_outer_outer666]
          have hz:dotProduct (basisE (oppositeAxis (flipOld666 j)):V) (basisE (oppositeAxis j))=0:=by fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct]
          rw [hz,mul_zero]
      · have hk':k=flipOld666 j:=by fin_cases j <;> fin_cases k <;> first | contradiction | rfl
        subst k
        have hz:(F (flipOld666 j)).crossCoeff=0:=by
          unfold OddBFrame666.crossCoeff
          have he:flipOld666 (flipOld666 j)=j:=by fin_cases j <;> rfl
          rwa [he]
        rw [OddBFrame666.crossSpace,if_pos hz]
        exact bot_le
  rw [old_residual_U_correction_union666 R D hli]
  exact sup_le (hc 0 (Finset.mem_univ _)) (hc 1 (Finset.mem_univ _))

theorem central_A_union_support666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (F:∀j:Fin 2,OddBFrame666 R j) (j:Fin 2)
    (hann:activeU R.T (oldResidual666 R.T)≤(traceLinearMap (centralAtest666 j)).ker):
    oddSetsA (flipOld666 j)∪activeSlice R.T.rotate (centralAtest666 j)⊆
      oddSetsA (flipOld666 j)∪{oddBsolo666 j,oddAsolo666 j}∪oldEmpty666 R.T:=by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with hA|hnew
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hA)
  · have hα:R.T.alpha (centralAtest666 j) i≠0:=by
      change R.T.rotate.gamma (centralAtest666 j) i≠0
      simpa [activeSlice] using hnew
    rcases oddUnknown_coverage666 i with hN|hB|hC|h6|h7
    · by_cases he:i∈oldEmpty666 R.T
      · exact Finset.mem_union_right _ he
      · exact False.elim (hα (LinearMap.mem_ker.mp (hann (activeU_mem R.T _ i
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hN,he⟩))))))
    · by_cases hB':i∈oddSetsB j
      · obtain ⟨k,hk⟩:=oddBindex_cover666 j i hB'
        subst i
        fin_cases k
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by fin_cases j <;> decide))
        · have hi:oddBindex666 j 1∈oddSetsC (flipOld666 j):=by fin_cases j <;> decide
          exact False.elim (hα (alpha_zero_point666 (basisE (oldAxis (flipOld666 j))) (basisE (oppositeAxis j)) (basisE 2) _
            (R.oldC_U_point666 _ _ hi) (by fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct])))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl (oddBindex_solo666 j))))
      · have ho:i∈oddSetsB (flipOld666 j):=by fin_cases j <;> rcases Finset.mem_union.mp hB with hh|hh <;> first | exact hh | exact False.elim (hB' hh)
        obtain ⟨k,hk⟩:=oddBindex_cover666 (flipOld666 j) i ho
        subst i
        apply False.elim (hα ?_)
        change traceLinearMap (centralAtest666 j) (R.T.U (oddBindex666 (flipOld666 j) k))=0
        rw [(F (flipOld666 j)).Ueq,centralAtest666,trace_outer_outer666]
        have hz:dotProduct (basisE (oppositeAxis (flipOld666 j)):V) (basisE (oppositeAxis j))=0:=by fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct]
        rw [hz,mul_zero]
    · obtain ⟨k,hk⟩:∃k:Fin 2,i∈oddSetsC k:=by
        rcases Finset.mem_union.mp hC with h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      exact False.elim (hα (alpha_zero_point666 (basisE (oldAxis k)) (basisE (oppositeAxis j)) (basisE 2) i
        (R.oldC_U_point666 k i hk) (by fin_cases k <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct])))
    · subst i
      exact Finset.mem_union_left _ (by fin_cases j <;> decide)
    · subst i
      exact Finset.mem_union_left _ (by fin_cases j <;> decide)

#print axioms old_zero_solo_residual_ann666
#print axioms central_A_union_support666
end M3Odd222


/-! Exact source body: OddOldZeroSoloTerminal.lean -/

/-! The exact oldempty d2/e3 zero-solo terminal. Only the original
eight-label common-column support geometry is used; its residual
rowpoint is forced to be inconsistent with a literal old A-solo. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem common_col_union_min_eight666 {T:Tape} (h:T.BrentExact)
    (a r s:V) (ha:a≠0) (hli:LinearIndependent K (![r,s]:Fin 2→V))
    (G:Finset (Fin 21)) (hG:G=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s))
    (hpoint:pointBank a≤activeU T G):8≤G.card:=by
  classical
  have hrow:=common_col_union_rowbank666 h a r s ha G hG
  have hd:Module.finrank K (Submodule.span K ({r,s}:Set V))=2:=by
    rw [←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
  have hV6:=Submodule.finrank_mono hrow
  rw [rowOnlyBank_finrank,Fintype.card_fin,hd] at hV6
  have hG6:6≤G.card:=hV6.trans (show Module.finrank K (activeV T G)≤G.card from activeU_cap_card730 T.rotate G)
  have hs:=common_col_union_rank_syl666 h a r s ha G hG (Finset.card_pos.mp (by omega))
  by_contra! hsmall
  have hU:Module.finrank K (activeU T G)≤4:=by omega
  have hc:=fullpointU_four666 h a ha (activeU T G) hpoint hU G (fun i hi=>activeU_mem T G i hi)
  omega

set_option maxHeartbeats 800000 in
theorem old_empty_zero_Bsolo_terminal666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (F:∀j:Fin 2,OddBFrame666 R j) (j:Fin 2) (he:(oldEmpty666 R.T).card=3)
    (hli:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val))
    (hown:R.T.beta (newBtest666 j) (oddBsolo666 j)=0)
    (hcross:R.T.beta (newBtest666 (flipOld666 j)) (oddBsolo666 j)=0):False:=by
  classical
  let T:=R.T.rotate
  let a:V:=basisE (oppositeAxis j)
  let r:V:=basisE (oldAxis j)
  let s:V:=basisE 2
  let G:=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s)
  have hG:G=oddSetsA (flipOld666 j)∪activeSlice T (centralAtest666 j):=by
    have ha:oldAxis (flipOld666 j)=oppositeAxis j:=by fin_cases j <;> rfl
    have hr:oppositeAxis (flipOld666 j)=oldAxis j:=by fin_cases j <;> rfl
    change activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oppositeAxis j)) (basisE (oldAxis j)))∪
      activeSlice T (centralAtest666 j)=_
    rw [←ha,←hr,R.Aeq]
  have hsub:=central_A_union_support666 R D F j (old_zero_solo_residual_ann666 R D F j hli hown hcross)
  rw [←hG] at hsub
  have hcap:=Finset.card_le_card hsub
  have hc1:=Finset.card_union_le (oddSetsA (flipOld666 j)) ({oddBsolo666 j,oddAsolo666 j}:Finset (Fin 21))
  have hc2:=Finset.card_union_le (oddSetsA (flipOld666 j)∪{oddBsolo666 j,oddAsolo666 j}) (oldEmpty666 R.T)
  have hc:({oddBsolo666 j,oddAsolo666 j}:Finset (Fin 21)).card=2:=by fin_cases j <;> decide
  rw [oddSetsA_card,hc] at hc1
  rw [he] at hc2
  have hG8:G.card≤8:=by omega
  have hpoint:pointBank a≤activeU T G:=(pointBank_le_activeU R.exact.rotate a r (oddBasisNZ _)).trans (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T G _ (Finset.mem_union_left _ i.property))
  have hrli:LinearIndependent K (![r,s]:Fin 2→V):=by
    apply linearIndependent_fin2.mpr
    refine ⟨oddBasisNZ _,fun c hc=>?_⟩
    change c•s=r at hc
    exact oddBasisDistinct (K:=K) (oldAxis j) 2 (by fin_cases j <;> decide) (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)
  have hlow:=common_col_union_min_eight666 R.exact.rotate a r s (oddBasisNZ _) hrli G rfl hpoint
  have h8:G.card=8:=by omega
  have hs:oddAsolo666 j∈G:=by
    by_contra hn
    have hh:G⊆oddSetsA (flipOld666 j)∪{oddBsolo666 j}∪oldEmpty666 R.T:=by
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with hL|hR
      · rcases Finset.mem_union.mp hL with hA|hPair
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hA)
        · rcases Finset.mem_insert.mp hPair with hB|hSolo
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hB))
          · exact False.elim (hn ((Finset.mem_singleton.mp hSolo) ▸ hi))
      · exact Finset.mem_union_right _ hR
    have h1:=Finset.card_le_card hh
    have h2:=Finset.card_union_le (oddSetsA (flipOld666 j)) ({oddBsolo666 j}:Finset (Fin 21))
    have h3:=Finset.card_union_le (oddSetsA (flipOld666 j)∪{oddBsolo666 j}) (oldEmpty666 R.T)
    rw [oddSetsA_card,Finset.card_singleton] at h2
    rw [he] at h3
    omega
  have hplane:=common_col_union_rowplane666 R.exact.rotate a r s (oddBasisNZ _) hrli G h8 rfl hpoint
  have hmem:R.T.W (oddAsolo666 j)∈rowOnlyBank (Submodule.span K ({r,s}:Set V)):=by
    rw [←hplane]
    exact Submodule.subset_span ⟨⟨_,hs⟩,rfl⟩
  have hsA:oddAsolo666 j∈oddSetsA j:=by fin_cases j <;> decide
  obtain ⟨w,hw⟩:=atom_held_right_dyad R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (R.A3 j) (oddAsolo666 j) (by change oddAsolo666 j∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)));rwa [R.Aeq])
  change R.T.W (oddAsolo666 j)=Matrix.vecMulVec w (basisE (oppositeAxis j)) at hw
  have hw0:w=0:=by
    funext p
    have hp:(fun q=>R.T.W (oddAsolo666 j) p q)∈Submodule.span K ({r,s}:Set V):=hmem p
    obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp hp
    have hval:=congrFun hcd (oppositeAxis j)
    change (c•r+d•s) (oppositeAxis j)=R.T.W (oddAsolo666 j) p (oppositeAxis j) at hval
    rw [hw,Matrix.vecMulVec_apply] at hval
    fin_cases j <;> simpa [r,s,basisE,oldAxis,oppositeAxis] using hval.symm
  exact minimal_U_nonzero (exact_minimal21 R.exact.rotate.rotate (by simp)) (oddAsolo666 j)
    (by change R.T.W (oddAsolo666 j)=0;rw [hw,hw0,Matrix.zero_vecMulVec])

#print axioms common_col_union_min_eight666
#print axioms old_empty_zero_Bsolo_terminal666
end M3Odd222


/-! Exact source body: OddOldD2E3OneCross.lean -/

/-! A one-cross correction space of dimension four intersects the
opposite, own-only space in dimension two. If the own B-solo old
coordinate is nonzero, projection to its own old row has rank two.
The entire intersection is then the projection kernel, forcing the
opposite B-solo into its own correction space with zero central
column, contradicting injectivity of that evaluation. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddBFrame666
variable {R:NormalOdd666 K} {j:Fin 2} (F:OddBFrame666 R j)

theorem own_row_projection (k:Fin 3):
    (F.ownCorrection k).mulVec (basisE (oppositeAxis j))=(-F.ratio k)•F.normalizedCol k:=by
  rw [ownCorrection,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
  have hz:dotProduct (basisE 2-F.ratio k•basisE (oppositeAxis j)) (basisE (oppositeAxis j):V)=-F.ratio k:=by
    fin_cases j <;> simp [oldAxis,oppositeAxis,flipOld666,basisE,dotProduct,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [hz]

theorem normalized_pair_independent:
    LinearIndependent K (![F.normalizedCol 1,F.normalizedCol 2]:Fin 2→V):=by
  let e:Fin 2→Fin 3:=![1,2]
  have h:Function.Injective e:=by decide
  convert F.normalizedCols_independent.comp e h using 1
  funext k;fin_cases k <;> rfl

theorem own_rank_projection_two (D:OddSixAxes666 R) (hsolo:F.ratio 2≠0):
    2≤Module.finrank K ((oldResidualCorrectionBank666 R.T j).map (rightApply (basisE (oppositeAxis j)))):=by
  let L:=(oldResidualCorrectionBank666 R.T j).map (rightApply (basisE (oppositeAxis j)))
  have hp(k:Fin 3) (hk:F.ratio k≠0):F.normalizedCol k∈L:=by
    have hm:F.ownCorrection k∈oldResidualCorrectionBank666 R.T j:=by
      rw [F.correction_space_eq D]
      exact (show F.ownSpace≤F.ownSpace⊔F.crossSpace from le_sup_left) (Submodule.subset_span ⟨k,rfl⟩)
    have hh:(F.ownCorrection k).mulVec (basisE (oppositeAxis j))∈L:=⟨F.ownCorrection k,hm,rfl⟩
    rw [F.own_row_projection] at hh
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr hk)).mp hh
  have hsub:Submodule.span K (Set.range (![F.normalizedCol 1,F.normalizedCol 2]:Fin 2→V))≤L:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    fin_cases k
    · exact hp 1 (F.ratio_BC_nonzero D)
    · exact hp 2 hsolo
  have hd:=Submodule.finrank_mono hsub
  rw [finrank_span_eq_card F.normalized_pair_independent,Fintype.card_fin] at hd
  exact hd

end OddBFrame666

set_option maxHeartbeats 1000000 in
theorem old_empty_one_cross_own_zero666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (F:∀j:Fin 2,OddBFrame666 R j) (j:Fin 2)
    (hli:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val))
    (h5:Module.finrank K (activeU R.T (oldResidual666 R.T))=5)
    (hj:(F j).crossCoeff≠0) (ho:(F (flipOld666 j)).crossCoeff=0):
    R.T.beta (newBtest666 j) (oddBsolo666 j)=0:=by
  classical
  by_contra hn
  let o:=flipOld666 j
  let Sj:=oldResidualCorrectionBank666 R.T j
  let So:=oldResidualCorrectionBank666 R.T o
  let f:M→ₗ[K]V:=rightApply (basisE (oppositeAxis j))
  let g:=f.domRestrict Sj
  let L:=Sj⊓So
  let H:=Sj⊓f.ker
  have hJ:Module.finrank K Sj=4:=by
    rw [show Sj=oldResidualCorrectionBank666 R.T j from rfl,(F j).correction_rank D,if_neg hj]
  have hO:Module.finrank K So=3:=by
    rw [show So=oldResidualCorrectionBank666 R.T o from rfl,(F o).correction_rank D,if_pos ho]
  have hsup:Sj⊔So=activeU R.T (oldResidual666 R.T):=by
    rw [old_residual_U_correction_union666 R D hli]
    fin_cases j
    · rfl
    · exact sup_comm _ _
  have hL:=Submodule.finrank_sup_add_finrank_inf_eq Sj So
  rw [hsup,h5,hJ,hO] at hL
  have hL2:Module.finrank K L=2:=by change 5+Module.finrank K L=4+3 at hL;omega
  have hOown:So=(F o).ownSpace:=by
    rw [show So=oldResidualCorrectionBank666 R.T o from rfl,(F o).correction_space_eq D,OddBFrame666.crossSpace,if_pos ho,sup_bot_eq]
  have hOf:So≤f.ker:=by
    rw [hOown]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((F o).ownCorrection k).mulVec (basisE (oppositeAxis j))=0
    rw [OddBFrame666.ownCorrection,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    have hz:dotProduct (basisE 2-(F o).ratio k•basisE (oppositeAxis o)) (basisE (oppositeAxis j):V)=0:=by
      fin_cases j <;> simp [o,flipOld666,oldAxis,oppositeAxis,basisE,dotProduct,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [hz,zero_smul]
  have hLH:L≤H:=inf_le_inf_left _ hOf
  have hratio:(F j).ratio 2≠0:=by
    rw [OddBFrame666.ratio,oddBindex_solo666]
    exact div_ne_zero hn ((F j).coeffNZ 2)
  have hlo:2≤Module.finrank K (Sj.map f):=(F j).own_rank_projection_two D hratio
  have hr:g.range=Sj.map f:=by
    ext x
    constructor
    · rintro ⟨v,rfl⟩;exact ⟨v.val,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩;exact ⟨⟨v,hv⟩,rfl⟩
  have hk:g.ker.map Sj.subtype=H:=by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨v.property,hv⟩
    · intro hx;exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have hkd:Module.finrank K g.ker=Module.finrank K H:=by
    rw [←hk]
    exact (Submodule.equivMapOfInjective Sj.subtype Subtype.val_injective g.ker).finrank_eq
  have hs:=LinearMap.finrank_range_add_finrank_ker g
  rw [hr,hkd,hJ] at hs
  have hEq:L=H:=Submodule.eq_of_le_of_finrank_le hLH (by omega)
  let i:=oddBsolo666 o
  have hSi:R.T.U i∈Sj:=by
    rw [show Sj=oldResidualCorrectionBank666 R.T j from rfl,(F j).correction_space_eq D]
    apply (show (F j).crossSpace≤(F j).ownSpace⊔(F j).crossSpace from le_sup_right)
    rw [OddBFrame666.crossSpace,if_neg hj]
    exact Submodule.mem_span_singleton_self _
  have hfi:R.T.U i∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    change (R.T.U i).mulVec (basisE (oppositeAxis j))=0
    rw [show i=oddBindex666 o 2 from (oddBindex_solo666 o).symm,(F o).Ueq,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    have hz:dotProduct (basisE (oppositeAxis o):V) (basisE (oppositeAxis j))=0:=by fin_cases j <;> simp [o,flipOld666,oldAxis,oppositeAxis,basisE,dotProduct]
    rw [hz,zero_smul]
  have hLi:R.T.U i∈L:=hEq.symm ▸ (show R.T.U i∈H from ⟨hSi,hfi⟩)
  have hOi:R.T.U i∈(F o).ownSpace:=hOown ▸ hLi.2
  have hz:(R.T.U i).mulVec (basisE 2)=0:=(D.Ucol i).mpr (by fin_cases j <;> decide)
  exact minimal_U_nonzero (exact_minimal21 R.exact (by simp)) i ((F o).own_central_injective _ hOi hz)

#print axioms OddBFrame666.own_rank_projection_two
#print axioms old_empty_one_cross_own_zero666
end M3Odd222


/-! Exact source body: OddOldD2E3Terminal.lean -/

/-! Complete oldempty d2/e3 algebra (conditional only on the exact
old-axis six and earlier literal coloop/correction lemmas). No ordinary
sharp span-four capacity is used. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem beta_word_subset_nonempty666 (T:Tape) (j:Fin 2):
    oddBetaWord666 T j⊆oldNonempty666 T:=by
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1,?_⟩
  intro hn
  have hh:oddBetaRow666 T i (oldAxis j)≠0:=(Finset.mem_filter.mp hi).2
  fin_cases j
  · exact hh (Finset.mem_filter.mp hn).2.1
  · exact hh (Finset.mem_filter.mp hn).2.2

theorem beta_word_in_residual_active666 (T:Tape) (j:Fin 2):
    oddBetaWord666 T j⊆oldResidualActive666 T j:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (beta_word_subset_nonempty666 T j hi),
    by rw [newBtest666,beta_old_test666];exact (Finset.mem_filter.mp hi).2⟩

set_option maxHeartbeats 1000000 in
theorem old_empty_d2e3_impossible666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).card=3) (hd:Module.finrank K (oldGammaSpan666 R.T)=2):False:=by
  classical
  let T:=R.T
  change (oldEmpty666 T).card=3 at he
  change Module.finrank K (oldGammaSpan666 T)=2 at hd
  have hen:(oldEmpty666 T).Nonempty:=Finset.card_pos.mp (by omega)
  have hP3:=old_empty_product_rank_three666 R D hen (by change 2≤Module.finrank K (oldGammaSpan666 T);omega)
  have hJ8:(oldResidual666 T).card=8:=by have hc:=old_residual_card666 T;omega
  have hLI:=old_residual_W_independent666 R D (by change (oldResidual666 T).card≤6+Module.finrank K (oldGammaSpan666 T);omega)
  have hU5:Module.finrank K (activeU T (oldResidual666 T))=5:=by
    have hh:=old_residual_U_rank666 R D hen hP3
    change Module.finrank K (activeU T (oldResidual666 T))+(oldEmpty666 T).card=8 at hh
    omega
  have hN6:(oldNonempty666 T).card=6:=by have hh:=old_nonempty_card666 T;omega
  let F:∀j:Fin 2,OddBFrame666 R j:=fun j=>Classical.choice (odd_B_frame666 R j)
  let S:=fun j:Fin 2=>oldResidualCorrectionBank666 T j
  by_cases h0:(F 0).crossCoeff=0
  · by_cases h1:(F 1).crossCoeff=0
    · let L:=S 0⊓S 1
      have hsum:=Submodule.finrank_sup_add_finrank_inf_eq (S 0) (S 1)
      have hs:S 0⊔S 1=activeU T (oldResidual666 T):=(old_residual_U_correction_union666 R D hLI).symm
      rw [hs,hU5,show S 0=oldResidualCorrectionBank666 T 0 from rfl,show S 1=oldResidualCorrectionBank666 T 1 from rfl,
        (F 0).correction_rank D,(F 1).correction_rank D,if_pos h0,if_pos h1] at hsum
      have hL:Module.finrank K L=1:=by change 5+Module.finrank K L=3+3 at hsum;omega
      let G:=oddBetaWord666 T 0∩oddBetaWord666 T 1
      have hc:=Finset.card_union_add_card_inter (oddBetaWord666 T 0) (oddBetaWord666 T 1)
      have hu:=Finset.card_le_card (Finset.union_subset (beta_word_subset_nonempty666 T 0) (beta_word_subset_nonempty666 T 1))
      rw [hN6] at hu
      have hβ0:=old_beta_word_support_five666 R D 0
      have hβ1:=old_beta_word_support_five666 R D 1
      change 5≤(oddBetaWord666 T 0).card at hβ0
      change 5≤(oddBetaWord666 T 1).card at hβ1
      have hG:4≤G.card:=by change (oddBetaWord666 T 0∪oddBetaWord666 T 1).card+G.card=_ at hc;omega
      have hsub:activeU T G≤L:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        constructor
        · change T.U i∈oldResidualCorrectionBank666 T 0
          rw [←old_residual_U_exact666 R D 0 hLI]
          exact activeU_mem T _ i (beta_word_in_residual_active666 T 0 (Finset.mem_inter.mp i.property).1)
        · change T.U i∈oldResidualCorrectionBank666 T 1
          rw [←old_residual_U_exact666 R D 1 hLI]
          exact activeU_mem T _ i (beta_word_in_residual_active666 T 1 (Finset.mem_inter.mp i.property).2)
      have hcap:=literalLineCapacity_U R.exact (by simp) G (by
        have hh:=Submodule.finrank_mono hsub
        change Module.finrank K (activeU T G)≤1
        omega)
      omega
    · have hown:=old_empty_one_cross_own_zero666 R D F 1 hLI hU5 h1 h0
      exact old_empty_zero_Bsolo_terminal666 R D F 1 he hLI hown h0
  · by_cases h1:(F 1).crossCoeff=0
    · have hown:=old_empty_one_cross_own_zero666 R D F 0 hLI hU5 h0 h1
      exact old_empty_zero_Bsolo_terminal666 R D F 0 he hLI hown h1
    · have hN:∀j,(F j).crossCoeff≠0:=by intro j;fin_cases j <;> assumption
      let G:=oldResidual666 T∪{oddBsolo666 0,oddBsolo666 1}
      have hdis:Disjoint (oldResidual666 T) {oddBsolo666 0,oddBsolo666 1}:=Finset.disjoint_left.mpr (by
        intro i hi hj
        rcases Finset.mem_union.mp hi with hN|hC
        · exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 ({oddBsolo666 0,oddBsolo666 1}:Finset (Fin 21)))
            (Finset.mem_sdiff.mp hN).1 hj
        · exact Finset.disjoint_left.mp (by decide : Disjoint ({oddCsolo666 0,oddCsolo666 1}:Finset (Fin 21))
            {oddBsolo666 0,oddBsolo666 1}) hC hj)
      have hc:({oddBsolo666 0,oddBsolo666 1}:Finset (Fin 21)).card=2:=by decide
      have hG10:G.card=10:=by rw [show G=oldResidual666 T∪{oddBsolo666 0,oddBsolo666 1} from rfl,Finset.card_union_of_disjoint hdis,hJ8,hc]
      have hsub:activeU T G≤activeU T (oldResidual666 T):=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        rcases Finset.mem_union.mp i.property with hJ|hB
        · exact activeU_mem T _ i hJ
        · rcases Finset.mem_insert.mp hB with hi|hi
          · have hh:=both_cross_in_residual666 R D F hLI hN 1
            change T.U i.val∈activeU T (oldResidual666 T)
            rw [hi];exact hh
          · have hh:=both_cross_in_residual666 R D F hLI hN 0
            change T.U i.val∈activeU T (oldResidual666 T)
            rw [Finset.mem_singleton.mp hi];exact hh
      have hcap:=literalFiveCapacity_W R.exact.rotate (by simp) (by simp) (by simp) (by simp) G (by
        have hh:=Submodule.finrank_mono hsub
        change Module.finrank K (activeU T G)≤5
        omega)
      omega

#print axioms old_empty_d2e3_impossible666
end M3Odd222

