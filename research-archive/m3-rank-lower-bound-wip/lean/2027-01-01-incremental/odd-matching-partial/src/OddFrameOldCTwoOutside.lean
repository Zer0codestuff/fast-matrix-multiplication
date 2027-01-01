import OddFrameActiveSupport
import OddCommonColumnPlane
import OneMissSeven

/-! Two old-C outsiders in the projective stationary frame can occupy
only two active directions, by reciprocal independence. The exact
native seven-label support plus the old shared label then forces a
saturated rowplane at the missed old B axis, impossible by no-cross. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3OneMiss
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem two_outsiders_active_only666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (a:V) (i j:Fin 21) (g k:Fin 4)
    (hi:i∈F.group g) (hj:j∈F.group k)
    (hUi:T.U i∈pointBank a) (hUj:T.U j∈pointBank a)
    (hLI:LinearIndependent K (![T.U i,T.U j]:Fin 2→M)) :
    ∀l,l≠g→l≠k→dotProduct (F.w l) a=0:=by
  classical
  intro l hlg hlk
  by_contra hn
  let J:=Finset.univ\I₀
  let ii:{i // i∈J}:=⟨i,groupLabels_subset J D.τ _ hi⟩
  let jj:{i // i∈J}:=⟨j,groupLabels_subset J D.τ _ hj⟩
  have hitag:D.τ ii=(F.enum g).val:=(groupLabels_mem_iff J D.τ _ ii).mp hi
  have hjtag:D.τ jj=(F.enum k).val:=(groupLabels_mem_iff J D.τ _ jj).mp hj
  have hiLine:=F.outsideLine l ii (fun he=>hlg (F.tags_injective (he.symm.trans hitag)))
  have hjLine:=F.outsideLine l jj (fun he=>hlk (F.tags_injective (he.symm.trans hjtag)))
  obtain ⟨u,hu⟩:=pointBank_outer_exists a (T.U i) hUi
  obtain ⟨v,hv⟩:=pointBank_outer_exists a (T.U j) hUj
  change Matrix.vecMul (F.w l) (T.U i)∈K∙F.b l at hiLine
  change Matrix.vecMul (F.w l) (T.U j)∈K∙F.b l at hjLine
  rw [hu,Matrix.vecMul_vecMulVec] at hiLine
  rw [hv,Matrix.vecMul_vecMulVec] at hjLine
  have huLine: u∈K∙F.b l:=(Submodule.smul_mem_iff _ hn).mp hiLine
  have hvLine: v∈K∙F.b l:=(Submodule.smul_mem_iff _ hn).mp hjLine
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp huLine
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hvLine
  have huM:T.U i∈K∙Matrix.vecMulVec a (F.b l):=by
    rw [hu,←hc]
    exact Submodule.mem_span_singleton.mpr ⟨c,by ext p q;simp [Matrix.vecMulVec_apply] <;> ring⟩
  have hvM:T.U j∈K∙Matrix.vecMulVec a (F.b l):=by
    rw [hv,←hd]
    exact Submodule.mem_span_singleton.mpr ⟨d,by ext p q;simp [Matrix.vecMulVec_apply] <;> ring⟩
  exact two_family_members_one_line_impossible _ _ _ hLI huM hvM

end FourRows666

set_option maxHeartbeats 900000 in
theorem oddC_two_outside_union_impossible666 (R:NormalOdd666 K)
    (I₀ L:Finset (Fin 21)) (hB:∀j,oddSetsB j⊆I₀)
    (j:Fin 2)
    (hL:L=activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)))
    (hL7:L.card=7) (hLsub:L⊆Finset.univ\I₀)
    (hCout:oddSetsC j\I₀⊆L) (hC2:(oddSetsC j\I₀).card=2):False:=by
  classical
  let a:V:=basisE (oldAxis j)
  let r:V:=basisE 2
  let s:V:=basisE (oppositeAxis j)
  let H:=L∪oddSetsC j
  have hInter:L∩oddSetsC j=oddSetsC j\I₀:=by
    ext i
    constructor
    · intro hi
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,(Finset.mem_sdiff.mp (hLsub (Finset.mem_inter.mp hi).1)).2⟩
    · intro hi
      exact Finset.mem_inter.mpr ⟨hCout hi,(Finset.mem_sdiff.mp hi).1⟩
  have hH8:H.card=8:=by
    have he:=Finset.card_union_add_card_inter L (oddSetsC j)
    rw [hInter,hC2,hL7,oddSetsC_card] at he
    change H.card+2=7+3 at he
    omega
  have hG:H=activeSlice R.T (Matrix.vecMulVec a r)∪activeSlice R.T (Matrix.vecMulVec a s):=by
    change L∪oddSetsC j=_
    rw [hL,R.Ceq]
  have hli:LinearIndependent K (![r,s]:Fin 2→V):=by
    apply linearIndependent_fin2.mpr
    refine ⟨oddBasisNZ _,fun c he=>?_⟩
    change c•s=r at he
    exact oddBasisDistinct 2 (oppositeAxis j) (by fin_cases j <;> decide) (Submodule.mem_span_singleton.mpr ⟨c,he⟩)
  have hpoint:pointBank a≤activeU R.T H:=(pointBank_le_activeU R.exact a r (oddBasisNZ _)).trans (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem R.T H _ (by rw [hG];exact Finset.mem_union_left _ i.property))
  have hV:=common_col_union_rowplane666 R.exact a r s (oddBasisNZ _) hli H hH8 hG hpoint
  let S:=R.T.rotate.rotate.reverse.rotate
  have hExact:S.BrentExact:=R.exact.rotate.rotate.reverse.rotate
  have hplane:∀i∈H,wRow S (basisE (oldAxis j)) i=0:=by
    intro i hi
    have hmem:R.T.V i∈rowOnlyBank (Submodule.span K ({r,s}:Set V)):=by
      rw [←hV]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    change Matrix.vecMul (basisE (oldAxis j)) (R.T.V i).transpose=0
    rw [frame_row_eval]
    funext p
    change R.T.V i p (oldAxis j)=0
    obtain ⟨u,v,he⟩:=Submodule.mem_span_pair.mp (hmem p)
    have hp:=congrFun he (oldAxis j)
    fin_cases j <;> simpa [r,s,oldAxis,oppositeAxis,basisE] using hp.symm
  have hBS (k:Fin 2):activeSlice S (Matrix.vecMulVec (basisE (oppositeAxis k)) (basisE (oldAxis k)))=oddSetsB k:=by
    exact (activeSlice_reverse_rotate_outer R.T.rotate.rotate (basisE (oldAxis k)) (basisE (oppositeAxis k))).trans (R.Beq k)
  let k:Fin 2:=if j=0 then 1 else 0
  have hd:Disjoint (oddSetsB j) (oddSetsB k):=by fin_cases j <;> decide
  have hcross:=exact_saturated_plane8_no_cross hExact (by simp)
    (basisE (oppositeAxis j)) (basisE (oppositeAxis k)) (basisE (oldAxis j)) (basisE (oldAxis k))
    (oddBasisNZ _) (oddBasisNZ _) (oddBasisNZ _) (oddBasisNZ _)
    (by rw [hBS];exact oddSetsB_card _) (by rw [hBS];exact oddSetsB_card _)
    (by rw [hBS,hBS];exact hd) H hH8 hplane
  let z:Fin 21:=if j=0 then 9 else 8
  have hzB:z∈oddSetsB k:=by fin_cases j <;> decide
  have hzI:z∈I₀:=hB k hzB
  have hzC:z∉oddSetsC j:=by fin_cases j <;> decide
  have hzH:z∈H:=hcross (by rw [hBS];exact hzB)
  rcases Finset.mem_union.mp hzH with hzL|hzC'
  · exact (Finset.mem_sdiff.mp (hLsub hzL)).2 hzI
  · exact hzC hzC'

#print axioms FourRows666.two_outsiders_active_only666
#print axioms oddC_two_outside_union_impossible666
end M3Odd222
