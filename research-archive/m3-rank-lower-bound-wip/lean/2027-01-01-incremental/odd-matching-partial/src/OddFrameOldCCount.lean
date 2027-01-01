import OddFrameOldCTwoOutside
import CommonRowReciprocal

/-! Each old C station has at most one exterior label in the unique
remaining plane8 frame pattern. The literal two-outsider case is
excluded without a separate projective repeated-row classification. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem group_of_exterior666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (i:Fin 21) (hi:i∈Finset.univ\I₀) (hZ:i∉D.Z):∃g:Fin 4,i∈F.group g:=by
  let j:{i // i∈Finset.univ\I₀}:=⟨i,hi⟩
  have hn:D.τ j≠D.fresh:=fun he=>hZ (D.Ztag ▸ (groupLabels_mem_iff _ D.τ D.fresh j).mpr he)
  have htag:D.τ j∈D.tags:=Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨g,hg⟩:=F.enum.surjective ⟨D.τ j,htag⟩
  exact ⟨g,(groupLabels_mem_iff _ D.τ _ j).mpr (congrArg Subtype.val hg).symm⟩

theorem group_disjoint_Z666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (g:Fin 4):Disjoint (F.group g) D.Z:=by
  apply Finset.disjoint_left.mpr
  intro i hi hz
  let j:{i // i∈Finset.univ\I₀}:=⟨i,groupLabels_subset _ D.τ _ hi⟩
  have h1:D.τ j=(F.enum g).val:=(groupLabels_mem_iff _ D.τ _ j).mp hi
  have h2:D.τ j=D.fresh:=(groupLabels_mem_iff _ D.τ _ j).mp (D.Ztag.symm ▸ hz)
  exact (Finset.mem_erase.mp (F.enum g).property).1 (h1.symm.trans h2)

end FourRows666

namespace NormalOdd666
variable (R:NormalOdd666 K)

theorem oldC_U_independent666 (j:Fin 2):
    LinearIndependent K (fun i:{i // i∈oddSetsC j}=>R.T.U i.val):=by
  have he:=rankOne_support3_bank R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.C3 j)
  rw [R.Ceq] at he
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {i // i∈oddSetsC j}≤Module.finrank K (activeU R.T (oddSetsC j))
  rw [Fintype.card_coe,oddSetsC_card,he,pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin]

theorem oldC_U_point666 (j:Fin 2) (i:Fin 21) (hi:i∈oddSetsC j):
    R.T.U i∈pointBank (basisE (oldAxis j)):=by
  have he:=rankOne_support3_bank R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.C3 j)
  rw [R.Ceq] at he
  rw [←he]
  exact activeU_mem R.T _ i hi

theorem oldC_not_Z666 {I₀:Finset (Fin 21)}
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀))
    (j:Fin 2) (i:Fin 21) (hi:i∈oddSetsC j):i∉D.Z:=by
  intro hz
  have h1:(R.T.V i).transpose∈pointBank (basisE 2):=((D.Zexact i).mp hz).2
  have h2:=rankOne_support3_transpose_bank R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.C3 j) i (by rwa [R.Ceq])
  have hn:K∙(basisE 2:V)≠K∙basisE (oppositeAxis j):=by
    intro he
    apply oddBasisDistinct (K:=K) 2 (oppositeAxis j) (by fin_cases j <;> decide)
    rw [←he]
    exact Submodule.mem_span_singleton_self _
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE 2:V) (basisE (oppositeAxis j)) (oddBasisNZ _) (oddBasisNZ _) hn
  have hv:=Submodule.disjoint_def.mp hd _ h1 h2
  have hv0:R.T.V i≠0:=minimal_U_nonzero (minimal_rotate (exact_minimal21 R.exact (by simp))) i
  exact hv0 (Matrix.transpose_injective (by simpa using hv))

end NormalOdd666

set_option maxHeartbeats 900000 in
theorem oldC_outside_le_one666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (c:Fin 2): (oddSetsC c\I₀).card≤1:=by
  classical
  by_contra! hcount
  let H:=oddSetsC c
  have hCap:(H\I₀).card≤2:=by
    have he:=NormalOdd666.CmeetOldB I₀ hB c
    have hInt:1≤(H∩I₀).card:=Finset.card_pos.mpr he
    have hcard:H.card=3:=oddSetsC_card c
    rw [Finset.card_sdiff]
    rw [Finset.inter_comm I₀ H]
    change H.card-(H∩I₀).card≤2
    omega
  have h2:(H\I₀).card=2:=by change 1<(H\I₀).card at hcount;omega
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp h2
  have hi:i∈H\I₀:=by rw [he];simp
  have hj:j∈H\I₀:=by rw [he];simp
  have hiC: i∈H:=(Finset.mem_sdiff.mp hi).1
  have hjC: j∈H:=(Finset.mem_sdiff.mp hj).1
  have hiJ:i∈Finset.univ\I₀:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  have hjJ:j∈Finset.univ\I₀:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hj).2⟩
  obtain ⟨g,hg⟩:=F.group_of_exterior666 i hiJ (R.oldC_not_Z666 D c i hiC)
  obtain ⟨k,hk⟩:=F.group_of_exterior666 j hjJ (R.oldC_not_Z666 D c j hjC)
  let a:V:=basisE (oldAxis c)
  have hUi:=R.oldC_U_point666 c i hiC
  have hUj:=R.oldC_U_point666 c j hjC
  let e:Fin 2→{i // i∈H}:=![⟨i,hiC⟩,⟨j,hjC⟩]
  have heinj:Function.Injective e:=by
    intro p q hh
    fin_cases p <;> fin_cases q <;> simp_all [e,Subtype.ext_iff]
  have hLI:LinearIndependent K (![R.T.U i,R.T.U j]:Fin 2→M):=by
    have hh:=(R.oldC_U_independent666 c).comp e heinj
    convert hh using 1
    funext l;fin_cases l <;>rfl
  have ha:=F.group_own_col_active666 R.exact a g i hg hUi
  have hb:=F.group_own_col_active666 R.exact a k j hk hUj
  have hOther:=F.two_outsiders_active_only666 a i j g k hg hk hUi hUj hLI
  have hgk:g≠k:=by
    intro h
    subst k
    exact F.no_three_common_ann666 R rfl (oddBasisNZ _) hplane hB hZ g a (oddBasisNZ _)
      (fun l hl=>hOther l hl hl)
  have hL:=F.active_two_groups_Z666 R.exact (oddBasisNZ _) a (oddBasisNZ _) hplane hn hZ g k hgk ha hb hOther
  let L:=F.group g∪F.group k∪D.Z
  have hdisj:Disjoint (F.group g∪F.group k) D.Z:=Finset.disjoint_union_left.mpr
    ⟨F.group_disjoint_Z666 g,F.group_disjoint_Z666 k⟩
  have hL7:L.card=7:=by
    have hg3:(F.group g).card=3:=F.groupCard g
    have hk3:(F.group k).card=3:=F.groupCard k
    rw [Finset.card_union_of_disjoint hdisj,Finset.card_union_of_disjoint (F.groups_disjoint666 g k hgk),hg3,hk3,hZ]
  have hLsub:L⊆Finset.univ\I₀:=Finset.union_subset
    (Finset.union_subset (groupLabels_subset _ D.τ _) (groupLabels_subset _ D.τ _)) D.Zsub
  have hCout:oddSetsC c\I₀⊆L:=by
    intro u hu
    change u∈H\I₀ at hu
    rw [he] at hu
    rcases Finset.mem_insert.mp hu with hu|hu
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hu.symm ▸ hg))
    · have h':u=j:=Finset.mem_singleton.mp hu
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (h'.symm ▸ hk))
  exact oddC_two_outside_union_impossible666 R I₀ L hB c hL.symm hL7 hLsub hCout h2

#print axioms FourRows666.group_of_exterior666
#print axioms NormalOdd666.oldC_not_Z666
#print axioms oldC_outside_le_one666
end M3Odd222
