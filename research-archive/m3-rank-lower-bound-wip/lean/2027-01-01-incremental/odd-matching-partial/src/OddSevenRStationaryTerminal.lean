import OddSevenRFrameGeometry
import OddExtraCount

/-! Each C station has at most one exterior label in the relation-
stationary plane-seven frame. A native support of at least eight
labels, plus its remaining old C label, violates fullpoint five. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace NormalOdd666
variable (R:NormalOdd666 K)

theorem oldC_not_Z_seven666 {I₀:Finset (Fin 21)}
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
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
theorem oldC_outside_le_one_seven666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀)) (E:OddSevenRStationaryData D) (F:SevenFourRows666 E)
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
  obtain ⟨g,hg⟩:=F.group_of_exterior666 i hiJ (R.oldC_not_Z_seven666 D c i hiC)
  obtain ⟨k,hk⟩:=F.group_of_exterior666 j hjJ (R.oldC_not_Z_seven666 D c j hjC)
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
  have hlo:7≤L.card:=by
    change 7≤(F.group g∪F.group k∪D.Z).card
    rw [Finset.card_union_of_disjoint hdisj,Finset.card_union_of_disjoint (F.groups_disjoint666 g k hgk),hZ]
    have hg3:3≤(F.group g).card:=(F.groupCard g).1
    have hk3:3≤(F.group k).card:=(F.groupCard k).1
    omega
  have hLsub:L⊆Finset.univ\I₀:=Finset.union_subset
    (Finset.union_subset (groupLabels_subset _ E.τ _) (groupLabels_subset _ E.τ _)) D.Zsub
  have hCout:oddSetsC c\I₀⊆L:=by
    intro u hu
    change u∈H\I₀ at hu
    rw [he] at hu
    rcases Finset.mem_insert.mp hu with hu|hu
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hu.symm ▸ hg))
    · have h':u=j:=Finset.mem_singleton.mp hu
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (h'.symm ▸ hk))
  by_cases hL7:L.card=7
  · exact oddC_two_outside_union_impossible666 R I₀ L hB c hL.symm hL7 hLsub hCout h2
  · let Q:=L∪oddSetsC c
    have hInter:L∩oddSetsC c=oddSetsC c\I₀:=by
      ext i
      constructor
      · intro hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,(Finset.mem_sdiff.mp (hLsub (Finset.mem_inter.mp hi).1)).2⟩
      · intro hi
        exact Finset.mem_inter.mpr ⟨hCout hi,(Finset.mem_sdiff.mp hi).1⟩
    have hQ:9≤Q.card:=by
      have he:=Finset.card_union_add_card_inter L (oddSetsC c)
      rw [hInter,h2,oddSetsC_card] at he
      change Q.card+2=L.card+3 at he
      omega
    have hpoint:pointBank a≤activeU R.T L:=by
      change pointBank a≤activeU R.T (F.group g∪F.group k∪D.Z)
      rw [hL.symm]
      exact pointBank_le_activeU R.exact a (basisE 2) (oddBasisNZ _)
    have hU5:Module.finrank K (activeU R.T L)≤5:=by
      have hsum:=SevenFourRows666.activeU_union_rank666 R.T (F.group g∪F.group k) D.Z
      have hs:=SevenFourRows666.activeU_union_rank666 R.T (F.group g) (F.group k)
      have hd:=activeU_cap_card730 R.T D.Z
      rw [hZ] at hd
      have hg2:Module.finrank K (activeU R.T (F.group g))=2:=F.group_Urank666 g
      have hk2:Module.finrank K (activeU R.T (F.group k))=2:=F.group_Urank666 k
      change Module.finrank K (activeU R.T L)≤_ at hsum
      omega
    have hcap:=fullpointU_five666 R.exact a (oddBasisNZ _) (activeU R.T L) hpoint hU5 Q (fun i hi=>by
      rcases Finset.mem_union.mp hi with hiL|hiC
      · exact activeU_mem R.T L i hiL
      · exact hpoint (R.oldC_U_point666 c i hiC))
    omega


theorem odd_plane7_extra_impossible666 (I₀:Finset (Fin 21)) (h7:I₀.card=7)
    (hB:∀j,oddSetsB j⊆I₀) (hC:∀j,(oddSetsC j\I₀).card≤1):
    False:=by
  classical
  have hc0:3∈I₀∨10∈I₀:=by
    by_contra! hn
    have hs:({3,10}:Finset (Fin 21))⊆oddSetsC 0\I₀:=by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_sdiff.mpr ⟨by decide,hn.1⟩
      · have he:i=10:=Finset.mem_singleton.mp hi
        subst i
        exact Finset.mem_sdiff.mpr ⟨by decide,hn.2⟩
    have hc:=Finset.card_le_card hs
    have hd:({3,10}:Finset (Fin 21)).card=2:=by decide
    rw [hd] at hc
    have hcap:=hC 0
    omega
  have hc1:1∈I₀∨11∈I₀:=by
    by_contra! hn
    have hs:({1,11}:Finset (Fin 21))⊆oddSetsC 1\I₀:=by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_sdiff.mpr ⟨by decide,hn.1⟩
      · have he:i=11:=Finset.mem_singleton.mp hi
        subst i
        exact Finset.mem_sdiff.mpr ⟨by decide,hn.2⟩
    have hc:=Finset.card_le_card hs
    have hd:({1,11}:Finset (Fin 21)).card=2:=by decide
    rw [hd] at hc
    have hcap:=hC 1
    omega
  have hh (i j:Fin 21) (hi:i∈I₀) (hj:j∈I₀) (hd:(oddBunion∪{i,j}).card=8):False:=by
    have hsub:oddBunion∪{i,j}⊆I₀:=Finset.union_subset (oddBunion_subset666 I₀ hB) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hi
      · exact (Finset.mem_singleton.mp hk).symm ▸ hj)
    have hc:=Finset.card_le_card hsub
    omega
  rcases hc0 with h3|h10 <;> rcases hc1 with h1|h11
  · exact hh 1 3 h1 h3 (by decide)
  · exact hh 3 11 h3 h11 (by decide)
  · exact hh 1 10 h1 h10 (by decide)
  · exact hh 10 11 h10 h11 (by decide)

theorem odd_plane7_R_stationary_impossible666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
    (hR:exteriorRelations R.T (Finset.univ\I₀)=probeCode R.T (basisE 2) (Finset.univ\I₀) D.x⊔
      (probeCode R.T (basisE 2) (Finset.univ\I₀) D.x).map (M3CriticalFive.diagMul (fun i=>D.v i/D.u i)))
    (hInv:∀v∈exteriorRelations R.T (Finset.univ\I₀),(fun i=>D.v i/D.u i)*v∈exteriorRelations R.T (Finset.univ\I₀)):False:=by
  classical
  obtain ⟨E⟩:=odd_seven_R_stationary_data666 R hmax I₀ h7 hB hplane hn D hR hInv
  obtain ⟨hz,h4,h2⟩:=stationary_R_seven_count666 E.tags E.n (fun l=>(E.group l).card) D.Z.card D.Zcard
    E.groupRankPositive E.massBounds E.groupRankOneCap E.sumRank E.sumCard
  obtain ⟨F⟩:=seven_four_rows666 R I₀ hplane D E h4 h2
  exact odd_plane7_extra_impossible666 I₀ h7 hB (fun j=>oldC_outside_le_one_seven666 R I₀ hB hplane hn D E F hz j)

#print axioms oldC_outside_le_one_seven666
#print axioms odd_plane7_R_stationary_impossible666
end M3Odd222
