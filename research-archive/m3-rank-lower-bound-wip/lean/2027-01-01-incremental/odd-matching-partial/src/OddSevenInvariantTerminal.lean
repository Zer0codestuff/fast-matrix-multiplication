import OddSevenDelete
import OddSevenInvariantData

/-! Stationary old-axis plane-seven terminal: three nonzero groups
give nine labels in a fullpoint5; four groups give the eight-label
deletion guard with two independent complementary ratio pivots. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddSevenInvariantData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)}
variable {D:OddPlaneSevenData T r J} (F:OddSevenInvariantData D)
noncomputable def tags:Finset K:=(M3PlaneFilter.fibreValues F.τ).erase F.fresh
noncomputable def group (l:K):Finset (Fin 21):=groupLabels J F.τ l
noncomputable def n (l:K):Nat:=Module.finrank K (exteriorBeta T r (F.group l)).range

theorem group_disjoint666 (l k:K) (hne:l≠k):Disjoint (F.group l) (F.group k):=by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  let j:{i // i∈J}:=⟨i,groupLabels_subset J F.τ l hi⟩
  have he1:F.τ j=l:=(groupLabels_mem_iff J F.τ l j).mp hi
  have he2:F.τ j=k:=(groupLabels_mem_iff J F.τ k j).mp hk
  exact hne (he1.symm.trans he2)

theorem group_disjoint_Z666 (l:K) (hl:l∈F.tags):Disjoint (F.group l) D.Z:=by
  rw [←F.Ztag]
  exact F.group_disjoint666 l F.fresh (Finset.mem_erase.mp hl).1

theorem pair_groups_Z_card666 (l k:K) (hl:l∈F.tags) (hk:k∈F.tags) (hne:l≠k):
    (F.group l∪F.group k∪D.Z).card=(F.group l).card+(F.group k).card+D.Z.card:=by
  have hd:Disjoint (F.group l∪F.group k) D.Z:=Finset.disjoint_union_left.mpr
    ⟨F.group_disjoint_Z666 l hl,F.group_disjoint_Z666 k hk⟩
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint (F.group_disjoint666 l k hne)]

theorem pair_groups_Z_projected666 (hr:r≠0) (l k:K) (hl:F.n l=1) (hk:F.n k=1):
    Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV T (F.group l∪F.group k∪D.Z):Submodule K M)≤5:=by
  classical
  let P:=rowOnlyBank (P:=Fin 3) (K∙r:Submodule K V)
  let A:=P⊔activeV T (F.group l)
  let B:=P⊔activeV T (F.group k)
  let L:=F.group l∪F.group k∪D.Z
  have hA:=exterior_beta_rank_rowbank T r hr (F.group l)
  have hB:=exterior_beta_rank_rowbank T r hr (F.group k)
  change Module.finrank K A=3+F.n l at hA
  change Module.finrank K B=3+F.n k at hB
  have hP:Module.finrank K P=3:=by rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  have hi:=Submodule.finrank_mono (show P≤A⊓B from le_inf le_sup_left le_sup_left)
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsub:P⊔activeV T L≤A⊔B:=by
    apply sup_le (le_trans le_sup_left le_sup_left)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases Finset.mem_union.mp j.property with hj|hj
    · rcases Finset.mem_union.mp hj with h|h
      · exact (show A≤A⊔B from le_sup_left) ((show activeV T (F.group l)≤A from le_sup_right) (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩))
      · exact (show B≤A⊔B from le_sup_right) ((show activeV T (F.group k)≤B from le_sup_right) (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩))
    · exact (show P≤A⊔B from le_trans le_sup_left le_sup_left) ((D.Zexact j).mp hj).2
  have hbound:=Submodule.finrank_mono hsub
  change Module.finrank K ↥(P⊔activeV T L)≤5
  omega

theorem group_rows_independent666 (l k:K) (hl:l∈F.tags) (hk:k∈F.tags) (hne:l≠k)
    (i j:Fin 21) (hi:i∈F.group l) (hj:j∈F.group k)
    (hn:∀i∈J,wRow T r i≠0):
    LinearIndependent K (![wRow T r i,wRow T r j]:Fin 2→V):=by
  classical
  let ii:{i // i∈J}:=⟨i,groupLabels_subset J F.τ l hi⟩
  let jj:{i // i∈J}:=⟨j,groupLabels_subset J F.τ k hj⟩
  have hiTag:F.τ ii=l:=(groupLabels_mem_iff J F.τ l ii).mp hi
  have hjTag:F.τ jj=k:=(groupLabels_mem_iff J F.τ k jj).mp hj
  have hiZ:i∉D.Z:=fun he=>Finset.disjoint_left.mp (F.group_disjoint_Z666 l hl) hi he
  have hjZ:j∉D.Z:=fun he=>Finset.disjoint_left.mp (F.group_disjoint_Z666 k hk) hj he
  apply linearIndependent_fin2.mpr
  refine ⟨hn j jj.property,fun c hc=>?_⟩
  change c•wRow T r j=wRow T r i at hc
  have hu:D.u ii=c*D.u jj:=by
    rw [D.uEq,D.uEq,gamma_outer_wRow,gamma_outer_wRow,←hc,smul_dotProduct]
    rfl
  have hv:D.v ii=c*D.v jj:=by
    rw [D.vEq,D.vEq,gamma_outer_wRow,gamma_outer_wRow,←hc,smul_dotProduct]
    rfl
  have hc0:c≠0:=by intro he;exact D.uNZ ii (by rw [hu,he,zero_mul])
  have ht:D.v ii/D.u ii=D.v jj/D.u jj:=by rw [hu,hv];field_simp [hc0,D.uNZ jj]
  have hτ:F.τ ii=F.τ jj:=by
    rw [F.τEq]
    have hiZ':ii.val∉D.Z:=hiZ
    have hjZ':jj.val∉D.Z:=hjZ
    simp [markOld,hiZ',hjZ',ht]
  exact hne (hiTag.symm.trans (hτ.trans hjTag))

end OddSevenInvariantData

set_option maxHeartbeats 900000 in
theorem odd_plane7_stationary_impossible666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
    (hInv:∀v∈probeCode R.T (basisE 2) (Finset.univ\I₀) D.x,(fun i=>D.v i/D.u i)*v∈probeCode R.T (basisE 2) (Finset.univ\I₀) D.x):False:=by
  classical
  obtain ⟨F⟩:=odd_seven_invariant_data666 R hmax I₀ h7 hB hplane hn D hInv
  let r:V:=basisE 2
  have hr:r≠0:=oddBasisNZ _
  have hcase:=stationary_seven_count666 F.tags F.n (fun l=>(F.group l).card) D.Z.card D.Zcard
    F.groupRankPositive F.massBounds F.groupRankOneCap F.sumRank F.sumCard
  have hpair(l k:K) (hl:l∈F.tags) (hk:k∈F.tags) (hne:l≠k) (hnl:F.n l=1) (hnk:F.n k=1):
      let L:=F.group l∪F.group k∪D.Z
      Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV R.T L:Submodule K M)≤5∧
      L.card=(F.group l).card+(F.group k).card+D.Z.card:=
    ⟨F.pair_groups_Z_projected666 hr l k hnl hnk,F.pair_groups_Z_card666 l k hl hk hne⟩
  rcases hcase with ⟨h3,l,hl,k,hk,hne,hnl,hnk,h9⟩|⟨h4,l,hl,k,hk,hne,hnl,hnk,h8⟩
  · let L:=F.group l∪F.group k∪D.Z
    have hh:=hpair l k hl hk hne hnl hnk
    have hd:Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV R.T L:Submodule K M)≤5:=hh.1
    have hc:L.card=9:=hh.2.trans h9
    have hcap:=exact_fullrow_five_capacity R.exact (by simp) r hr
      (rowOnlyBank (K∙r)⊔activeV R.T L) le_sup_left hd L
      (fun i hi=>(show activeV R.T L≤_ from le_sup_right) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
    omega
  · let L:=F.group l∪F.group k∪D.Z
    have hh:=hpair l k hl hk hne hnl hnk
    have hd:Module.finrank K ↥(rowOnlyBank (K∙r)⊔activeV R.T L:Submodule K M)≤5:=hh.1
    have hc:L.card=8:=hh.2.trans h8
    have he:=exterior_beta_rank_rowbank R.T r hr L
    rw [Fintype.card_fin] at he
    have hproj:Module.finrank K (exteriorBeta R.T r L).range≤2:=by omega
    let H:=(F.tags.erase l).erase k
    have hk':k∈F.tags.erase l:=Finset.mem_erase.mpr ⟨hne.symm,hk⟩
    have hH2:H.card=2:=by
      change ((F.tags.erase l).erase k).card=2
      rw [Finset.card_erase_of_mem hk',Finset.card_erase_of_mem hl,h4]
    obtain ⟨s,t,hst,hset⟩:=Finset.card_eq_two.mp hH2
    have hsH:s∈H:=by rw [hset];simp
    have htH:t∈H:=by rw [hset];simp
    have hsF:s∈F.tags:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsH)
    have htF:t∈F.tags:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htH)
    obtain ⟨i,hi⟩:=groupLabels_nonempty_of_tag _ F.τ s (Finset.mem_of_mem_erase hsF)
    obtain ⟨j,hj⟩:=groupLabels_nonempty_of_tag _ F.τ t (Finset.mem_of_mem_erase htF)
    have hij:i≠j:=fun hh=>Finset.disjoint_left.mp (F.group_disjoint666 s t hst) hi (hh.symm ▸ hj)
    have hout(g:K) (hg:g∈H) (i:Fin 21) (hi:i∈F.group g):i∉L:=by
      intro hiL
      rcases Finset.mem_union.mp hiL with hi'|hz
      · rcases Finset.mem_union.mp hi' with hl'|hk'
        · exact Finset.disjoint_left.mp (F.group_disjoint666 g l (Finset.mem_erase.mp (Finset.mem_of_mem_erase hg)).1) hi hl'
        · exact Finset.disjoint_left.mp (F.group_disjoint666 g k (Finset.mem_erase.mp hg).1) hi hk'
      · exact Finset.disjoint_left.mp (F.group_disjoint_Z666 g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))) hi hz
    exact eight_label_double_delete666 R.exact r hr L hc hproj i j (hout s hsH i hi) (hout t htH j hj) hij
      (F.group_rows_independent666 s t hsF htF hst i j hi hj hn)

#print axioms OddSevenInvariantData.pair_groups_Z_projected666
#print axioms OddSevenInvariantData.group_rows_independent666
#print axioms odd_plane7_stationary_impossible666
end M3Odd222
