import OddSevenDelete
import OddGrowthOffRows
import OddSevenInvariantTerminal

/-! Terminal for the genuinely noninvariant relation-space growth
branch. Two off-plane directions give the eight-label deletion. Three
give the five-label triple deletion, unless their normals have a
common nonzero annihilator, which creates an unlisted exact C atom. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1300000 in
theorem odd_plane7_R_noninvariant_impossible666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
    (F:GrowthFlag (probeCode R.T (basisE 2) (Finset.univ\I₀) D.x) (exteriorRelations R.T (Finset.univ\I₀)) (fun i=>D.v i/D.u i))
    (hnot:¬∀v∈exteriorRelations R.T (Finset.univ\I₀),(fun i=>D.v i/D.u i)*v∈exteriorRelations R.T (Finset.univ\I₀)):False:=by
  classical
  obtain ⟨E⟩:=odd_growth_off_groups666 R hmax I₀ h7 hB hplane hn D F hnot
  let T:=R.T
  let r:V:=basisE 2
  let J:=Finset.univ\I₀
  let L:=E.complement
  have hr:r≠0:=oddBasisNZ _
  have hJ:J.card=14:=by simp [J,Finset.card_sdiff,h7]
  rcases E.complement_cases R.exact hr hJ with ⟨hQ2,hk2,hL8,hβ2⟩|⟨hQ3,hk3,hL5,hβ1⟩
  · obtain ⟨l,k,hlk,hEq⟩:=Finset.card_eq_two.mp hQ2
    have hl:l∈E.Q:=by rw [hEq];simp
    have hk:k∈E.Q:=by rw [hEq];simp
    obtain ⟨i,hi⟩:=E.group_nonempty l hl
    obtain ⟨j,hj⟩:=E.group_nonempty k hk
    exact eight_label_double_delete666 R.exact r hr L hL8 hβ2.le i j
      (E.group_out_complement l hl i hi) (E.group_out_complement k hk j hj)
      (E.distinct_group_labels l k hlk i j hi hj) (E.group_rows_independent666 l k hl hk hlk i j hi hj hn)
  · let e:Fin 3≃{l // l∈E.Q}:=(Fintype.equivFinOfCardEq (by simpa using hQ3)).symm
    have hpos(j:Fin 3):∃i:Fin 21,i∈E.group (e j).val:=E.group_nonempty _ (e j).property
    choose i hi using hpos
    have hinj:Function.Injective i:=by
      intro j k he
      by_contra hn'
      have htag:(e j).val≠(e k).val:=fun he'=>hn' (e.injective (Subtype.ext he'))
      exact E.distinct_group_labels _ _ htag _ _ (hi j) (hi k) he
    have hout(j:Fin 3):i j∉L:=E.group_out_complement _ (e j).property _ (hi j)
    let w:Fin 3→V:=fun j=>wRow T r (i j)
    by_cases hli:LinearIndependent K w
    · exact five_label_triple_delete666 R.exact r hr L hL5 hβ1.le i hinj hout hli
    · let P:=Submodule.span K (Set.range w)
      have hd:Module.finrank K P≤2:=by
        by_contra! hd
        apply hli
        apply linearIndependent_iff_card_le_finrank_span.mpr
        rw [Fintype.card_fin]
        change 3 ≤ Module.finrank K ↥P
        omega
      have hAnn:=laneAnnihilator_finrank P
      rw [Fintype.card_fin] at hAnn
      have hAnn0:laneAnnihilator P≠⊥:=by intro he;rw [he,finrank_bot] at hAnn;omega
      obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hAnn0
      have hwa(j:Fin 3):dotProduct (w j) a=0:=by
        rw [dotProduct_comm]
        exact (Submodule.mem_dualAnnihilator _).mp ha _ (Submodule.subset_span ⟨j,rfl⟩)
      let H:=activeSlice T (Matrix.vecMulVec a r)
      have hHsub:H⊆L:=by
        intro u hu
        have hγ:T.gamma (Matrix.vecMulVec a r) u≠0:=by simpa [H,activeSlice] using hu
        have huJ:u∈J:=by
          apply Finset.mem_sdiff.mpr
          exact ⟨Finset.mem_univ _,fun huI=>hγ (by rw [gamma_outer_wRow,hplane u huI,zero_dotProduct])⟩
        let j:{i // i∈J}:=⟨u,huJ⟩
        by_contra hnu
        have hQ:E.τ j∈E.Q:=by
          by_contra hfalse
          have he: E.χ j=E.fresh:=(selectedTag_fresh666 E.τ E.Q E.fresh E.fresh_not_Q j).mpr hfalse
          exact hnu ((groupLabels_mem_iff J E.χ E.fresh j).mpr he)
        obtain ⟨k,hk⟩:=e.surjective ⟨E.τ j,hQ⟩
        have htag:E.τ j=(e k).val:=(congrArg Subtype.val hk).symm
        have huG:u∈E.group (e k).val:=(groupLabels_mem_iff J E.τ _ j).mpr htag
        have hline:=E.group_same_line _ (e k).property u (i k) huG (hi k) hn
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hline
        exact hγ (by rw [gamma_outer_wRow,←hc,smul_dotProduct,show dotProduct (wRow T r (i k)) a=0 from hwa k,smul_zero])
      have hU:=E.complement_U_rank
      rw [hk3,hL5] at hU
      change Module.finrank K ↥(activeU T L) + 2 = 5 at hU
      have hU3:Module.finrank K (activeU T L)≤3:=by omega
      have hdim:=Submodule.finrank_mono (SevenFourRows666.activeU_mono666 T H L hHsub)
      have hH3:Module.finrank K (activeU T H)≤3:=by omega
      have hpoint:=activeU_eq_pointBank_of_rank_le R.exact a r ha0 hr (by simpa [H] using hH3)
      have hcap:=exact_point_capacity3 R.exact (by simp) a ha0 H
        (fun j hj=>by rw [←hpoint];exact activeU_mem T H j hj)
      have hlow:=rankOne_support_mass R.exact a r ha0 hr
      rw [Fintype.card_fin] at hlow
      exact R.oldC_row_excluded r I₀ hB hplane a ha0 hr (by change H.card=3;change 3≤H.card at hlow;omega)

theorem odd_old_axis_W_plane7_impossible666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0):False:=by
  classical
  have hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0:=by
    intro i hi hzero
    let H:=insert i I₀
    have hi0:i∉I₀:=(Finset.mem_sdiff.mp hi).2
    have h8:H.card=8:=by rw [Finset.card_insert_of_notMem hi0,h7]
    exact odd_old_axis_W_plane8_impossible666 R H h8 (fun j=>(hB j).trans (Finset.subset_insert _ _))
      (fun j hj=>by rcases Finset.mem_insert.mp hj with rfl|hj;exact hzero;exact hplane j hj)
  obtain ⟨D⟩:=odd_plane7_data666 R I₀ h7 hB hplane hn
  rcases D.stationary_or_growth_flag666 with hInv|⟨F⟩
  · exact odd_plane7_stationary_impossible666 R hmax I₀ h7 hB hplane hn D hInv
  · obtain ⟨F⟩:=F
    by_cases hInv:∀v∈exteriorRelations R.T (Finset.univ\I₀),(fun i=>D.v i/D.u i)*v∈exteriorRelations R.T (Finset.univ\I₀)
    · exact odd_plane7_R_stationary_impossible666 R hmax I₀ h7 hB hplane hn D (D.growth_R_eq666 F) hInv
    · exact odd_plane7_R_noninvariant_impossible666 R hmax I₀ h7 hB hplane hn D F hInv

#print axioms odd_plane7_R_noninvariant_impossible666
#print axioms odd_old_axis_W_plane7_impossible666
end M3Odd222
