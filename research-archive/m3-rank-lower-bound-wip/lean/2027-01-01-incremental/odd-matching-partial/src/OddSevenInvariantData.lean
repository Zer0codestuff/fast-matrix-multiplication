import OddSevenGroupGuard
import OddProbeRestriction
import OddSevenInvariantCount

/-! All numerical constraints in the invariant S branch follow from
the exact projected probe code and the independent plane-seven group
guards. The single extra relation is accounted for by the codimension
one dual-section bound. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

structure OddSevenInvariantData {T:Tape} {r:V} {J:Finset (Fin 21)}
    (D:OddPlaneSevenData T r J) where
  fresh : K
  freshAvoid : ∀j,D.v j/D.u j≠fresh
  τ : {i // i∈J}→K
  τEq : τ=markOld J D.Z (fun i=>D.v i/D.u i) fresh
  Ztag : groupLabels J τ fresh=D.Z
  codeClosed : ∀l v,v∈probeCode T r J D.x→fibreLin τ l v∈probeCode T r J D.x
  groupLine : ∀l∈(M3PlaneFilter.fibreValues τ).erase fresh,∃w:V,w≠0∧∀i∈groupLabels J τ l,wRow T r i∈K∙w
  groupRankPositive : ∀l∈(M3PlaneFilter.fibreValues τ).erase fresh,1≤Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range
  massBounds : ∀l∈(M3PlaneFilter.fibreValues τ).erase fresh,
    Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range+2≤(groupLabels J τ l).card∧
    (groupLabels J τ l).card≤Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range+3
  groupRankOneCap : ∀l∈(M3PlaneFilter.fibreValues τ).erase fresh,
    Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range=1→
    (groupLabels J τ l).card+D.Z.card≤5
  sumRank : ∑l∈(M3PlaneFilter.fibreValues τ).erase fresh,Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range=4
  sumCard : (∑l∈(M3PlaneFilter.fibreValues τ).erase fresh,(groupLabels J τ l).card)+D.Z.card=14

set_option maxHeartbeats 1000000 in
theorem odd_seven_invariant_data666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
    (hInv:∀v∈probeCode R.T (basisE 2) (Finset.univ\I₀) D.x,(fun i=>D.v i/D.u i)*v∈probeCode R.T (basisE 2) (Finset.univ\I₀) D.x):
    Nonempty (OddSevenInvariantData D):=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  have hr:r≠0:=oddBasisNZ _
  let J:=Finset.univ\I₀
  let S:=probeCode T r J D.x
  let t:{i // i∈J}→K:=fun j=>D.v j/D.u j
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hZrow:∀i∈D.Z,T.V i∈rowOnlyBank (K∙r):=fun i hi=>((D.Zexact i).mp hi).2
  have hJc:J.card=14:=by simp [J,Finset.card_sdiff,h7]
  have hSclosed:∀l v,v∈S→fibreLin t l v∈S:=fun l v hv=>invariant_fibre_closed666 S t hInv l v hv
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre t
  let τ:=markOld J D.Z t fresh
  let F:= (M3PlaneFilter.fibreValues τ).erase fresh
  let G:=fun l=>groupLabels J τ l
  let n:=fun l=>Module.finrank K (exteriorBeta T r (G l)).range
  let m:=fun l=>(G l).card
  have hSτ:∀l v,v∈S→fibreLin τ l v∈S:=markOld_closed J D.Z t fresh hfresh S hSclosed
    (fun v hv i hi=>D.probe_zero_on_Z666 i.val hi v hv)
  have hG0:G fresh=D.Z:=old_group_eq J D.Z D.Zsub t fresh hfresh
  have hnn0:n fresh=0:=by
    change Module.finrank K (exteriorBeta T r (G fresh)).range=0
    rw [hG0]
    have he:exteriorBeta T r D.Z=0:=by
      ext B i
      exact (Submodule.mem_dualAnnihilator _).mp ((leftApply_zero_iff_ann_rowBank r B.val).mp B.property) _ (hZrow i i.property)
    rw [he,LinearMap.range_zero,finrank_bot]
  have hlocal(l:K):Module.finrank K ↥(S⊓fibreSupported τ l)=n l:=probe_fibre_finrank666 T r D.x J
    (fun i hi=>by rw [←D.uEq ⟨i,hi⟩];exact D.uNZ ⟨i,hi⟩) τ l (fun v hv=>hSτ l v hv)
  have hnSum:∑l∈M3PlaneFilter.fibreValues τ,n l=4:=by
    have hh:=fibreSplit_finrank S τ hSτ
    simp_rw [hlocal] at hh
    change Module.finrank K (probeCode T r J D.x)=_ at hh
    rw [D.Sdim] at hh
    exact (Finset.sum_subtype (M3PlaneFilter.fibreValues τ) (fun _=>Iff.rfl) n).trans hh.symm
  have hmSum:=sum_group_label_card J τ
  change (∑l∈M3PlaneFilter.fibreValues τ,m l)=J.card at hmSum
  have hnRest:∑l∈F,n l=4:=by
    by_cases hz:fresh∈M3PlaneFilter.fibreValues τ
    · have he:=Finset.sum_erase_add (M3PlaneFilter.fibreValues τ) n hz
      rw [hnn0,add_zero,hnSum] at he
      exact he
    · rw [show F=M3PlaneFilter.fibreValues τ from Finset.erase_eq_of_notMem hz,hnSum]
  have hmRest:(∑l∈F,m l)+D.Z.card=14:=by
    by_cases hz:fresh∈M3PlaneFilter.fibreValues τ
    · have he:=Finset.sum_erase_add (M3PlaneFilter.fibreValues τ) m hz
      have hmf:m fresh=D.Z.card:=by dsimp [m];rw [hG0]
      rw [hmf,hmSum,hJc] at he
      exact he
    · have hz0:D.Z.card=0:=by
        by_contra hzn
        obtain ⟨j,hj⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hzn)
        exact hz (Finset.mem_image.mpr ⟨⟨j,D.Zsub hj⟩,Finset.mem_univ _,by simp [τ,markOld,hj]⟩)
      rw [show F=M3PlaneFilter.fibreValues τ from Finset.erase_eq_of_notMem hz,hmSum,hJc,hz0,add_zero]
  have hlne(l:K) (hl:l∈F):l≠fresh:=(Finset.mem_erase.mp hl).1
  have hldis(l:K) (hl:l∈F):Disjoint (G l) D.Z:=nonold_group_disjoint J D.Z t fresh l (hlne l hl)
  have hlpos(l:K) (hl:l∈F):(G l).Nonempty:=groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase hl)
  have hLine(l:K) (hl:l∈F):∃w:V,w≠0∧∀i∈G l,wRow T r i∈K∙w:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase hl)
    exact ⟨wRow T r j,hn j j.property,nonold_group_row_line T r J D.Z t fresh l (hlne l hl) D.sep j hj⟩
  have hnpos(l:K) (hl:l∈F):1≤n l:=by
    by_contra! hnot
    have hz0:n l=0:=by omega
    obtain ⟨j,hj⟩:=hlpos l hl
    have he:=exterior_beta_rank_rowbank T r hr (G l)
    rw [show Module.finrank K (exteriorBeta T r (G l)).range=n l from rfl,hz0,Fintype.card_fin,add_zero] at he
    have hdim:Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙r))=3:=by
      rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
    have heq:rowOnlyBank (K∙r)⊔activeV T (G l)=rowOnlyBank (K∙r):=
      (Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [he,hdim])).symm
    have hV:T.V j∈rowOnlyBank (K∙r):=by
      rw [←heq];exact (show activeV T (G l)≤_ from le_sup_right) (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    exact (Finset.disjoint_left.mp (hldis l hl)) hj ((D.Zexact j).mpr ⟨groupLabels_subset J τ l hj,hV⟩)
  have hmass(l:K) (hl:l∈F):n l+2≤m l∧m l≤n l+3:=by
    obtain ⟨w,hw,hLine'⟩:=hLine l hl
    have hU:=fibre_U_rank_bound666 J S D.S_le_R τ l
    rw [hlocal] at hU
    obtain ⟨j,hj⟩:=hlpos l hl
    have hU1:1≤Module.finrank K (activeU T (G l)):=by
      have hlo:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T (G l) j hj))
      rw [finrank_span_singleton (minimal_U_nonzero (exact_minimal21 R.exact (by simp)) j)] at hlo
      exact hlo
    have hG2:2≤(G l).card:=by
      have hh:=hnpos l hl
      change Module.finrank K (activeU T (G l))+n l≤(G l).card at hU
      omega
    have hU2:=plane7_group_Uspan_ge_two666 R hmax I₀ h7 hB hplane hn (G l) (groupLabels_subset J τ l) hG2 w hw hLine'
    have hsec:=plane7_group_section_le_two666 R I₀ h7 hB hplane τ l w hw hLine'
    have hd:Module.finrank K (exteriorRelations T J)=Module.finrank K S+1:=by rw [D.Rdim,D.Sdim]
    have hh:=stationary_fibre_rank_budget666 R.exact r hr J hzero S D.S_le_R hd τ l (fun v hv=>hSτ l v hv)
    rw [hlocal] at hh
    change Module.finrank K (activeU T (G l))+n l≤m l at hU
    change 2≤Module.finrank K (activeU T (G l)) at hU2
    change Module.finrank K (alphaSection T J τ l)≤2 at hsec
    change m l≤Module.finrank K (alphaSection T J τ l)+n l+1 at hh
    exact ⟨by omega,by omega⟩
  have hone(l:K) (hl:l∈F) (he:n l=1):m l+D.Z.card≤5:=by
    have hdim:=exterior_beta_rank_rowbank T r hr (G l)
    rw [show Module.finrank K (exteriorBeta T r (G l)).range=n l from rfl,he,Fintype.card_fin] at hdim
    have hmfull:=exact_fullrow_four_capacity R.exact (by simp) r hr (rowOnlyBank (K∙r)⊔activeV T (G l))
      le_sup_left hdim.le (G l∪D.Z) (fun j hj=>by
        rcases Finset.mem_union.mp hj with hh|hh
        · exact (show activeV T (G l)≤_ from le_sup_right) (Submodule.subset_span ⟨⟨j,hh⟩,rfl⟩)
        · exact (show rowOnlyBank (K∙r)≤_ from le_sup_left) (hZrow j hh))
    rw [Finset.card_union_of_disjoint (hldis l hl)] at hmfull
    exact hmfull
  exact ⟨⟨fresh,hfresh,τ,rfl,hG0,hSτ,hLine,hnpos,hmass,hone,hnRest,hmRest⟩⟩

#print axioms odd_seven_invariant_data666
end M3Odd222
