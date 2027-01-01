import OddGrowthNormalPlane
import OddGrowthInactiveFibre
import OddSevenRStationaryTerminal
import OddSelectedFibreSplit

/-! In the noninvariant-R growth branch, the power-chain's active
physical normals lie in a plane. Its nonzero annihilating test defines
a nonempty collection of off-plane groups, each individually closed in
both S and R, with exact stationary mass n+2. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddPlaneSevenData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} (D:OddPlaneSevenData T r J)

theorem growth_R_eq666 (F:GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i)):
    exteriorRelations T J=probeCode T r J D.x⊔(probeCode T r J D.x).map (M3CriticalFive.diagMul (fun i=>D.v i/D.u i)):=by
  classical
  let S:=probeCode T r J D.x
  let R:=exteriorRelations T J
  let t:({i // i∈J}→K):=fun i=>D.v i/D.u i
  have hmap:S.map (M3CriticalFive.diagMul t)≤R:=by
    have hh:=D.multiplier D.y
    have he:t=(fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec D.y r) i/D.u i):=by funext i; exact congrArg (fun z=>z/D.u i) (D.vEq i)
    rw [he]
    exact hh
  have hf:t^(F.d-1)*F.seed∈S:=by
    have hmem:t^(F.d-1)*F.seed∈powerSpan t F.seed F.d:=Submodule.subset_span ⟨⟨F.d-1,by have :=F.d_pos;omega⟩,rfl⟩
    have hS:S=F.G⊔powerSpan t F.seed F.d:=F.span_S
    exact (hS.symm ▸ (show t^(F.d-1)*F.seed∈F.G⊔powerSpan t F.seed F.d from (show powerSpan t F.seed F.d≤F.G⊔powerSpan t F.seed F.d from le_sup_right) hmem) : t^(F.d-1)*F.seed∈S)
  have he:t*(t^(F.d-1)*F.seed)=t^F.d*F.seed:=by
    rw [←mul_assoc,←pow_succ',show F.d-1+1=F.d from by have :=F.d_pos;omega]
  have hne:¬S.map (M3CriticalFive.diagMul t)≤S:=by
    intro hs
    apply F.outside
    rw [←he]
    exact hs ⟨_,hf,rfl⟩
  have hlt:S<S⊔S.map (M3CriticalFive.diagMul t):=lt_of_le_of_ne le_sup_left (fun he=>hne (calc S.map (M3CriticalFive.diagMul t)≤S⊔S.map (M3CriticalFive.diagMul t):=le_sup_right
      _=S:=he.symm))
  have hd:=Submodule.finrank_lt_finrank_of_lt hlt
  have hS:Module.finrank K S=4:=D.Sdim
  change (Module.finrank K ↥S) < (Module.finrank K ↥(S ⊔ S.map (M3CriticalFive.diagMul t))) at hd
  rw [hS] at hd
  change R=S⊔S.map (M3CriticalFive.diagMul t)
  exact (Submodule.eq_of_le_of_finrank_le (sup_le D.S_le_R hmap)
    (by change Module.finrank K ↥(exteriorRelations T J) ≤ Module.finrank K ↥(S ⊔ S.map (M3CriticalFive.diagMul t)); rw [D.Rdim]; omega)).symm

end OddPlaneSevenData

structure OddGrowthOffGroups {T:Tape} {r:V} {J:Finset (Fin 21)}
    (D:OddPlaneSevenData T r J)
    (F:GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i)) where
  a : V
  aNZ : a≠0
  fresh : K
  freshAvoid : ∀j,D.v j/D.u j≠fresh
  τ : {i // i∈J}→K
  τEq : τ=markOld J D.Z (fun i=>D.v i/D.u i) fresh
  Ztag : groupLabels J τ fresh=D.Z
  Q : Finset K
  Qsub : Q⊆(M3PlaneFilter.fibreValues τ).erase fresh
  Qpos : Q.Nonempty
  Qinactive : ∀l∈Q,l∉F.activeValues
  closedR : ∀l∈Q,∀v∈exteriorRelations T J,fibreLin τ l v∈F.G
  groupRankPositive : ∀l∈Q,1≤Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range
  groupRankExact : ∀l∈Q,
    Module.finrank K ↥(exteriorRelations T J⊓fibreSupported τ l)=Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range
  groupRankExactS : ∀l∈Q,
    Module.finrank K ↥(probeCode T r J D.x⊓fibreSupported τ l)=Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range
  groupMass : ∀l∈Q,(groupLabels J τ l).card=Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range+2
  groupLine : ∀l∈Q,∃w:V,w≠0∧∀i∈groupLabels J τ l,wRow T r i∈K∙w

set_option maxHeartbeats 1300000 in
theorem odd_growth_off_groups666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀))
    (F:GrowthFlag (probeCode R.T (basisE 2) (Finset.univ\I₀) D.x) (exteriorRelations R.T (Finset.univ\I₀)) (fun i=>D.v i/D.u i))
    (hnot:¬∀v∈exteriorRelations R.T (Finset.univ\I₀),(fun i=>D.v i/D.u i)*v∈exteriorRelations R.T (Finset.univ\I₀)):
    Nonempty (OddGrowthOffGroups D F):=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  let J:=Finset.univ\I₀
  let S:=probeCode T r J D.x
  let L:=exteriorRelations T J
  let t:({i // i∈J}→K):=fun i=>D.v i/D.u i
  have hr:r≠0:=oddBasisNZ _
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hR:=D.growth_R_eq666 F
  have hRd:Module.finrank K L=Module.finrank K S+1:=by rw [D.Rdim,D.Sdim]
  have hl:=F.active_count_noninvariant hRd hnot
  obtain ⟨b,c,hbc⟩:=D.active_normals_plane666 F hl
  let P:=Submodule.span K ({b,c}:Set V)
  have hP:Module.finrank K P≤2:=by
    have he:=finrank_span_le_card (R:=K) ({b,c}:Set V)
    have hcard:({b,c}:Set V).toFinset.card≤2:=by
      simp only [Set.toFinset_insert,Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact he.trans hcard
  have hAnn:=laneAnnihilator_finrank P
  rw [Fintype.card_fin] at hAnn
  have hne:laneAnnihilator P≠⊥:=by intro he;rw [he,finrank_bot] at hAnn;omega
  obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hne
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre t
  let τ:=markOld J D.Z t fresh
  let A:=(M3PlaneFilter.fibreValues τ).erase fresh
  let G:=fun l=>groupLabels J τ l
  let n:=fun l=>Module.finrank K (exteriorBeta T r (G l)).range
  let Q:=A.filter fun l=>dotProduct (D.tagNorm l) a≠0
  have hQsub:Q⊆A:=Finset.filter_subset _ _
  have hG0:G fresh=D.Z:=old_group_eq J D.Z D.Zsub t fresh hfresh
  have hZrow:∀i∈D.Z,T.V i∈rowOnlyBank (K∙r):=fun i hi=>((D.Zexact i).mp hi).2
  have hlne(l:K) (hl:l∈Q):l≠fresh:=(Finset.mem_erase.mp (hQsub hl)).1
  have hldis(l:K) (hl:l∈Q):Disjoint (G l) D.Z:=nonold_group_disjoint J D.Z t fresh l (hlne l hl)
  have hlpos(l:K) (hl:l∈Q):(G l).Nonempty:=groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase (hQsub hl))
  have hconst(l:K) (hl:l∈Q) (i:{i // i∈J}) (hi:τ i=l):t i=l:=by
    by_cases hz:i.val∈D.Z
    · exact False.elim (hlne l hl (hi.symm.trans (by simp [τ,markOld,hz])))
    · simpa [τ,markOld,hz] using hi
  have hNoAct(l:K) (hl:l∈Q):l∉F.activeValues:=by
    intro hact
    obtain ⟨i,hi⟩:=hlpos l hl
    let j:{i // i∈J}:=⟨i,groupLabels_subset J τ l hi⟩
    have hj:=hconst l hl j ((groupLabels_mem_iff J τ l j).mp hi)
    have hmem:D.normRow j∈P:=hbc j (by change t j∈F.activeValues;rw [hj];exact hact)
    have he:dotProduct (D.tagNorm l) a=0:=by
      rw [←hj,D.tagNorm_eq666 j,dotProduct_comm]
      exact (Submodule.mem_dualAnnihilator _).mp ha _ hmem
    exact (Finset.mem_filter.mp hl).2 he
  have hQpos:Q.Nonempty:=by
    by_contra hq
    have hsub:activeSlice T (Matrix.vecMulVec a r)⊆D.Z:=by
      intro i hi
      have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
      have hiJ:i∈J:=by
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ _,fun hiI=>hγ (by rw [gamma_outer_wRow,hplane i hiI,zero_dotProduct])⟩
      by_contra hZ
      let j:{i // i∈J}:=⟨i,hiJ⟩
      have htag:τ j=t j:=by have hz:j.val∉D.Z:=hZ; simp [τ,markOld,hz]
      have hA:t j∈A:=Finset.mem_erase.mpr ⟨hfresh j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,htag⟩⟩
      have hnon:dotProduct (D.tagNorm (t j)) a≠0:=by
        rw [D.tagNorm_eq666 j]
        change dotProduct ((D.u j)⁻¹•wRow T r j) a≠0
        rw [smul_dotProduct,smul_eq_mul,←gamma_outer_wRow]
        exact mul_ne_zero (inv_ne_zero (D.uNZ j)) hγ
      exact hq ⟨t j,Finset.mem_filter.mpr ⟨hA,hnon⟩⟩
    have hc:=Finset.card_le_card hsub
    have hlo:=rankOne_support_mass R.exact a r ha0 hr
    rw [Fintype.card_fin] at hlo
    change 3≤(activeSlice T (Matrix.vecMulVec a r)).card at hlo
    exact R.oldC_row_excluded r I₀ hB hplane a ha0 hr (by change (activeSlice T (Matrix.vecMulVec a r)).card=3;have :=D.Zcard;omega)
  have hclose(l:K) (hl:l∈Q) (v:({i // i∈J}→K)) (hv:v∈L):fibreLin τ l v∈F.G:=by
    obtain ⟨i,hi⟩:=hlpos l hl
    let j:{i // i∈J}:=⟨i,groupLabels_subset J τ l hi⟩
    have hj:=hconst l hl j ((groupLabels_mem_iff J τ l j).mp hi)
    have hval:l∈M3CriticalFive.fiberValues t:=by
      unfold M3CriticalFive.fiberValues
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨j,hj⟩
    have he:fibreLin τ l v=flagFibre t v l:=by
      funext i
      by_cases hZ:i.val∈D.Z
      · have hv0:=D.R_zero_on_Z_of_growth666 hR i.val hZ v hv
        have hv1:v i=0:=hv0
        simp [fibreLin,fibrePart,flagFibre,fiberSet,Set.indicator_apply,hv1]
      · simp [τ,markOld,hZ,fibreLin,fibrePart,flagFibre,fiberSet,Set.indicator_apply]
    rw [he]
    exact F.inactive_fibre_in_G l hval (hNoAct l hl) v hv
  have hLine(l:K) (hl:l∈Q):∃w:V,w≠0∧∀i∈G l,wRow T r i∈K∙w:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase (hQsub hl))
    exact ⟨wRow T r j,hn j j.property,nonold_group_row_line T r J D.Z t fresh l (hlne l hl) D.sep j hj⟩
  have hnpos(l:K) (hl:l∈Q):1≤n l:=by
    by_contra! hnot
    have hz0:n l=0:=by omega
    obtain ⟨j,hj⟩:=hlpos l hl
    have he:=exterior_beta_rank_rowbank T r hr (G l)
    rw [show Module.finrank K (exteriorBeta T r (G l)).range=n l from rfl,hz0,Fintype.card_fin,add_zero] at he
    have hdim:Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙r))=3:=by rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
    have heq:rowOnlyBank (K∙r)⊔activeV T (G l)=rowOnlyBank (K∙r):=(Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [he,hdim])).symm
    have hV:T.V j∈rowOnlyBank (K∙r):=by
      rw [←heq];exact (show activeV T (G l)≤_ from le_sup_right) (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    exact (Finset.disjoint_left.mp (hldis l hl)) hj ((D.Zexact j).mpr ⟨groupLabels_subset J τ l hj,hV⟩)
  have hs(l:K) (hl:l∈Q):Module.finrank K ↥(S⊓fibreSupported τ l)=n l:=
    probe_fibre_finrank666 T r D.x J (fun i hi=>by rw [←D.uEq ⟨i,hi⟩];exact D.uNZ _)
      τ l (fun v hv=>F.G_le (hclose l hl v (D.S_le_R hv)))
  have hloc(l:K) (hl:l∈Q):Module.finrank K ↥(L⊓fibreSupported τ l)=n l:=by
    rw [fibre_restriction_rank J L τ l (fun v hv=>D.S_le_R (F.G_le (hclose l hl v hv))),
      D.R_restrict_eq_S666 hR τ l l (hconst l hl),←fibre_restriction_rank J S τ l
        (fun v hv=>F.G_le (hclose l hl v (D.S_le_R hv))),hs l hl]
  have hmass(l:K) (hl:l∈Q): (G l).card=n l+2:=by
    obtain ⟨w,hw,hLine'⟩:=hLine l hl
    have hU:=map_fibre_rank (bankMap (K:=K) (fun i:{i // i∈J}=>T.U i)) τ l
    change Module.finrank K ((fibreSupported τ l).map (bankMap _))+
      Module.finrank K ↥(L⊓fibreSupported τ l)=Nat.card {j // τ j=l} at hU
    rw [fibre_U_image,←groupLabels_card J τ l,hloc l hl] at hU
    obtain ⟨j,hj⟩:=hlpos l hl
    have hU1:1≤Module.finrank K (activeU T (G l)):=by
      have hlo:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T (G l) j hj))
      rw [finrank_span_singleton (minimal_U_nonzero (exact_minimal21 R.exact (by simp)) j)] at hlo
      exact hlo
    have hG2:2≤(G l).card:=by
      have hh:=hnpos l hl
      change Module.finrank K (activeU T (G l))+n l=(G l).card at hU
      omega
    have hU2:=plane7_group_Uspan_ge_two666 R hmax I₀ h7 hB hplane hn (G l) (groupLabels_subset J τ l) hG2 w hw hLine'
    have hsec:=plane7_group_section_le_two666 R I₀ h7 hB hplane τ l w hw hLine'
    rw [alphaSection_rank R.exact r hr J hzero τ l (fun z hz=>D.S_le_R (F.G_le (hclose l hl z hz)))] at hsec
    change Module.finrank K (activeU T (G l))+n l=(G l).card at hU
    change Module.finrank K (activeU T (G l))≤2 at hsec
    change 2≤Module.finrank K (activeU T (G l)) at hU2
    omega
  exact ⟨⟨a,ha0,fresh,hfresh,τ,rfl,hG0,Q,hQsub,hQpos,hNoAct,hclose,hnpos,hloc,hs,hmass,hLine⟩⟩

#print axioms OddPlaneSevenData.growth_R_eq666
#print axioms odd_growth_off_groups666
end M3Odd222
