import ArbitraryPlaneExtract730

/-! Reusable exact arbitrary saturated-plane stationary data. The proof
prefix is the already verified `M3Low223.arbitrary_plane8_extract730`
construction, with the full-A-specific terminal replaced by the full
stationary partition receipt. No new station premise is imposed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

structure StationaryEightData (T:Tape) (r:Fin 3→K) (J:Finset (Fin 21)) where
  Z : Finset (Fin 21)
  Zsub : Z⊆J
  Zcard : Z.card≤3
  Zexact : ∀i,i∈Z↔i∈J∧T.V i∈rowOnlyBank (K∙r)
  x : Fin 3→K
  y : Fin 3→K
  u : {i // i∈J}→K
  v : {i // i∈J}→K
  uEq : ∀i,u i=T.gamma (Matrix.vecMulVec x r) i
  vEq : ∀i,v i=T.gamma (Matrix.vecMulVec y r) i
  uNZ : ∀i,u i≠0
  sep : ∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j
  fresh : K
  freshAvoid : ∀i,v i/u i≠fresh
  τ : {i // i∈J}→K
  τEq : τ=markOld J Z (fun i=>v i/u i) fresh
  Ztag : groupLabels J τ fresh=Z
  weightEq : (exteriorBeta T r J).range.map (diagLin u)=exteriorRelations T J
  codeClosed : ∀l z,z∈(exteriorBeta T r J).range→fibreLin τ l z∈(exteriorBeta T r J).range
  relClosed : ∀l z,z∈exteriorRelations T J→fibreLin τ l z∈exteriorRelations T J
  groupLine : ∀l∈(fibreValues τ).erase fresh,∃w:(Fin 3→K),w≠0∧∀i∈groupLabels J τ l,wRow T r i∈K∙w
  groupRankPositive : ∀l∈(fibreValues τ).erase fresh,1≤Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range
  groupCardCap : ∀l∈(fibreValues τ).erase fresh,(groupLabels J τ l).card≤5
  groupRankOneCap : ∀l∈(fibreValues τ).erase fresh,
    Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range=1→
      (groupLabels J τ l).card≤3∧(groupLabels J τ l).card+Z.card≤5
  sumRank : ∑l∈(fibreValues τ).erase fresh,Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range=4
  sumCard : (∑l∈(fibreValues τ).erase fresh,(groupLabels J τ l).card)+Z.card=13

set_option maxHeartbeats 1000000 in
theorem stationary_eight_data666
    {T:Tape} (h:T.BrentExact) (r:(Fin 3→K)) (hr:r≠0)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0):
    Nonempty (StationaryEightData T r (Finset.univ\I₀)):=by
  classical
  let J:=Finset.univ\I₀
  let Z:=J.filter (fun i=>T.V i∈rowOnlyBank (K∙r))
  have hZ:Z⊆J:=Finset.filter_subset _ _
  have hrow:∀i∈Z,T.V i∈rowOnlyBank (K∙r):=fun i hi=>(Finset.mem_filter.mp hi).2
  have hzc:Z.card≤3:=exact_point_capacity3 h.reverse.rotate (by simp) r hr Z (fun j hj=>hrow j hj)
  have hJc:J.card=13:=by simp [J,Finset.card_sdiff,h8]
  have hzero:∀i∉J,wRow T r i=0:=by
    intro i hi;apply hplane
    by_contra hn';exact hi (by simp [J,hn'])
  obtain ⟨x,y,hx,hy,hsep⟩:=exists_separated_probe_rows T r J hn
  let u: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
  let v: {i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
  let t:=fun j=>v j/u j
  let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
  let R:=exteriorRelations T J
  have hsize:(Finset.univ\J).card≤8:=by
    have he:Finset.univ\J=I₀:=by ext i;simp [J]
    rw [he,h8]
  have hlo:=exterior_beta_rank_lower h (by simp) (by simp) (by simp) r hr J hsize
  have hup:=exterior_beta_rank_upper h r hr J hzero x (fun j hj=>hx ⟨j,hj⟩)
  have hrank:Module.finrank K D=4:=by
    change 4≤Module.finrank K D at hlo
    change Module.finrank K D+3*3≤J.card at hup
    omega
  have hm:Module.finrank K D+Fintype.card (Fin 3)*Fintype.card (Fin 3)=J.card:=by rw [hrank,hJc];decide
  have hu:D.map (diagLin u)=R:=by
    rw [←weightMap_eq_diagLin]
    exact probe_eq_relations_of_mass h r hr J hzero x (fun j hj=>hx ⟨j,hj⟩) hm
  have hv:D.map (diagLin v)=R:=by
    rw [←weightMap_eq_diagLin]
    exact probe_eq_relations_of_mass h r hr J hzero y (fun j hj=>hy ⟨j,hj⟩) hm
  have hDc:∀l z,z∈D→fibreLin t l z∈D:=
    diag_code_fibre_closed D R u v hx hu hv
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre t
  let τ:=markOld J Z t fresh
  let F:Finset K:=(fibreValues τ).erase fresh
  let G:=fun l=>groupLabels J τ l
  let n:=fun l=>Module.finrank K (exteriorBeta T r (G l)).range
  let d:=fun l=>Module.finrank K (activeU T (G l))
  let m:=fun l=>(G l).card
  have hDτ:∀l z,z∈D→fibreLin τ l z∈D:=
    markOld_closed J Z t fresh hfresh D hDc (code_zero_on_station T r J Z hrow)
  have hRτ:∀l z,z∈R→fibreLin τ l z∈R:=
    markOld_closed J Z t fresh hfresh R (diag_relation_fibre_closed D R u v hx hu hv)
      (relations_zero_on_station T r J Z hrow u hu)
  have hG0:G fresh=Z:=old_group_eq J Z hZ t fresh hfresh
  have hn0:n fresh=0:=by
    change Module.finrank K (exteriorBeta T r (G fresh)).range=0
    rw [hG0]
    have he:exteriorBeta T r Z=0:=by
      ext B j
      exact (Submodule.mem_dualAnnihilator _).mp ((leftApply_zero_iff_ann_rowBank r B.val).mp B.property) _ (hrow j j.property)
    rw [he,LinearMap.range_zero,finrank_bot]
  have hnSum:∑l∈F,n l=4:=by
    have hh:=sum_group_beta_rank T r J τ hDτ
    change ∑l∈fibreValues τ,n l=Module.finrank K D at hh
    by_cases hz:fresh∈fibreValues τ
    · have he:=Finset.sum_erase_add (fibreValues τ) n hz
      rw [hn0,add_zero,hh,hrank] at he
      exact he
    · rw [show F=fibreValues τ from Finset.erase_eq_of_notMem hz,hh,hrank]
  have hmSum:(∑l∈F,m l)+Z.card=13:=by
    have hh:=sum_group_label_card J τ
    change ∑l∈fibreValues τ,m l=J.card at hh
    by_cases hz:fresh∈fibreValues τ
    · have he:=Finset.sum_erase_add (fibreValues τ) m hz
      have hmf:m fresh=Z.card:=by dsimp [m];rw [hG0]
      rw [hmf,hh,hJc] at he
      exact he
    · have hz0:Z.card=0:=by
        by_contra hzn
        obtain ⟨j,hj⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hzn)
        exact hz (Finset.mem_image.mpr ⟨⟨j,hZ hj⟩,Finset.mem_univ _,by simp [τ,markOld,hj]⟩)
      rw [show F=fibreValues τ from Finset.erase_eq_of_notMem hz,hh,hJc,hz0,add_zero]
  have hlne (l:K) (hl:l∈F):l≠fresh:=(Finset.mem_erase.mp hl).1
  have hldis (l:K) (hl:l∈F):Disjoint (G l) Z:=
    nonold_group_disjoint J Z t fresh l (hlne l hl)
  have hlpos (l:K) (hl:l∈F):(G l).Nonempty:=
    groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase hl)
  have hLine (l:K) (hl:l∈F):∃w:(Fin 3→K),w≠0∧∀i∈G l,wRow T r i∈K∙w:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase hl)
    exact ⟨wRow T r j,hn j j.property,nonold_group_row_line T r J Z t fresh l (hlne l hl) hsep j hj⟩
  have hnpos (l:K) (hl:l∈F):1≤n l:=by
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
    exact (Finset.disjoint_left.mp (hldis l hl)) hj
      (Finset.mem_filter.mpr ⟨groupLabels_subset J τ l hj,hV⟩)
  have hmcap (l:K) (hl:l∈F):m l≤5:=by
    obtain ⟨w,hw,hLine'⟩:=hLine l hl
    have hd:Disjoint (G l) I₀:=Finset.disjoint_left.mpr
      (fun j hj hi=>(Finset.mem_sdiff.mp (groupLabels_subset J τ l hj)).2 hi)
    exact thin_group_cap T (exact_thin_row_capacity h (by simp)) r w hr hw (G l) I₀ h8 hd hplane hLine'
  have hone (l:K) (hl:l∈F) (he:n l=1):m l≤3∧m l+Z.card≤5:=by
    have hdim:=exterior_beta_rank_rowbank T r hr (G l)
    rw [show Module.finrank K (exteriorBeta T r (G l)).range=n l from rfl,he,Fintype.card_fin] at hdim
    have hmfull:=exact_fullrow_four_capacity h (by simp) r hr (rowOnlyBank (K∙r)⊔activeV T (G l))
      le_sup_left hdim.le (G l∪Z) (fun j hj=>by
        rcases Finset.mem_union.mp hj with hh|hh
        · exact (show activeV T (G l)≤_ from le_sup_right) (Submodule.subset_span ⟨⟨j,hh⟩,rfl⟩)
        · exact (show rowOnlyBank (K∙r)≤_ from le_sup_left) (hrow j hh))
    rw [Finset.card_union_of_disjoint (hldis l hl)] at hmfull
    have hmass:=stationary_group_mass T r J u τ l hx hu (fun z hz=>hDτ l z hz)
    change d l+n l=m l at hmass
    have hsec:=alphaSection_rank h r hr J hzero τ l (fun z hz=>hRτ l z hz)
    obtain ⟨w,hw,hLine'⟩:=hLine l hl
    obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
    have hdcap:=alphaSection_rank_le_three h r s0 hs0 J hzero (by simp) τ l w hw hLine'
    change Module.finrank K (alphaSection T J τ l)=d l at hsec
    rw [hsec] at hdcap
    have hm3:m l≤3:=by
      by_contra! hh
      have hd3:d l=3:=by omega
      have hfull:=alphaSection_full_rowbank h r s0 hs0 J hzero (by simp) τ l w hw hLine' (hsec.trans hd3)
      have hdker:Module.finrank K (dotLin w).ker=2:=by
        have hh:=nonzeroForm_ker_finrank (dotLin w) (fun hz=>hw (dotLin_injective (by simpa using hz)))
        rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
        omega
      have hcap:=exact_plane_capacity8 h (by simp) _ hdker (J\G l) (fun j hj=>by
        let k:{i // i∈J}:=⟨j,(Finset.mem_sdiff.mp hj).1⟩
        exact alphaSection_companion_plane T J τ l w hfull k
          (fun he=>(Finset.mem_sdiff.mp hj).2 ((groupLabels_mem_iff J τ l k).mpr he)))
      rw [Finset.card_sdiff_of_subset (groupLabels_subset J τ l),hJc] at hcap
      change 13-m l≤8 at hcap
      omega
    exact ⟨hm3,hmfull⟩
  exact ⟨{
    Z:=Z,Zsub:=hZ,Zcard:=hzc,Zexact:=fun i=>Finset.mem_filter
    x:=x,y:=y,u:=u,v:=v,uEq:=fun _=>rfl,vEq:=fun _=>rfl,uNZ:=hx,sep:=hsep
    fresh:=fresh,freshAvoid:=hfresh,τ:=τ,τEq:=rfl,Ztag:=hG0
    weightEq:=hu,codeClosed:=hDτ,relClosed:=hRτ,groupLine:=hLine
    groupRankPositive:=hnpos,groupCardCap:=hmcap,groupRankOneCap:=hone
    sumRank:=hnSum,sumCard:=hmSum }⟩

#print axioms stationary_eight_data666
end M3Odd222
