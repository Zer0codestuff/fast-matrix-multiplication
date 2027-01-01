import OddSevenRFrame
import OneMissSeven
import PlaneSixCompanion730
import OddCommonColumnPlane

/-! Support geometry in the relation-stationary plane-seven frame.
The sole zero fibre has one literal factor; each nonzero group has
exact literal U-rank two and at least three labels. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin M3CriticalFive
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace SevenFourRows666

noncomputable def group {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
    (j:Fin 4):Finset (Fin 21):=E.group (F.enum j).val

theorem tags_injective {T:Tape} {r:V} {I₀:Finset (Fin 21)} 
    {D:OddPlaneSevenData T r (Finset.univ\I₀)} {E:OddSevenRStationaryData D}
    (F:SevenFourRows666 E):Function.Injective (fun j=>(F.enum j).val):=
  fun i j he=>F.enum.injective (Subtype.ext he)

theorem support_tags666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
    (a:V) (hplane:∀i∈I₀,wRow T r i=0)
    (i:Fin 21) (hi:i∈activeSlice T (Matrix.vecMulVec a r)):
    i∈D.Z∨∃j:Fin 4,i∈F.group j∧dotProduct (F.w j) a≠0:=by
  classical
  let J:=Finset.univ\I₀
  have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
  have hiJ:i∈J:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hi₀
    exact hγ (by rw [gamma_outer_wRow,hplane i hi₀,zero_dotProduct])
  let k:{i // i∈J}:=⟨i,hiJ⟩
  by_cases hk:E.τ k=E.fresh
  · exact Or.inl (E.Ztag ▸ (groupLabels_mem_iff J E.τ E.fresh k).mpr hk)
  · have htag:E.τ k∈E.tags:=Finset.mem_erase.mpr ⟨hk,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨j,hj⟩:=F.enum.surjective ⟨E.τ k,htag⟩
    have he:E.τ k=(F.enum j).val:= (congrArg Subtype.val hj).symm
    have hiG:i∈F.group j:=(groupLabels_mem_iff J E.τ (F.enum j).val k).mpr he
    refine Or.inr ⟨j,hiG,?_⟩
    intro hz
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (F.rowLine j i hiG)
    exact hγ (by rw [gamma_outer_wRow,←hc,smul_dotProduct,hz,smul_zero])

theorem group_own_col_active666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (h:T.BrentExact) (a:V) (g:Fin 4)
    (i:Fin 21) (hi:i∈F.group g) (hcol:T.U i∈pointBank a):
    dotProduct (F.w g) a≠0:=by
  classical
  intro hzero
  let J:=Finset.univ\I₀
  let k:{i // i∈J}:=⟨i,groupLabels_subset J E.τ (F.enum g).val hi⟩
  have htag:E.τ k=(F.enum g).val:=(groupLabels_mem_iff J E.τ _ k).mp hi
  have hU:T.U i≠0:=minimal_U_nonzero (exact_minimal21 h (by simp)) i
  have hex:∃p q:Fin 3,T.U i p q≠0:=by
    by_contra! hnot
    apply hU
    ext p q
    exact hnot p q
  obtain ⟨p,q,hpq⟩:=hex
  let A:=Matrix.vecMulVec (Pi.single q (1:K)) (Pi.single p (1:K))
  have hAi:T.alpha A i≠0:=by dsimp [A];rw [alpha_outer_single];exact hpq
  obtain ⟨A',he⟩:=exteriorAlpha_fibre_lift T J E.τ (F.enum g).val
    (fun z hz=>E.relClosed (F.enum g).val z hz) A
  have hA':A'∈alphaSection T J E.τ (F.enum g).val:=by
    change exteriorAlpha T J A'∈fibreSupported E.τ (F.enum g).val
    rw [he]
    exact fibrePart_supported E.τ _ _
  have hc:=congrFun he k
  change T.alpha A' i=fibrePart E.τ (F.enum g).val (exteriorAlpha T J A) k at hc
  simp only [fibrePart,htag,ite_true] at hc
  change T.alpha A' i=T.alpha A i at hc
  rw [F.selSection g] at hA'
  obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hA'
  obtain ⟨w,hw⟩:=pointBank_outer_exists a (T.U i) hcol
  have hdead:T.alpha (Matrix.vecMulVec v (F.w g)) i=0:=by
    rw [M3Twin.alpha_outer_eval,hw,Matrix.vecMulVec_mulVec,dotProduct_smul,hzero,smul_zero]
  exact hAi (hc.symm.trans hdead)

theorem group_all_active666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (a:V) (g:Fin 4)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0) (ha:dotProduct (F.w g) a≠0):
    F.group g⊆activeSlice T (Matrix.vecMulVec a r):=by
  intro i hi
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (F.rowLine g i hi)
  have hc0:c≠0:=by
    intro he
    apply hn i (groupLabels_subset _ E.τ _ hi)
    rw [←hc,he,zero_smul]
  have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by
    rw [gamma_outer_wRow,←hc,smul_dotProduct]
    exact smul_ne_zero hc0 ha
  simpa [activeSlice] using hγ

theorem groups_disjoint666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (g h:Fin 4) (hne:g≠h):Disjoint (F.group g) (F.group h):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  let j:{i // i∈Finset.univ\I₀}:=⟨i,groupLabels_subset _ E.τ _ hi⟩
  have he1:E.τ j=(F.enum g).val:=(groupLabels_mem_iff _ E.τ _ j).mp hi
  have he2:E.τ j=(F.enum h).val:=(groupLabels_mem_iff _ E.τ _ j).mp hj
  exact hne (F.tags_injective (he1.symm.trans he2))

set_option maxHeartbeats 800000 in
theorem active_two_groups_Z666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (h:T.BrentExact) (hr:r≠0) (a:V) (ha:a≠0)
    (hplane:∀i∈I₀,wRow T r i=0) (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hZ:D.Z.card=1) (g k:Fin 4) (hgk:g≠k)
    (hg:dotProduct (F.w g) a≠0) (hk:dotProduct (F.w k) a≠0)
    (hOther:∀j,j≠g→j≠k→dotProduct (F.w j) a=0):
    activeSlice T (Matrix.vecMulVec a r)=F.group g∪F.group k∪D.Z:=by
  classical
  let G:=F.group g∪F.group k
  let L:=activeSlice T (Matrix.vecMulVec a r)
  have hGsub:G⊆L:=Finset.union_subset (F.group_all_active666 a g hn hg) (F.group_all_active666 a k hn hk)
  have hLsub:L⊆G∪D.Z:=by
    intro i hi
    rcases F.support_tags666 a hplane i hi with hz|⟨j,hj,hne⟩
    · exact Finset.mem_union_right _ hz
    · by_cases he:j=g
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (he ▸ hj))
      · have he':j=k:=by by_contra he';exact hne (hOther j he he')
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (he' ▸ hj))
  have hZsub:D.Z⊆L:=by
    by_contra hnZ
    obtain ⟨z,hz,hznot⟩:=Finset.not_subset.mp hnZ
    have hZe:D.Z={z}:=(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz) (by rw [hZ];simp)).symm
    have hsub:L⊆G:=by
      intro i hi
      rcases Finset.mem_union.mp (hLsub hi) with hG|hZ'
      · exact hG
      · have he:i=z:=by simpa [hZe] using hZ'
        exact False.elim (hznot (he ▸ hi))
    have hsup:=Submodule.finrank_mono (activeU_union_le730 T (F.group g) (F.group k))
    have hsum:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T (F.group g)) (activeU T (F.group k))
    have hdim:Module.finrank K (activeU T G)≤4:=by
      change Module.finrank K (activeU T G)≤Module.finrank K ↥(activeU T (F.group g)⊔activeU T (F.group k)) at hsup
      change Module.finrank K ↥(activeU T (F.group g)⊔activeU T (F.group k))+_=_ at hsum
      have hg2:Module.finrank K (activeU T (F.group g))=2:=F.group_Urank666 g
      have hk2:Module.finrank K (activeU T (F.group k))=2:=F.group_Urank666 k
      rw [hg2,hk2] at hsum
      omega
    have hpoint:pointBank a≤activeU T G:=(pointBank_le_activeU h a r hr).trans
      (by apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩;exact activeU_mem T G _ (hsub i.property))
    have hcap:=fullpointU_four666 h a ha (activeU T G) hpoint hdim G (fun i hi=>activeU_mem T G i hi)
    have hcard:6≤G.card:=by
      change 6≤(F.group g∪F.group k).card
      rw [Finset.card_union_of_disjoint (F.groups_disjoint666 g k hgk)]
      have hg3:3≤(F.group g).card:=(F.groupCard g).1
      have hk3:3≤(F.group k).card:=(F.groupCard k).1
      omega
    omega
  exact Finset.Subset.antisymm hLsub (Finset.union_subset hGsub hZsub)

theorem two_outsiders_active_only666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (a:V) (i j:Fin 21) (g k:Fin 4)
    (hi:i∈F.group g) (hj:j∈F.group k)
    (hUi:T.U i∈pointBank a) (hUj:T.U j∈pointBank a)
    (hLI:LinearIndependent K (![T.U i,T.U j]:Fin 2→M)) :
    ∀l,l≠g→l≠k→dotProduct (F.w l) a=0:=by
  classical
  intro l hlg hlk
  by_contra hn
  let J:=Finset.univ\I₀
  let ii:{i // i∈J}:=⟨i,groupLabels_subset J E.τ _ hi⟩
  let jj:{i // i∈J}:=⟨j,groupLabels_subset J E.τ _ hj⟩
  have hitag:E.τ ii=(F.enum g).val:=(groupLabels_mem_iff J E.τ _ ii).mp hi
  have hjtag:E.τ jj=(F.enum k).val:=(groupLabels_mem_iff J E.τ _ jj).mp hj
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
  exact M3OneMiss.two_family_members_one_line_impossible _ _ _ hLI huM hvM

theorem group_of_exterior666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (i:Fin 21) (hi:i∈Finset.univ\I₀) (hZ:i∉D.Z):∃g:Fin 4,i∈F.group g:=by
  let j:{i // i∈Finset.univ\I₀}:=⟨i,hi⟩
  have hn:E.τ j≠E.fresh:=fun he=>hZ (E.Ztag ▸ (groupLabels_mem_iff _ E.τ E.fresh j).mpr he)
  have htag:E.τ j∈E.tags:=Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨g,hg⟩:=F.enum.surjective ⟨E.τ j,htag⟩
  exact ⟨g,(groupLabels_mem_iff _ E.τ _ j).mpr (congrArg Subtype.val hg).symm⟩

theorem group_disjoint_Z666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.OddPlaneSevenData (K:=K) T r (Finset.univ\I₀)}
    {E:OddSevenRStationaryData D} (F:M3Odd222.SevenFourRows666 (K:=K) E)
     (g:Fin 4):Disjoint (F.group g) D.Z:=by
  apply Finset.disjoint_left.mpr
  intro i hi hz
  let j:{i // i∈Finset.univ\I₀}:=⟨i,groupLabels_subset _ E.τ _ hi⟩
  have h1:E.τ j=(F.enum g).val:=(groupLabels_mem_iff _ E.τ _ j).mp hi
  have h2:E.τ j=E.fresh:=(groupLabels_mem_iff _ E.τ _ j).mp (E.Ztag.symm ▸ hz)
  exact (Finset.mem_erase.mp (F.enum g).property).1 (h1.symm.trans h2)

theorem activeU_mono666 (T:Tape) (G H:Finset (Fin 21)) (h:G⊆H):activeU T G≤activeU T H:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact activeU_mem T _ _ (h i.property)

theorem activeU_union_rank666 (T:Tape) (G H:Finset (Fin 21)):
    Module.finrank K (activeU T (G∪H))≤Module.finrank K (activeU T G)+Module.finrank K (activeU T H):=by
  have he:=Submodule.finrank_mono (activeU_union_le730 T G H)
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T G) (activeU T H)
  omega

theorem no_three_common_ann666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    {D:OddPlaneSevenData T r (Finset.univ\I₀)} {E:OddSevenRStationaryData D}
    (F:SevenFourRows666 E) (R:NormalOdd666 K) (hT:T=R.T)
    (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0)
    (hB:∀j,oddSetsB j⊆I₀) (hZ:D.Z.card=1)
    (g:Fin 4) (a:V) (ha:a≠0) (hann:∀j,j≠g→dotProduct (F.w j) a=0):False:=by
  subst T
  let L:=activeSlice R.T (Matrix.vecMulVec a r)
  have hsub:L⊆F.group g∪D.Z:=by
    intro i hi
    rcases F.support_tags666 a hplane i hi with hz'|⟨j,hj,hn⟩
    · exact Finset.mem_union_right _ hz'
    · have he:j=g:=by by_contra he;exact hn (hann j he)
      exact Finset.mem_union_left _ (he ▸ hj)
  have hdim:=Submodule.finrank_mono (activeU_mono666 R.T L _ hsub)
  have hsum:=activeU_union_rank666 R.T (F.group g) D.Z
  have hg:Module.finrank K (activeU R.T (F.group g))=2:=F.group_Urank666 g
  have hzd:=activeU_cap_card730 R.T D.Z
  rw [hZ] at hzd
  have h3:Module.finrank K (activeU R.T L)≤3:=by omega
  have hpoint:=activeU_eq_pointBank_of_rank_le R.exact a r ha hr (by simpa [L] using h3)
  have hcap:=exact_point_capacity3 R.exact (by simp) a ha L
    (fun i hi=>by rw [←hpoint];exact activeU_mem R.T L i hi)
  have hlow:=rankOne_support_mass R.exact a r ha hr
  rw [Fintype.card_fin] at hlow
  change 3≤L.card at hlow
  exact R.oldC_row_excluded r I₀ hB hplane a ha hr (by change L.card=3;omega)


end SevenFourRows666

#print axioms SevenFourRows666.support_tags666
#print axioms SevenFourRows666.active_two_groups_Z666
#print axioms SevenFourRows666.two_outsiders_active_only666
#print axioms SevenFourRows666.no_three_common_ann666
end M3Odd222
