import PlaneEightCompanion

/-! Expose the full two-group split underlying the verified companion-plane lemma. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [DecidableEq I] [DecidableEq K] [Nonempty P]

/-- An exact split of the ten exterior nonstationary labels of an
eight-label physical column plane and reciprocal three-term station.
Both projected V bank dimensions are certified, not merely bounded. -/
structure TwinPlaneSplit (T : MatrixTape K P Q S I)
    (a : P→K) (r : S→K) (I₀ : Finset I) where
  group : Fin 2 → Finset I
  normal : Fin 2 → (P→K)
  groupCard : ∀ g, (group g).card=5
  exterior : ∀ i, i∈group 0 ∪ group 1 ↔ i∉I₀ ∧ i∉activeSlice T (Matrix.vecMulVec a r)
  groupDisjoint : Disjoint (group 0) (group 1)
  normalNonzero : ∀ g,normal g≠0
  normalDistinct : ∀ g h : Fin 2,g≠h → normal g∉K∙normal h
  normalStationZero : ∀ g,dotProduct (normal g) a=0
  rowLine : ∀ g i, i∈group g → wRow T r i∈K∙normal g
  rowNonzero : ∀ g i, i∈group g → wRow T r i≠0
  companion : ∀ g h : Fin 2,g≠h → ∀ i∈group g,T.U i∈columnBank (dotLin (normal h)).ker
  projectedFive : ∀ g, Module.finrank K
    (rowOnlyBank (P := Q) (K∙r) ⊔ activeV T (group g) : Submodule K (Matrix Q S K))=5

/-- Refactor the proved companion construction without changing its
stationarity, capacity, or native-test prerequisites. -/
theorem saturated_W_plane8_full_split
    {T : MatrixTape K P Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hI : Fintype.card I=21)
    (hWcap : PlaneCapacity T.rotate.rotate)
    (hpoint : PointCapacity T.reverse.rotate) (hfull : FullRowFourCapacity T)
    (a : P→K) (r : S→K) (ha : a≠0) (hr : r≠0)
    (h3 : (activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀ : Finset I) (h8 : I₀.card=8)
    (hI₀ : ∀ i∈I₀,wRow T r i=0)
    : Nonempty (TwinPlaneSplit T a r I₀) := by
  classical
  let J := Finset.univ \ I₀
  let L₀ := activeSlice T (Matrix.vecMulVec a r)
  have hz : ∀ i∉J,wRow T r i=0 := by
    intro i hi
    exact hI₀ i (by simpa [J] using hi)
  have hHdim : Module.finrank K (dotLin r).ker=2 := by
    have he := nonzeroForm_ker_finrank (dotLin r)
      (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,hs] at he
    omega
  have hn : ∀ i∈J,wRow T r i≠0 := by
    intro i hi he
    have hplane : ∀ j∈I₀,T.rotate.rotate.U j∈columnBank (dotLin r).ker :=
      fun j hj=>(wRow_eq_zero_iff T r j).mp (hI₀ j hj)
    have hi₀ := saturated_plane_membership T.rotate.rotate hWcap _
      hHdim I₀ h8 hplane i ((wRow_eq_zero_iff T r i).mp he)
    exact (Finset.mem_sdiff.mp hi).2 hi₀
  have hJc : J.card=13 := by
    simp [J,Finset.card_sdiff,hI,h8]
  have hJ8 : (Finset.univ \ J).card=8 := by
    have he : Finset.univ \ J=I₀ := by ext i; simp [J]
    rw [he,h8]
  have hD4 := exterior_plane8_code_rank h.1 hp hq hs hI r hr J hJ8 hz hn
  have hm : Module.finrank K (exteriorBeta T r J).range+
      Fintype.card P*Fintype.card Q=J.card := by rw [hD4,hp,hq,hJc]
  have hLsub : L₀⊆J := by
    intro i hi
    by_contra hnot
    have hγ : T.gamma (Matrix.vecMulVec a r) i≠0 := by
      simpa only [L₀,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    exact hγ (by rw [gamma_outer_wRow,hz i hnot,zero_dotProduct])
  have hrow : ∀ i∈L₀,T.V i∈rowOnlyBank (K∙r) :=
    fun i hi=>rankOne_support3_transpose_bank h.1 a r ha hr hq h3 i hi
  have hU3 : Module.finrank K (activeU T L₀)=3 := by
    rw [rankOne_support3_bank h.1 a r ha hr hq h3,pointBank_finrank a ha,hq]
  obtain ⟨s₀,hs₀⟩ := M3Pointcap.exists_nonzero_coord hr
  obtain ⟨x,y,hu,hv,huD,hvD,hsep⟩ := exists_stationary_masks h.1 r hr J hz hn hm
  let u : {i // i∈J}→K := fun i=>T.gamma (Matrix.vecMulVec x r) i
  let v : {i // i∈J}→K := fun i=>T.gamma (Matrix.vecMulVec y r) i
  let t : {i // i∈J}→K := fun i=>v i/u i
  let D := (exteriorBeta T r J).range
  let R := exteriorRelations T J
  change (∀ i,u i≠0) at hu
  change D.map (diagLin u)=R at huD
  change D.map (diagLin v)=R at hvD
  have hDc : ∀ l z,z∈D→fibreLin t l z∈D :=
    diag_code_fibre_closed D R u v hu huD hvD
  have hRc : ∀ l z,z∈R→fibreLin t l z∈R :=
    diag_relation_fibre_closed D R u v hu huD hvD
  obtain ⟨l₀,hfresh⟩ := exists_fresh_fibre t
  let τ := markOld J L₀ t l₀
  have hDτ : ∀ l z,z∈D→fibreLin τ l z∈D :=
    markOld_closed J L₀ t l₀ hfresh D hDc (code_zero_on_station T r J L₀ hrow)
  have hRτ : ∀ l z,z∈R→fibreLin τ l z∈R :=
    markOld_closed J L₀ t l₀ hfresh R hRc (relations_zero_on_station T r J L₀ hrow u huD)
  let G := fun l : K=>groupLabels J τ l
  let n := fun l : K=>Module.finrank K (exteriorBeta T r (G l)).range
  let d := fun l : K=>Module.finrank K (activeU T (G l))
  let vals := fibreValues τ
  have hG₀ : G l₀=L₀ := old_group_eq J L₀ hLsub t l₀ hfresh
  have hd₀ : d l₀=3 := by change Module.finrank K (activeU T (G l₀))=3; rw [hG₀,hU3]
  have hn₀ : n l₀=0 := by
    change Module.finrank K (exteriorBeta T r (G l₀)).range=0
    rw [hG₀]
    have he : exteriorBeta T r L₀=0 := by
      ext B i
      exact (Submodule.mem_dualAnnihilator _).mp
        ((leftApply_zero_iff_ann_rowBank r B.val).mp B.property) _ (hrow i i.property)
    rw [he,LinearMap.range_zero,finrank_bot]
  have hl₀ : l₀∈vals := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by change 0<L₀.card; rw [h3]; omega)
    exact Finset.mem_image.mpr ⟨⟨i,hLsub hi⟩,Finset.mem_univ _,by simp [τ,markOld,hi]⟩
  have hnSum : (∑ l∈vals,n l)=4 := by
    simpa [n,G,vals,hD4] using sum_group_beta_rank T r J τ hDτ
  have hdSum : (∑ l∈vals,d l)=9 := by
    have hh := sum_group_U_and_beta T r J u τ hu huD hDτ
    change (∑ l∈vals,d l)+Module.finrank K D=J.card at hh
    change Module.finrank K D=4 at hD4
    rw [hD4,hJc] at hh
    omega
  let L := {l // l∈vals.erase l₀}
  let n' : L→ℕ := fun l=>n l.val
  let d' : L→ℕ := fun l=>d l.val
  have hnS : (∑ l : L,n' l)=4 := by
    have hh := Finset.sum_erase_add vals n hl₀
    rw [hnSum,hn₀,add_zero] at hh
    exact (Finset.sum_subtype (vals.erase l₀) (fun _=>Iff.rfl) n).symm.trans hh
  have hdS : (∑ l : L,d' l)=6 := by
    have hh := Finset.sum_erase_add vals d hl₀
    rw [hdSum,hd₀] at hh
    have hh' : (∑ l∈vals.erase l₀,d l)=6 := by omega
    exact (Finset.sum_subtype (vals.erase l₀) (fun _=>Iff.rfl) d).symm.trans hh'
  have hlne (l : L) : l.val≠l₀ := (Finset.mem_erase.mp l.property).1
  have hldis (l : L) : Disjoint (G l.val) L₀ :=
    nonold_group_disjoint J L₀ t l₀ l.val (hlne l)
  have hlpos (l : L) : (G l.val).Nonempty :=
    groupLabels_nonempty_of_tag J τ l.val (Finset.mem_of_mem_erase l.property)
  have hLine (l : L) : ∃ w : P→K,w≠0 ∧ ∀ i∈G l.val,wRow T r i∈K∙w := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase l.property)
    exact ⟨wRow T r j,hn j j.property,
      nonold_group_row_line T r J L₀ t l₀ l.val (hlne l) hsep j hj⟩
  have hmass (l : L) : d' l+n' l=(G l.val).card :=
    stationary_group_mass T r J u τ l.val hu huD (fun z hz=>hDτ l.val z hz)
  have hnpos (l : L) : 1≤n' l :=
    positive_beta_group_rank T hpoint hq r hr (G l.val) L₀ h3 (hldis l) hrow (hlpos l)
  have hdle (l : L) : d' l≤3 := by
    obtain ⟨w,hw,hLine'⟩ := hLine l
    have he := alphaSection_rank h.1 r hr J hz τ l.val (fun z hz=>hRτ l.val z hz)
    change Module.finrank K (alphaSection T J τ l.val)=d' l at he
    rw [← he]
    exact alphaSection_rank_le_three h.1 r s₀ hs₀ J hz hq τ l.val w hw hLine'
  have hone (l : L) : n' l=1 → d' l≤1 := by
    intro hn1
    have hh := rank_one_beta_group_cap T hfull hq r hr (G l.val) L₀ h3 (hldis l) hrow hn1
    have he := hmass l
    omega
  obtain ⟨hcount,hcard⟩ := plane8_group_count n' d' hnpos hdle hone hnS hdS
  have h5 (l : L) : (G l.val).card=5 := by
    have he := hmass l
    have hc := hcount l
    omega

  -- Package all stationary fibres, indexed by the two actual tags.
  let e : Fin 2 ≃ L := (Fintype.equivFinOfCardEq hcard).symm
  let G' : Fin 2 → Finset I := fun g=>G (e g).val
  have hreps (g : Fin 2) : ∃ j : {i // i∈J},τ j=(e g).val := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (e g).property)
    exact ⟨j,hj⟩
  choose j hj using hreps
  let w : Fin 2 → (P→K) := fun g=>wRow T r (j g)
  have hw (g : Fin 2) : w g≠0 := hn (j g) (j g).property
  have hjold (g : Fin 2) : (j g).val∉L₀ := fun he=>hlne (e g) ((hj g).symm.trans (by simp [τ,markOld,he]))
  have hline (g : Fin 2) : ∀ i∈G' g,wRow T r i∈K∙w g :=
    nonold_group_row_line T r J L₀ t l₀ (e g).val (hlne (e g)) hsep (j g) (hj g)
  have hsection (g : Fin 2) : alphaSection T J τ (e g).val=rowOnlyBank (K∙w g) := by
    apply alphaSection_full_rowbank h.1 r s₀ hs₀ J hz hq τ (e g).val (w g) (hw g) (hline g)
    rw [alphaSection_rank h.1 r hr J hz τ (e g).val (fun z hz=>hRτ (e g).val z hz)]
    exact (hcount (e g)).2
  have htags {g h : Fin 2} (he : g≠h) : (e g).val≠(e h).val :=
    fun he' => he (e.injective (Subtype.ext he'))
  have hstation (g : Fin 2) : dotProduct (w g) a=0 := by
    rw [← gamma_outer_wRow T a r (j g)]
    by_contra hnz
    apply hjold g
    simp [L₀,activeSlice,hnz]
  have hdistinct (g k : Fin 2) (hne : g≠k) : w g∉K∙w k := by
    intro hmem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c≠0 := by
      intro he
      apply hw g
      simpa [he] using hc.symm
    have hu' : u (j g)=c*u (j k) := by
      dsimp [u]
      rw [gamma_outer_wRow,gamma_outer_wRow,show wRow T r (j g)=w g from rfl,←hc,smul_dotProduct,smul_eq_mul]
    have hv' : v (j g)=c*v (j k) := by
      dsimp [v]
      rw [gamma_outer_wRow,gamma_outer_wRow,show wRow T r (j g)=w g from rfl,←hc,smul_dotProduct,smul_eq_mul]
    have ht : t (j g)=t (j k) := by
      change v (j g)/u (j g)=v (j k)/u (j k)
      rw [hu',hv']
      field_simp [hc0,hu (j k)] <;> ring
    apply htags hne
    rw [←hj g,←hj k]
    simpa [τ,markOld,hjold g,hjold k] using ht
  refine ⟨{
    group := G'
    normal := w
    groupCard := fun g=>h5 (e g)
    exterior := ?_
    groupDisjoint := ?_
    normalNonzero := hw
    normalDistinct := hdistinct
    normalStationZero := hstation
    rowLine := hline
    rowNonzero := ?_
    companion := ?_
    projectedFive := ?_ }⟩
  · intro i
    constructor
    · intro hi
      obtain hi|hi := Finset.mem_union.mp hi
      · exact ⟨(Finset.mem_sdiff.mp (groupLabels_subset J τ (e 0).val hi)).2,
          fun ho=>Finset.disjoint_left.mp (hldis (e 0)) hi ho⟩
      · exact ⟨(Finset.mem_sdiff.mp (groupLabels_subset J τ (e 1).val hi)).2,
          fun ho=>Finset.disjoint_left.mp (hldis (e 1)) hi ho⟩
    · rintro ⟨hi,ho⟩
      have hiJ : i∈J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      let k : {i // i∈J} := ⟨i,hiJ⟩
      have htne : τ k≠l₀ := by simpa [τ,markOld,(show k.val∉L₀ from ho)] using hfresh k
      let l : L := ⟨τ k,Finset.mem_erase.mpr ⟨htne,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩⟩
      obtain ⟨g,hg⟩ := e.surjective l
      have he : i∈G' g := by
        apply (groupLabels_mem_iff J τ (e g).val k).mpr
        rw [hg]
      fin_cases g
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ he
  · apply Finset.disjoint_left.mpr
    intro i hi hk
    obtain ⟨j',rfl,hj'⟩ := (mem_groupLabels J τ (e 0).val i).mp hi
    have hk' := (groupLabels_mem_iff J τ (e 1).val j').mp hk
    exact htags (show (0:Fin 2)≠1 by decide) (hj'.symm.trans hk')
  · intro g i hi
    exact hn i (groupLabels_subset J τ (e g).val hi)
  · intro g k hne i hi
    obtain ⟨i',rfl,hτ⟩ := (mem_groupLabels J τ (e g).val i).mp hi
    exact alphaSection_companion_plane T J τ (e k).val (w k) (hsection k) i'
      (fun he=>htags hne (hτ.symm.trans he))
  · intro g
    rw [exterior_beta_rank_rowbank T r hr (G' g),hq]
    exact congrArg (3+·) (hcount (e g)).1

#print axioms saturated_W_plane8_full_split
end M3PlaneFilter
