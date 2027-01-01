import PlaneEightCompanion
import ExactPlaneEight

/-! The stronger saturated-plane propagation through actual A atoms,
with a concrete companion plane selected from the proved stationary split. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [DecidableEq I] [DecidableEq K] [Nonempty P]

/-- Each exterior nonold label belongs to a saturated companion U column
plane, along with the entire old station. This is the other-fibre selection
variant of the exact stationary split. -/
theorem saturated_W_plane8_companion_containing_label
    {T : MatrixTape K P Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hI : Fintype.card I=21)
    (hWcap : PlaneCapacity T.rotate.rotate)
    (hpoint : PointCapacity T.reverse.rotate) (hfull : FullRowFourCapacity T)
    (a : P→K) (r : S→K) (ha : a≠0) (hr : r≠0)
    (h3 : (activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀ : Finset I) (h8 : I₀.card=8)
    (hI₀ : ∀ i∈I₀,wRow T r i=0)
    (i : I) (hi₀ : i∉I₀) (hiL₀ : i∉activeSlice T (Matrix.vecMulVec a r)) :
    ∃ (F : Finset I) (w : P→K),w≠0 ∧ F.card=8 ∧ Disjoint F I₀ ∧
      activeSlice T (Matrix.vecMulVec a r)⊆F ∧ i∈F ∧
      ∀ k∈F,T.U k∈columnBank (dotLin w).ker := by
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
  have hiJ : i∈J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi₀⟩
  let j : {i // i∈J} := ⟨i,hiJ⟩
  have htne : τ j≠l₀ := by simpa [τ,markOld,(show j.val∉L₀ from hiL₀)] using hfresh j
  let l : L := ⟨τ j,Finset.mem_erase.mpr ⟨htne,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
  obtain ⟨m,hmne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; omega) l
  have hml : m.val≠l.val := fun he=>hmne (Subtype.ext he)
  obtain ⟨j',hj',hjv⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase m.property)
  let w := wRow T r j'
  have hw : w≠0 := hn j' j'.property
  have hwline : ∀ k∈G m.val,wRow T r k∈K∙w :=
    nonold_group_row_line T r J L₀ t l₀ m.val (hlne m) hsep j' hjv
  have hsection3 : Module.finrank K (alphaSection T J τ m.val)=3 := by
    rw [alphaSection_rank h.1 r hr J hz τ m.val (fun z hz=>hRτ m.val z hz)]
    exact (hcount m).2
  have hsection := alphaSection_full_rowbank h.1 r s₀ hs₀ J hz hq τ m.val w hw hwline hsection3
  let F := G l.val∪L₀
  have hF8 : F.card=8 := by rw [show F=G l.val∪L₀ from rfl,Finset.card_union_of_disjoint (hldis l),h5 l,h3]
  have hFJ : F⊆J := Finset.union_subset (groupLabels_subset J τ l.val) hLsub
  have hFdis : Disjoint F I₀ := Finset.disjoint_left.mpr (fun k hk hi=> (Finset.mem_sdiff.mp (hFJ hk)).2 hi)
  have hiF:i∈F:=Finset.mem_union.mpr (Or.inl ((mem_groupLabels J τ l.val i).mpr ⟨j,rfl,rfl⟩))
  refine ⟨F,w,hw,hF8,hFdis,Finset.subset_union_right,hiF,?_⟩
  intro k hk
  rcases Finset.mem_union.mp hk with hg|ho
  · obtain ⟨k',rfl,hτ⟩ := (mem_groupLabels J τ l.val k).mp hg
    exact alphaSection_companion_plane T J τ m.val w hsection k' (fun he=>hml (he.symm.trans hτ))
  · let k' : {i // i∈J} := ⟨k,hLsub ho⟩
    have hτ : τ k'=l₀ := by simp [τ,markOld,(show k'.val∈L₀ from ho)]
    exact alphaSection_companion_plane T J τ m.val w hsection k'
      (fun he=>hlne m (he.symm.trans hτ))

#print axioms saturated_W_plane8_companion_containing_label
end M3PlaneFilter

namespace M3PlaneFilter
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
theorem exact_companion_containing_label
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact) (hI:Fintype.card I≤21) (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (J:Finset I) (h8:J.card=8) (hJ:∀i∈J,wRow T r i=0)
    (i:I) (hi:i∉J) (hiC:i∉activeSlice T (Matrix.vecMulVec a r)):
    ∃ (F:Finset I) (w:Fin 3→K),w≠0 ∧ F.card=8 ∧ Disjoint F J ∧
      activeSlice T (Matrix.vecMulVec a r)⊆F ∧ i∈F ∧
      ∀k∈F,T.U k∈columnBank (dotLin w).ker:=by
  classical
  have hc21:=h.length_ge_twenty_one
  exact saturated_W_plane8_companion_containing_label (exact_minimal21 h hI) (by simp) (by simp) (by simp) (by omega)
    (exact_plane_capacity8 h.rotate.rotate hI) (exact_point_capacity3 h.reverse.rotate hI)
    (exact_fullrow_four_capacity h hI) a r ha hr h3 J h8 hJ i hi hiC
#print axioms exact_companion_containing_label
end M3PlaneFilter
