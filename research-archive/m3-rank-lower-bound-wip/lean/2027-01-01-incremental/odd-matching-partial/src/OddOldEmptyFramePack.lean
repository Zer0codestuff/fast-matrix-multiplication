import OddOldEmptyCodePack

/-! Exact source body: OddOldEmptyThreeGroups.lean -/

/-! Three positive ratio fibres: the two pure ratios are necessary
because omitting either would force the rank-two native synthesis
image onto one line. The old-word support overlap supplies a third
mixed ratio. Dimension three then gives rank one on all three. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (H:OldEmptyInvariant666 T)

noncomputable def tags:Finset K:=(M3PlaneFilter.fibreValues H.τ).erase H.fresh

noncomputable def n (l:K):Nat:=Module.finrank K ↥(directedOldProduct666 T⊓fibreSupported H.τ l)

theorem sum_rank (h3:Module.finrank K (directedOldProduct666 T)=3):
    ∑l∈H.tags,H.n l=3:=by
  classical
  have he:=fibreSplit_finrank (directedOldProduct666 T) H.τ H.closed
  change Module.finrank K (directedOldProduct666 T)=∑l:↥(M3PlaneFilter.fibreValues H.τ),H.n l.val at he
  have hsum:∑l∈M3PlaneFilter.fibreValues H.τ,H.n l=3:=
    (Finset.sum_subtype (M3PlaneFilter.fibreValues H.τ) (fun _=>Iff.rfl) H.n).trans (he.symm.trans h3)
  unfold tags
  by_cases hh:H.fresh∈M3PlaneFilter.fibreValues H.τ
  · have hs:=Finset.sum_erase_add (M3PlaneFilter.fibreValues H.τ) H.n hh
    have hz:H.n H.fresh=0:=by rw [n,H.fresh_fibre_zero,finrank_bot]
    omega
  · rw [Finset.erase_eq_of_notMem hh];exact hsum

theorem tag_positive (hγ:∀i:OddN,wRow T (basisE 2) i.val≠0) (l:K) (hl:l∈H.tags):1≤H.n l:=
  H.fibre_positive hγ l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)

theorem first_word_le_if_no_other (hnot:H.c⁻¹∉H.tags):
    directedOldProduct666 T≤directedProduct666 T 0:=by
  classical
  intro v hv
  rw [←sum_fibrePart H.τ v]
  apply Submodule.sum_mem
  intro l hl
  let z:=fibreLin H.τ l v
  have hz:=H.projected_mem l v hv
  by_cases he:l=H.fresh
  · have hh:z=0:=by
      subst l
      rw [H.fresh_fibre_zero,Submodule.mem_bot] at hz
      exact hz
    change z∈directedProduct666 T 0
    rw [hh]
    exact Submodule.zero_mem _
  · have htag:l∈H.tags:=Finset.mem_erase.mpr ⟨he,hl⟩
    have hn:1-H.c*l≠0:=by
      intro hh
      apply hnot
      have hh':H.c*l=1:=by linear_combination -hh
      have hEq:l=H.c⁻¹:=by
        calc
          l=H.c⁻¹*(H.c*l):=by rw [←mul_assoc,inv_mul_cancel₀ H.cNZ,one_mul]
          _=H.c⁻¹:=by rw [hh',mul_one]
      rwa [←hEq]
    exact (Submodule.smul_mem_iff _ hn).mp (H.first_on_fibre l z hz)

theorem second_word_le_if_no_first (hnot:(0:K)∉H.tags):
    directedOldProduct666 T≤directedProduct666 T 1:=by
  classical
  intro v hv
  rw [←sum_fibrePart H.τ v]
  apply Submodule.sum_mem
  intro l hl
  let z:=fibreLin H.τ l v
  have hz:=H.projected_mem l v hv
  by_cases he:l=H.fresh
  · have hh:z=0:=by
      subst l
      rw [H.fresh_fibre_zero,Submodule.mem_bot] at hz
      exact hz
    change z∈directedProduct666 T 1
    rw [hh]
    exact Submodule.zero_mem _
  · have htag:l∈H.tags:=Finset.mem_erase.mpr ⟨he,hl⟩
    have hn:l≠0:=fun hh=>hnot (hh ▸ htag)
    exact (Submodule.smul_mem_iff _ hn).mp (H.second_on_fibre l z hz)

end OldEmptyInvariant666

set_option maxHeartbeats 600000 in
theorem old_empty_pure_tags666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T):0∈H.tags∧H.c⁻¹∈H.tags:=by
  have hn(j:Fin 2):Module.finrank K ((directedProduct666 R.T j).map (unknownUMap666 R.T))=1:=by
    rw [directed_product_image666 R D j,finrank_span_singleton]
    exact minimal_U_nonzero (exact_minimal21 R.exact (by simp)) _
  have h2:=directed_old_product_image_rank666 R D
  constructor
  · by_contra ht
    have hh:=Submodule.finrank_mono (Submodule.map_mono (f:=unknownUMap666 R.T) (H.second_word_le_if_no_first ht))
    rw [h2,hn 1] at hh
    omega
  · by_contra ht
    have hh:=Submodule.finrank_mono (Submodule.map_mono (f:=unknownUMap666 R.T) (H.first_word_le_if_no_other ht))
    rw [h2,hn 0] at hh
    omega

theorem old_empty_mixed_tag666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T):
    ∃l∈H.tags,l≠0∧l≠H.c⁻¹:=by
  classical
  obtain ⟨i,hi0,hi1⟩:=old_beta_words_overlap666 R D
  have hE:i.val∉oldEmpty666 R.T:=fun hz=>hi0 (Finset.mem_filter.mp hz).2.1
  have hu:H.u i≠0:=fun hz=>hE ((H.uZero i).mp hz)
  let l:=H.τ i
  have htag:l∈H.tags:=Finset.mem_erase.mpr ⟨fun hz=>hE ((H.tag_old i).mp hz),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have he:l=unknownBeta666 R.T 1 i/H.u i:=H.tag_ratio i hE
  have h0:l≠0:=by rw [he];exact div_ne_zero hi1 hu
  have h1:l≠H.c⁻¹:=by
    intro hh
    have he':unknownBeta666 R.T 1 i/H.u i=H.c⁻¹:=he.symm.trans hh
    have hc:= (div_eq_iff hu).mp he'
    apply hi0
    have hh':H.c*(unknownBeta666 R.T 1 i)=unknownBeta666 R.T 0 i+H.c*unknownBeta666 R.T 1 i:=by
      calc
        _=H.c*(H.c⁻¹*H.u i):=congrArg (H.c*·) hc
        _=H.u i:=by rw [←mul_assoc,mul_inv_cancel₀ H.cNZ,one_mul]
        _=_:=H.uEq i
    linear_combination -hh'
  exact ⟨l,htag,h0,h1⟩

set_option maxHeartbeats 600000 in
theorem old_empty_three_tags666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (h3:Module.finrank K (directedOldProduct666 R.T)=3):
    ∃l:K,l≠0∧l≠H.c⁻¹∧H.tags={0,H.c⁻¹,l}∧∀a∈H.tags,H.n a=1:=by
  classical
  obtain ⟨h0,h1⟩:=old_empty_pure_tags666 R D H
  obtain ⟨l,hl,hl0,hl1⟩:=old_empty_mixed_tag666 R D H
  let G:Finset K:={0,H.c⁻¹,l}
  have hc:H.c⁻¹≠0:=inv_ne_zero H.cNZ
  have hG:G⊆H.tags:=by
    intro a ha
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have hcard:G.card=3:=by
    simp [G,hc,hl0,hl1,Ne.symm hc,Ne.symm hl0,Ne.symm hl1]
  have hpos:∀a∈H.tags,1≤H.n a:=H.tag_positive (fun i he=>by
    have hz: i.val∈oddBunion:=(D.Wrow i).mp he
    exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) i.property hz)
  have hc1:H.tags.card≤3:=by
    calc
      H.tags.card=∑a∈H.tags,1:=by simp
      _≤∑a∈H.tags,H.n a:=Finset.sum_le_sum hpos
      _=3:=H.sum_rank h3
  have hEq:G=H.tags:=Finset.eq_of_subset_of_card_le hG (by omega)
  refine ⟨l,hl0,hl1,hEq.symm,?_⟩
  intro a ha
  have hp:=hpos a ha
  have hsum:=H.sum_rank h3
  have he:=Finset.sum_erase_add H.tags H.n ha
  rw [hsum] at he
  have hrest:(H.tags.erase a).card≤∑x∈H.tags.erase a,H.n x:=by
    calc
      _=∑x∈H.tags.erase a,1:=by simp
      _≤_:=Finset.sum_le_sum (fun x hx=>hpos x (Finset.mem_of_mem_erase hx))
  have htagcard:H.tags.card=3:=by rw [←hEq,hcard]
  rw [Finset.card_erase_of_mem ha,htagcard] at hrest
  omega

#print axioms old_empty_pure_tags666
#print axioms old_empty_mixed_tag666
#print axioms old_empty_three_tags666
end M3Odd222


/-! Exact source body: OddOldEmptyGroupRows.lean -/

/-! Literal row geometry of the rank-one ratio fibres. Multiplication
by the generic weight is invertible at every nonempty coordinate;
projection therefore transfers the exact code rank to the actual
central W row span, not just to an abstract code dimension. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (H:OldEmptyInvariant666 T)

noncomputable def group (l:K):Finset (Fin 21):=groupLabels oddUnknown666 H.τ l

def rowSpan (l:K):Submodule K V:=
  Submodule.span K (Set.range fun i:{i // i∈H.group l}=>wRow T (basisE 2) i.val)

theorem group_nonempty (l:K) (hl:l∈H.tags):(H.group l).Nonempty:=
  groupLabels_nonempty_of_tag _ _ _ (Finset.mem_of_mem_erase hl)

theorem group_old_nonempty (l:K) (hl:l∈H.tags):H.group l⊆oldNonempty666 T:=by
  intro i hi
  obtain ⟨j,rfl,hj⟩:=(mem_groupLabels oddUnknown666 H.τ l i).mp hi
  exact Finset.mem_sdiff.mpr ⟨j.property,fun he=>Finset.ne_of_mem_erase hl (hj.symm.trans ((H.tag_old j).mpr he))⟩

set_option maxHeartbeats 600000 in
theorem group_row_rank (l:K) (hl:l∈H.tags):Module.finrank K (H.rowSpan l)=H.n l:=by
  classical
  let r:OddN→V:=fun i=>if H.τ i=l then H.u i•wRow T (basisE 2) i.val else 0
  let S:=directedOldProduct666 T
  have hp:(rowCodeLin666 r).range=S⊓fibreSupported H.τ l:=by
    apply le_antisymm
    · rintro z ⟨a,rfl⟩
      let v:=M3CriticalFive.diagMul H.u (unknownGamma666 T a)
      have hv:v∈S:=by
        change v∈directedOldProduct666 T
        rw [←H.weightEq]
        exact ⟨unknownGamma666 T a,⟨a,rfl⟩,rfl⟩
      have he:rowCodeLin666 r a=fibreLin H.τ l v:=by
        funext i
        change dotProduct (r i) a=fibrePart H.τ l v i
        by_cases hi:H.τ i=l
        · simp [r,fibrePart,hi,v,M3CriticalFive.diagMul,unknownGamma666,rowCodeLin666,smul_dotProduct,smul_eq_mul,dotLin]
        · simp [r,fibrePart,hi]
      rw [he]
      exact H.projected_mem l v hv
    · rintro z ⟨hz,hzs⟩
      change z∈directedOldProduct666 T at hz
      rw [←H.weightEq] at hz
      obtain ⟨w,⟨a,rfl⟩,he⟩:=Submodule.mem_map.mp hz
      refine ⟨a,?_⟩
      funext i
      change dotProduct (r i) a=z i
      by_cases hi:H.τ i=l
      · rw [←congrFun he i]
        simp [r,hi,M3CriticalFive.diagMul,unknownGamma666,rowCodeLin666,smul_dotProduct,smul_eq_mul,dotLin]
      · simp [r,hi,show z i=0 from hzs i hi]
  have hs:Submodule.span K (Set.range r)=H.rowSpan l:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:H.τ i=l
      · rw [show r i=H.u i•wRow T (basisE 2) i.val from if_pos hi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,(groupLabels_mem_iff oddUnknown666 H.τ l i).mpr hi⟩,rfl⟩)
      · rw [show r i=0 from if_neg hi]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let j:OddN:=⟨i.val,groupLabels_subset _ _ _ i.property⟩
      have hj:H.τ j=l:=(groupLabels_mem_iff oddUnknown666 H.τ l j).mp i.property
      have hE:i.val∉oldEmpty666 T:=(Finset.mem_sdiff.mp (H.group_old_nonempty l hl i.property)).2
      have hn:H.u j≠0:=fun he=>hE ((H.uZero j).mp he)
      have hm:r j∈Submodule.span K (Set.range r):=Submodule.subset_span ⟨j,rfl⟩
      rw [show r j=H.u j•wRow T (basisE 2) i.val from if_pos hj] at hm
      exact (Submodule.smul_mem_iff _ hn).mp hm
  rw [n,←hp,rowCode_rank666,hs]

theorem literal_row_line (l:K) (hl:l∈H.tags) (h1:H.n l=1)
    (i j:Fin 21) (hi:i∈H.group l) (hj:j∈H.group l) (hw:wRow T (basisE 2) j≠0):
    wRow T (basisE 2) i∈K∙wRow T (basisE 2) j:=by
  have hsub:K∙wRow T (basisE 2) j≤H.rowSpan l:=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  have he:K∙wRow T (basisE 2) j=H.rowSpan l:=by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [finrank_span_singleton hw,H.group_row_rank l hl,h1]
  rw [he]
  exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

end OldEmptyInvariant666

#print axioms OldEmptyInvariant666.group_row_rank
#print axioms OldEmptyInvariant666.literal_row_line
end M3Odd222


/-! Exact source body: OddInvariantFibreWord.lean -/

/-! Any nonzero vector in a rank-one nonempty invariant fibre has
full support on its literal labels. No generic denominator outside
that fibre is assumed. The mixed fibre therefore supplies an actual
full-support unknown-U relation. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (H:OldEmptyInvariant666 T)

theorem fibre_coordinate_nonzero (i:OddN) (hi:i.val∉oldEmpty666 T)
    (hγ:wRow T (basisE 2) i.val≠0):
    ∃v∈directedOldProduct666 T⊓fibreSupported H.τ (H.τ i),v i≠0:=by
  classical
  have hu:H.u i≠0:=fun he=>hi ((H.uZero i).mp he)
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hγ
  let a:V:=basisE p
  let v:=M3CriticalFive.diagMul H.u (unknownGamma666 T a)
  have hv:v∈directedOldProduct666 T:=by rw [←H.weightEq];exact ⟨unknownGamma666 T a,⟨a,rfl⟩,rfl⟩
  let z:=fibreLin H.τ (H.τ i) v
  refine ⟨z,H.projected_mem _ v hv,?_⟩
  change fibrePart H.τ (H.τ i) v i≠0
  simp only [fibrePart,if_pos rfl]
  change H.u i*dotProduct (wRow T (basisE 2) i) a≠0
  apply mul_ne_zero hu
  simpa [a,basisE,dotProduct] using hp

theorem rank_one_fibre_fullsupport (l:K) (hl:l∈H.tags) (h1:H.n l=1)
    (hγ:∀i:OddN,wRow T (basisE 2) i.val≠0)
    (v:OddN→K) (hv:v∈directedOldProduct666 T⊓fibreSupported H.τ l) (hv0:v≠0):
    ∀i:OddN,H.τ i=l→v i≠0:=by
  classical
  let L:=directedOldProduct666 T⊓fibreSupported H.τ l
  have hL:K∙v=L:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0];exact h1.le)
  intro i hi hz
  have hE:i.val∉oldEmpty666 T:=fun he=>Finset.ne_of_mem_erase hl (hi.symm.trans ((H.tag_old i).mpr he))
  obtain ⟨w,hw,hwz⟩:=H.fibre_coordinate_nonzero i hE (hγ i)
  rw [hi] at hw
  change w∈L at hw
  rw [←hL] at hw
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hw
  apply hwz
  rw [←hc]
  simp [Pi.smul_apply,hz]

end OldEmptyInvariant666

set_option maxHeartbeats 600000 in
theorem generic_old_fibre_relation_full666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (l:K) (hl:l∈H.tags)
    (h1:H.n l=1) (hl0:l≠0) (hl1:l≠H.c⁻¹):
    ∃v:OddN→K,v∈(unknownUMap666 R.T).ker∧∀i:OddN,v i≠0↔H.τ i=l:=by
  classical
  have hγ(i:OddN):wRow R.T (basisE 2) i.val≠0:=fun hz=>
    Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) i.property ((D.Wrow i).mp hz)
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase hl)
  have hE:i.val∉oldEmpty666 R.T:=fun hz=>Finset.ne_of_mem_erase hl (he.symm.trans ((H.tag_old i).mpr hz))
  obtain ⟨v,hv,hv0⟩:=H.fibre_coordinate_nonzero i hE (hγ i)
  rw [he] at hv
  have hvNZ:v≠0:=fun h=>hv0 (congrFun h i)
  have hn:1-H.c*l≠0:=by
    intro hz
    apply hl1
    have hh:H.c*l=1:=by linear_combination -hz
    calc
      l=H.c⁻¹*(H.c*l):=by rw [←mul_assoc,inv_mul_cancel₀ H.cNZ,one_mul]
      _=H.c⁻¹:=by rw [hh,mul_one]
  refine ⟨v,generic_old_fibre_kernel666 R D H l hl0 hn v hv,?_⟩
  intro k
  exact ⟨fun h=>by by_contra ht;exact h (hv.2 k ht),H.rank_one_fibre_fullsupport l hl h1 hγ v hv hvNZ k⟩

#print axioms OldEmptyInvariant666.rank_one_fibre_fullsupport
#print axioms generic_old_fibre_relation_full666
end M3Odd222


/-! Exact source body: OddInvariantThreeFrame.lean -/

/-! Three physical gamma row directions from the rank-three invariant
partition. The old-empty set stays a distinct zero sentinel. All
literal nonempty labels are accounted for by exactly the three
positive fibres. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

structure ThreeInvariantFrame666 {T:Tape} (H:OldEmptyInvariant666 T) where
  tag:Fin 3→K
  tag0:tag 0=0
  tag1:tag 1=H.c⁻¹
  tagInj:Function.Injective tag
  tagRange:Finset.univ.image tag=H.tags
  rankOne:∀j,H.n (tag j)=1
  group:Fin 3→Finset (Fin 21)
  groupEq:∀j,group j=H.group (tag j)
  row:Fin 3→V
  rowNZ:∀j,row j≠0
  rowLine:∀j i,i∈group j→wRow T (basisE 2) i∈K∙row j
  rowIndependent:LinearIndependent K row
  cover:∀i∈oldNonempty666 T,∃j,i∈group j

set_option maxHeartbeats 1000000 in
theorem three_invariant_frame666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T)
    (hP3:Module.finrank K (directedOldProduct666 R.T)=3) (hG3:Module.finrank K (oldGammaSpan666 R.T)=3):
    Nonempty (ThreeInvariantFrame666 H):=by
  classical
  let T:=R.T
  obtain ⟨l,hl0,hl1,htag,hn⟩:=old_empty_three_tags666 R D H hP3
  let t:Fin 3→K:=![0,H.c⁻¹,l]
  have hti:Function.Injective t:=by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [t,hl0,hl1,H.cNZ,Ne.symm hl0,Ne.symm hl1,Ne.symm H.cNZ] at he ⊢
  have ht:Finset.univ.image t=H.tags:=by
    ext x
    rw [htag,Finset.mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      fin_cases i <;> simp [t]
    · intro hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨0,Finset.mem_univ _,rfl⟩
      · exact ⟨1,Finset.mem_univ _,rfl⟩
      · exact ⟨2,Finset.mem_univ _,rfl⟩
  have hmem(j:Fin 3):t j∈H.tags:=by rw [←ht];exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  let G:Fin 3→Finset (Fin 21):=fun j=>H.group (t j)
  have he(j:Fin 3):(G j).Nonempty:=H.group_nonempty _ (hmem j)
  choose i hi using he
  let w:Fin 3→V:=fun j=>wRow T (basisE 2) (i j)
  have hw(j:Fin 3):w j≠0:=by
    intro hz
    have hh:i j∈oldNonempty666 T:=H.group_old_nonempty _ (hmem j) (hi j)
    exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) (Finset.mem_sdiff.mp hh).1 ((D.Wrow _).mp hz)
  have hline(j:Fin 3) (k:Fin 21) (hk:k∈G j):wRow T (basisE 2) k∈K∙w j:=
    H.literal_row_line (t j) (hmem j) (hn _ (hmem j)) k (i j) hk (hi j) (hw j)
  have hcover(k:Fin 21) (hk:k∈oldNonempty666 T):∃j,k∈G j:=by
    let x:OddN:=⟨k,(Finset.mem_sdiff.mp hk).1⟩
    have hg:H.τ x∈H.tags:=Finset.mem_erase.mpr
      ⟨fun hz=>(Finset.mem_sdiff.mp hk).2 ((H.tag_old x).mp hz),Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    rw [←ht] at hg
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hg
    exact ⟨j,(groupLabels_mem_iff oddUnknown666 H.τ (t j) x).mpr hj.symm⟩
  have hs:oldGammaSpan666 T≤Submodule.span K (Set.range w):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩:=hcover x.val x.property
    have hm:w j∈Submodule.span K (Set.range w):=Submodule.subset_span ⟨j,rfl⟩
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (hline j x.val hj)
  have hdim:=Submodule.finrank_mono hs
  have hli:LinearIndependent K w:=by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    exact hG3.ge.trans hdim
  exact ⟨⟨t,rfl,rfl,hti,ht,fun j=>hn _ (hmem j),G,fun j=>rfl,w,hw,hline,hli,hcover⟩⟩

#print axioms three_invariant_frame666
end M3Odd222


/-! Exact source body: OddInvariantAxisImage.lean -/

/-! The two pure ratio fibres carry the two actual native C-solo
image lines. Mixed fibres are in the synthesis kernel, so no
contribution from another fibre can be used to fake the axis image. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (H:OldEmptyInvariant666 T)

theorem beta1_zero_at_axis0 (i:OddN) (hi:H.τ i=0):
    unknownBeta666 T 1 i=0:=by
  by_cases he:i.val∈oldEmpty666 T
  · exact (Finset.mem_filter.mp he).2.2
  · have hh:=H.tag_ratio i he
    rw [hi] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right (fun hz=>he ((H.uZero i).mp hz))

theorem beta0_zero_at_axis1 (i:OddN) (hi:H.τ i=H.c⁻¹):
    unknownBeta666 T 0 i=0:=by
  by_cases he:i.val∈oldEmpty666 T
  · exact (Finset.mem_filter.mp he).2.1
  · have hu:H.u i≠0:=fun hz=>he ((H.uZero i).mp hz)
    have hh:=H.tag_ratio i he
    rw [hi] at hh
    have hc:= (div_eq_iff hu).mp hh.symm
    have hz:H.c*unknownBeta666 T 1 i=H.u i:=by rw [hc,←mul_assoc,mul_inv_cancel₀ H.cNZ,one_mul]
    rw [H.uEq] at hz
    linear_combination -hz

theorem product_zero_other_axis (j:Fin 2) (i:OddN)
    (hi:H.τ i=(if j=0 then H.c⁻¹ else 0))
    (v:OddN→K) (hv:v∈directedProduct666 T j):v i=0:=by
  obtain ⟨w,hw,rfl⟩:=Submodule.mem_map.mp hv
  change unknownBeta666 T j i*w i=0
  fin_cases j
  · change unknownBeta666 T 0 i*w i=0
    rw [H.beta0_zero_at_axis1 i hi,zero_mul]
  · change unknownBeta666 T 1 i*w i=0
    rw [H.beta1_zero_at_axis0 i hi,zero_mul]

end OldEmptyInvariant666

set_option maxHeartbeats 800000 in
theorem pure_axis_U_image666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (j:Fin 2):
    R.T.U (oddCsolo666 (flipOld666 j))∈activeU R.T (H.group (if j=0 then 0 else H.c⁻¹)):=by
  classical
  let T:=R.T
  let f:=unknownUMap666 T
  let a:K:=if j=0 then 0 else H.c⁻¹
  let b:K:=if j=0 then H.c⁻¹ else 0
  have hab:a≠b:=by fin_cases j <;> simp [a,b,H.cNZ,Ne.symm H.cNZ]
  have hline:T.U (oddCsolo666 (flipOld666 j))∈(directedProduct666 T j).map f:=by
    rw [directed_product_image666 R D j]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨v,hv,hfv⟩:=Submodule.mem_map.mp hline
  have hP:directedProduct666 T j≤directedOldProduct666 T:=by fin_cases j <;> first | exact le_sup_left | exact le_sup_right
  have hpv:=hP hv
  have hkill(l:K) (hl:l≠a):f (fibreLin H.τ l v)=0:=by
    have hz:=H.projected_mem l v hpv
    by_cases he:l=b
    · subst l
      have hh:fibreLin H.τ b v=0:=by
        funext i
        by_cases hi:H.τ i=b
        · have hv0:=H.product_zero_other_axis j i hi v hv
          simp [fibreLin,fibrePart,hi,hv0]
        · simp [fibreLin,fibrePart,hi]
      rw [hh,map_zero]
    · have h0:l≠0:=by fin_cases j <;> first | exact hl | exact he
      have h1:1-H.c*l≠0:=by
        intro hz'
        have hh:H.c*l=1:=by linear_combination -hz'
        have hEq:l=H.c⁻¹:=by
          calc
            l=H.c⁻¹*(H.c*l):=by rw [←mul_assoc,inv_mul_cancel₀ H.cNZ,one_mul]
            _=H.c⁻¹:=by rw [hh,mul_one]
        exact (by fin_cases j <;> first | exact he hEq | exact hl hEq)
      exact LinearMap.mem_ker.mp (generic_old_fibre_kernel666 R D H l h0 h1 _ hz)
  have he:f v=f (fibreLin H.τ a v):=by
    calc
      f v=f (∑l∈M3PlaneFilter.fibreValues H.τ,fibreLin H.τ l v):=congrArg f (sum_fibrePart H.τ v).symm
      _=f (fibreLin H.τ a v):=by
        rw [map_sum]
        apply Finset.sum_eq_single a
        · intro l hl hne
          exact hkill l hne
        · intro ha
          have hz:fibreLin H.τ a v=0:=by
            funext i
            have hne:H.τ i≠a:=fun h=>ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
            simp [fibreLin,fibrePart,hne]
          rw [hz,map_zero]
  have hm:f (fibreLin H.τ a v)∈activeU T (H.group a):=by
    rw [show H.group a=groupLabels oddUnknown666 H.τ a from rfl,←fibre_U_image]
    exact ⟨fibreLin H.τ a v,fibrePart_supported H.τ v a,rfl⟩
  rw [←he,hfv] at hm
  exact hm

#print axioms pure_axis_U_image666
end M3Odd222


/-! Exact source body: OddNoEmptyGammaRank.lean -/

/-! Noempty growth-zero normalization has the same exact rank-three
row geometry as the oldempty invariant branch: the literal unknown
W bank has rank seven, and its two old C zero entries leave only four
top-row coordinates besides the central row. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem odd_cycle_unknown_fixed666 (i:Fin 21) (hi:i∈oddUnknown666):oddCyclePerm666 i=i:=by
  change oddCycleMap666 i=i
  fin_cases i <;> first | contradiction | rfl

theorem unknown_W_rank666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6):
    Module.finrank K (activeU R.T.rotate.rotate oddUnknown666)=7:=by
  obtain ⟨D⟩:=exact_old_six_axes666 R.cycle.cycle hmax
  have hh:=unknown_U_rank666 R.cycle.cycle D
  have he:activeU R.cycle.cycle.T oddUnknown666=activeU R.T.rotate.rotate oddUnknown666:=by
    unfold activeU
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change ∃j:{i // i∈oddUnknown666},R.T.W j.val=R.T.W (oddCyclePerm666 (oddCyclePerm666 i.val))
      rw [odd_cycle_unknown_fixed666 _ i.property,odd_cycle_unknown_fixed666 _ i.property]
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,?_⟩
      change R.T.W (oddCyclePerm666 (oddCyclePerm666 i.val))=R.T.W i.val
      rw [odd_cycle_unknown_fixed666 _ i.property,odd_cycle_unknown_fixed666 _ i.property]
  rwa [he] at hh

theorem noempty_gamma_rank_three666 (R:NormalOdd666 K)
    (D:OddSixAxes666 R) (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (he:oldEmpty666 R.T=∅):Module.finrank K (oldGammaSpan666 R.T)=3:=by
  classical
  let T:=R.T
  let S:=oldGammaSpan666 T
  have hsub:activeU T.rotate.rotate oddUnknown666≤oldGammaLift666 S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi:i.val∈oldNonempty666 T:=by
      have hz:oldEmpty666 T=∅:=he
      simp [oldNonempty666,hz,i.property]
    have hn:i.val∉oddCunion:=fun hh=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) i.property hh
    have hz:=old_w_entry_zero666 R i hn
    refine ⟨?_,hz⟩
    have hh:wRow T (basisE 2) i∈S:=Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩
    change (fun j=>T.W i 2 j)∈S
    convert hh using 1
    funext j
    simp [wRow,Matrix.vecMul,dotProduct,basisE]
  have hr:=Submodule.finrank_mono hsub
  change Module.finrank K (activeU R.T.rotate.rotate oddUnknown666)≤_ at hr
  rw [unknown_W_rank666 R hmax] at hr
  have hupper:=oldGammaLift_rank666 S
  have hdim:Module.finrank K S≤3:=by
    have hh:=Submodule.finrank_le S
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    exact hh
  change Module.finrank K S=3
  omega

#print axioms unknown_W_rank666
#print axioms noempty_gamma_rank_three666
end M3Odd222

