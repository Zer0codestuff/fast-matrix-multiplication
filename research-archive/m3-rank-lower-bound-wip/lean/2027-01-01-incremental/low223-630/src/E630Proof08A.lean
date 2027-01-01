import E630Proof07
import FullPointSixCapacity


/- Exact body of SliceCapacity630.lean; imports hoisted. -/
/-! Fullpoint-capacity inequalities from the augmented physical slice.
SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem row_caps630 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:Vec3 K) (hr:r≠0) (M:Submodule K (M3Low223.Mat3 (K:=K)))
    (hrow:rowOnlyBank (K∙r)≤M) (L:Finset (Fin 21)) (hL:∀i∈L,T.V i∈M):
    (Module.finrank K M≤4→L.card≤5)∧
    (Module.finrank K M≤5→L.card≤8)∧
    (Module.finrank K M≤6→L.card≤10):=by
  exact ⟨fun hm=>exact_fullrow_four_capacity h (by simp) r hr M hrow hm L hL,
    fun hm=>exact_fullrow_five_capacity h (by simp) r hr M hrow hm L hL,
    fun hm=>M3Integration.exact_fullrow_six_capacity T h (by simp) r hr M hrow hm L hL⟩

theorem col_caps630 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a:Vec3 K) (ha:a≠0) (M:Submodule K (M3Low223.Mat3 (K:=K)))
    (hpoint:pointBank a≤M) (L:Finset (Fin 21)) (hL:∀i∈L,T.U i∈M):
    (Module.finrank K M≤4→L.card≤5)∧
    (Module.finrank K M≤5→L.card≤8)∧
    (Module.finrank K M≤6→L.card≤10):=by
  let e:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let M':Submodule K (M3Low223.Mat3 (K:=K)):=M.map e.toLinearMap
  have hd:Module.finrank K M=Module.finrank K M':=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective M).finrank_eq
  have hrow:rowOnlyBank (K∙a)≤M':=by
    intro V hV
    exact ⟨V.transpose,hpoint (show V.transpose∈pointBank a from hV),by simp [e]⟩
  have hc:=row_caps630 h.reverse.rotate a ha M' hrow L (by
    intro i hi
    exact ⟨T.U i,hL i hi,rfl⟩)
  rw [←hd] at hc
  exact hc

def dU630 (T:Tape730 (K:=K)):Nat:=4+(if sy630 T≠0 then 1 else 0)+(if sz630 T≠0 then 1 else 0)
def dV630 (T:Tape730 (K:=K)):Nat:=4+(if sx630 T≠0 then 1 else 0)+(if sz630 T≠0 then 1 else 0)

noncomputable def knownAugU630 (T:Tape730 (K:=K)):Finset (Fin 21):=
  ({1,3,10,4}:Finset (Fin 21))∪(if sy630 T≠0 then {11} else ∅)∪(if sz630 T≠0 then {12} else ∅)
noncomputable def knownAugV630 (T:Tape730 (K:=K)):Finset (Fin 21):=
  ({0,4,11,3}:Finset (Fin 21))∪(if sx630 T≠0 then {10} else ∅)∪(if sz630 T≠0 then {12} else ∅)

theorem knownAugU_card630 (T:Tape730 (K:=K)):(knownAugU630 T).card=dU630 T:=by
  by_cases hy:sy630 T=0 <;>by_cases hz:sz630 T=0 <;>simp [knownAugU630,dU630,hy,hz] <;>decide
theorem knownAugV_card630 (T:Tape730 (K:=K)):(knownAugV630 T).card=dV630 T:=by
  by_cases hx:sx630 T=0 <;>by_cases hz:sz630 T=0 <;>simp [knownAugV630,dV630,hx,hz] <;>decide

theorem knownAugU_sub630 (T:Tape730 (K:=K)):knownAugU630 T⊆assigned627:=by
  by_cases hy:sy630 T=0 <;>by_cases hz:sz630 T=0 <;>simp [knownAugU630,hy,hz] <;>decide
theorem knownAugV_sub630 (T:Tape730 (K:=K)):knownAugV630 T⊆assigned627:=by
  by_cases hx:sx630 T=0 <;>by_cases hz:sz630 T=0 <;>simp [knownAugV630,hx,hz] <;>decide

theorem active_known_disj630 (T:Tape730 (K:=K)) (H:Finset (Fin 21)) (hH:H⊆assigned627):
    Disjoint (activeUnknown630 T) H:=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.mem_sdiff.mp (activeUnknown_subset630 T hi)).2 (hH hj)

def largeU630 (T:Tape730 (K:=K)):Submodule K (M3Low223.Mat3 (K:=K)):=
  pointBank vec0⊔labelSpan (K:=K) T.U (activeUnknown630 T)
def largeV630 (T:Tape730 (K:=K)):Submodule K (M3Low223.Mat3 (K:=K)):=
  rowOnlyBank (K∙(vec1:Vec3 K))⊔labelSpan (K:=K) T.V (activeUnknown630 T)

theorem nativeAugU_large630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    nativeAugU630 C≤largeU630 T:=
  sup_le le_sup_left ((sliceUspace_le630 C).trans le_sup_right)
theorem nativeAugV_large630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    nativeAugV630 C≤largeV630 T:=
  sup_le le_sup_left ((sliceVspace_le630 C).trans le_sup_right)

theorem largeU_dim630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (largeU630 T)+(actualSlice630 C).rank≤
      dU630 T+Module.finrank K (labelSpan (K:=K) T.U (activeUnknown630 T)):=by
  let A:=labelSpan (K:=K) T.U (activeUnknown630 T)
  have he:nativeAugU630 C⊔A=largeU630 T:=by
    change (pointBank vec0⊔sliceUspace630 C)⊔A=pointBank vec0⊔A
    rw [sup_assoc,sup_eq_right.mpr (sliceUspace_le630 C)]
  have hs:sliceUspace630 C≤nativeAugU630 C⊓A:=le_inf le_sup_right (sliceUspace_le630 C)
  have hi:=Submodule.finrank_mono hs
  rw [sliceUspace_rank630 C] at hi
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (nativeAugU630 C) A
  rw [he,←augU_eq630 C] at hd
  have haug:Module.finrank K (augU630 T)≤dU630 T:=rank_augU_le630 T
  have hi':(actualSlice630 C).rank≤Module.finrank K ↥(augU630 T⊓A):=by
    rw [augU_eq630 C]
    exact hi
  change Module.finrank K (largeU630 T)+(actualSlice630 C).rank≤dU630 T+Module.finrank K A
  calc
    _ ≤ Module.finrank K (largeU630 T)+Module.finrank K ↥(augU630 T⊓A) := Nat.add_le_add_left hi' _
    _ = Module.finrank K (augU630 T)+Module.finrank K A := hd
    _ ≤ _ := Nat.add_le_add_right haug _

theorem largeV_dim630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (largeV630 T)+(actualSlice630 C).rank≤
      dV630 T+Module.finrank K (labelSpan (K:=K) T.V (activeUnknown630 T)):=by
  let A:=labelSpan (K:=K) T.V (activeUnknown630 T)
  have he:nativeAugV630 C⊔A=largeV630 T:=by
    change (rowOnlyBank (K∙(vec1:Vec3 K))⊔sliceVspace630 C)⊔A=rowOnlyBank (K∙(vec1:Vec3 K))⊔A
    rw [sup_assoc,sup_eq_right.mpr (sliceVspace_le630 C)]
  have hs:sliceVspace630 C≤nativeAugV630 C⊓A:=le_inf le_sup_right (sliceVspace_le630 C)
  have hi:=Submodule.finrank_mono hs
  rw [sliceVspace_rank630 C] at hi
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (nativeAugV630 C) A
  rw [he,←augV_eq630 C] at hd
  have haug:Module.finrank K (augV630 T)≤dV630 T:=rank_augV_le630 T
  have hi':(actualSlice630 C).rank≤Module.finrank K ↥(augV630 T⊓A):=by
    rw [augV_eq630 C]
    exact hi
  change Module.finrank K (largeV630 T)+(actualSlice630 C).rank≤dV630 T+Module.finrank K A
  calc
    _ ≤ Module.finrank K (largeV630 T)+Module.finrank K ↥(augV630 T⊓A) := Nat.add_le_add_left hi' _
    _ = Module.finrank K (augV630 T)+Module.finrank K A := hd
    _ ≤ _ := Nat.add_le_add_right haug _

theorem knownAugU_mem630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (i:Fin 21)
    (hi:i∈knownAugU630 T):T.U i∈largeU630 T:=by
  have hOld:=rankOne_support3_bank C.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
    (by simp) (by rw [C.stations.C0];decide)
  rw [C.stations.C0] at hOld
  have hO(j:Fin 21) (hj:j∈C0set630):T.U j∈largeU630 T:=by
    apply in_sup_left630
    rw [←hOld]
    exact activeU_mem T _ _ hj
  have h4:=nativeAugU_large630 C (nativeAugU_4_630 C)
  have h11(hy:sy630 T≠0):T.U 11∈largeU630 T:=nativeAugU_large630 C (nativeAugU_11_630 C hy)
  have h12(hz:sz630 T≠0):T.U 12∈largeU630 T:=nativeAugU_large630 C (nativeAugU_12_630 C hz)
  by_cases hy:sy630 T=0 <;>by_cases hz:sz630 T=0
  all_goals fin_cases i <;> simp [knownAugU630,hy,hz] at hi
  all_goals first | exact h4 | exact h11 hy | exact h12 hz | exact hO _ (by decide)

theorem knownAugV_mem630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (i:Fin 21)
    (hi:i∈knownAugV630 T):T.V i∈largeV630 T:=by
  have hO(j:Fin 21) (hj:j∈C1set630):T.V j∈largeV630 T:=by
    apply in_sup_left630
    exact rankOne_support3_transpose_bank C.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by simp) (by rw [C.stations.C1];decide) j (C.stations.C1.symm▸hj)
  have h3:=nativeAugV_large630 C (nativeAugV_3_630 C)
  have h10(hx:sx630 T≠0):T.V 10∈largeV630 T:=nativeAugV_large630 C (nativeAugV_10_630 C hx)
  have h12(hz:sz630 T≠0):T.V 12∈largeV630 T:=nativeAugV_large630 C (nativeAugV_12_630 C hz)
  by_cases hx:sx630 T=0 <;>by_cases hz:sz630 T=0
  all_goals fin_cases i <;> simp [knownAugV630,hx,hz] at hi
  all_goals first | exact h3 | exact h10 hx | exact h12 hz | exact hO _ (by decide)

theorem slice_U_budget630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    let G:=activeUnknown630 T
    let d:=dU630 T
    let q:=Module.finrank K (labelSpan (K:=K) T.U G)
    let k:=(actualSlice630 C).rank
    (d+q≤k+4→d+G.card≤5)∧(d+q≤k+5→d+G.card≤8)∧(d+q≤k+6→d+G.card≤10):=by
  let G:=activeUnknown630 T
  let H:=G∪knownAugU630 T
  have hCard:H.card=G.card+dU630 T:=by
    rw [show H=G∪knownAugU630 T from rfl,Finset.card_union_of_disjoint
      (active_known_disj630 T _ (knownAugU_sub630 T)),knownAugU_card630]
  have hbank:∀i∈H,T.U i∈largeU630 T:=by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact in_sup_right630 (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · exact knownAugU_mem630 C i hi
  obtain ⟨h4,h5,h6⟩:=col_caps630 C.exact vec0 frame_vec0_ne730 _ le_sup_left H hbank
  let d:=dU630 T
  let q:=Module.finrank K (labelSpan (K:=K) T.U G)
  let k:=(actualSlice630 C).rank
  let m:=Module.finrank K (largeU630 T)
  have hd:m+k≤d+q:=largeU_dim630 C
  rw [hCard] at h4 h5 h6
  have bound4:m≤4→G.card+d≤5:=h4
  have bound5:m≤5→G.card+d≤8:=h5
  have bound6:m≤6→G.card+d≤10:=h6
  change (d+q≤k+4→d+G.card≤5)∧(d+q≤k+5→d+G.card≤8)∧(d+q≤k+6→d+G.card≤10)
  refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
  · have hh:m+k≤4+k:=hd.trans (by simpa only [Nat.add_comm k 4] using h)
    simpa only [Nat.add_comm d G.card] using bound4 (Nat.le_of_add_le_add_right hh)
  · have hh:m+k≤5+k:=hd.trans (by simpa only [Nat.add_comm k 5] using h)
    simpa only [Nat.add_comm d G.card] using bound5 (Nat.le_of_add_le_add_right hh)
  · have hh:m+k≤6+k:=hd.trans (by simpa only [Nat.add_comm k 6] using h)
    simpa only [Nat.add_comm d G.card] using bound6 (Nat.le_of_add_le_add_right hh)

theorem slice_V_budget630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    let G:=activeUnknown630 T
    let d:=dV630 T
    let q:=Module.finrank K (labelSpan (K:=K) T.V G)
    let k:=(actualSlice630 C).rank
    (d+q≤k+4→d+G.card≤5)∧(d+q≤k+5→d+G.card≤8)∧(d+q≤k+6→d+G.card≤10):=by
  let G:=activeUnknown630 T
  let H:=G∪knownAugV630 T
  have hCard:H.card=G.card+dV630 T:=by
    rw [show H=G∪knownAugV630 T from rfl,Finset.card_union_of_disjoint
      (active_known_disj630 T _ (knownAugV_sub630 T)),knownAugV_card630]
  have hbank:∀i∈H,T.V i∈largeV630 T:=by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact in_sup_right630 (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · exact knownAugV_mem630 C i hi
  obtain ⟨h4,h5,h6⟩:=row_caps630 C.exact vec1 frame_vec1_ne730 _ le_sup_left H hbank
  let d:=dV630 T
  let q:=Module.finrank K (labelSpan (K:=K) T.V G)
  let k:=(actualSlice630 C).rank
  let m:=Module.finrank K (largeV630 T)
  have hd:m+k≤d+q:=largeV_dim630 C
  rw [hCard] at h4 h5 h6
  have bound4:m≤4→G.card+d≤5:=h4
  have bound5:m≤5→G.card+d≤8:=h5
  have bound6:m≤6→G.card+d≤10:=h6
  change (d+q≤k+4→d+G.card≤5)∧(d+q≤k+5→d+G.card≤8)∧(d+q≤k+6→d+G.card≤10)
  refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
  · have hh:m+k≤4+k:=hd.trans (by simpa only [Nat.add_comm k 4] using h)
    simpa only [Nat.add_comm d G.card] using bound4 (Nat.le_of_add_le_add_right hh)
  · have hh:m+k≤5+k:=hd.trans (by simpa only [Nat.add_comm k 5] using h)
    simpa only [Nat.add_comm d G.card] using bound5 (Nat.le_of_add_le_add_right hh)
  · have hh:m+k≤6+k:=hd.trans (by simpa only [Nat.add_comm k 6] using h)
    simpa only [Nat.add_comm d G.card] using bound6 (Nat.le_of_add_le_add_right hh)

#print axioms slice_U_budget630
#print axioms slice_V_budget630
end M3Low630
