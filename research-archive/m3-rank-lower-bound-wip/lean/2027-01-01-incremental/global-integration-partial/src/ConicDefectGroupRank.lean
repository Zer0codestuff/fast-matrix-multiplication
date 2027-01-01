import NativeConicGroupSupport
import NativeRowCaps

/-! Absorb a true relation in one conic group. Effective multiplicity
is lowered by one, and at most one extra singleton can be counted in
point/plane packing. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem corrected_group_rank_discount
    (g:I→Fin n) (w k:I→K) (b c:I→Fin 3→K)
    (j:Fin n) (hSup:∀ i,w i≠0→k i≠0→g i=j)
    (hRel:∑ i,(w i*k i) • b i=0)
    (hAct:∃ i,w i≠0 ∧ k i≠0)
    (hb:∀ i,w i≠0→b i≠0) :
    2≤(activeConicGroup g w j).card ∧
      (groupInnerMatrix g w b c j).rank≤(activeConicGroup g w j).card-1 := by
  classical
  let G:=activeConicGroup g w j
  let A:Matrix (Fin 3) {i // i∈G} K:=fun p i=>w i.val*b i.val p
  let B:Matrix {i // i∈G} (Fin 3) K:=fun i q=>c i.val q
  have he:groupInnerMatrix g w b c j=A*B := by
    rw [groupInnerMatrix_active_sum]
    ext p q
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    change (∑ i∈G,w i*(b i p*c i q))=∑ i:{i // i∈G},w i.val*b i.val p*c i.val q
    calc
      (∑ i∈G,w i*(b i p*c i q))=∑ i:{i // i∈G},w i.val*(b i.val p*c i.val q) :=
        Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>w i*(b i p*c i q))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _;ring
  let x:{i // i∈G}→K:=fun i=>k i.val
  obtain ⟨i0,hw0,hk0⟩:=hAct
  have hi0:i0∈G:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSup i0 hw0 hk0,hw0⟩
  have hx:x≠0:=fun h=>hk0 (congrFun h ⟨i0,hi0⟩)
  have hAx:A.mulVec x=0 := by
    funext p
    have h:=congrFun hRel p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    rw [←Finset.sum_subset (Finset.subset_univ G)] at h
    · change ∑ i:{i // i∈G},w i.val*b i.val p*k i.val=0
      rw [Finset.sum_subtype G (fun _=>Iff.rfl)] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _;ring
    · intro i _ hi
      by_cases hw:w i=0
      · simp [hw]
      · by_cases hk:k i=0
        · simp [hk]
        · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSup i hw hk,hw⟩))
  have hker:A.mulVecLin.ker≠⊥ := by
    intro h
    have hm:x∈A.mulVecLin.ker:=hAx
    rw [h,Submodule.mem_bot] at hm
    exact hx hm
  have hdim:1≤Module.finrank K A.mulVecLin.ker:=Submodule.one_le_finrank_iff.mpr hker
  have hRank:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hRank
  have hA0:A≠0 := by
    intro h
    apply hb i0 hw0
    funext p
    have hh:=congrFun (congrFun h p) ⟨i0,hi0⟩
    change w i0*b i0 p=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hw0
  have hAr:0<A.rank := by
    by_contra! h
    have hr:A.rank=0:=by omega
    apply hA0
    apply Matrix.mulVecLin_injective
    have he:Module.finrank K A.mulVecLin.range=0:=by rw [Matrix.finrank_range_mulVecLin,hr]
    have hz:A.mulVecLin=0:=LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
    simpa using hz
  have hM: (groupInnerMatrix g w b c j).rank≤A.rank:=by rw [he];exact Matrix.rank_mul_le_left _ _
  change 2≤G.card ∧ (groupInnerMatrix g w b c j).rank≤G.card-1
  omega

noncomputable def discountedGroupCount (g:I→Fin n) (w:I→K) (j0 j:Fin n):Nat :=
  if j=j0 then (activeConicGroup g w j).card-1 else (activeConicGroup g w j).card

theorem discountedGroupCount_sum (g:I→Fin n) (w:I→K) (j0:Fin n)
    (h0:1≤(activeConicGroup g w j0).card) (hs:(activeConicSupport w).card=16) :
    ∑ j,discountedGroupCount g w j0 j=15 := by
  classical
  have hterm(j:Fin n):discountedGroupCount g w j0 j+(if j=j0 then 1 else 0)=(activeConicGroup g w j).card := by
    by_cases h:j=j0
    · rw [h];simp [discountedGroupCount] <;> omega
    · simp [discountedGroupCount,h]
  have he:(∑ j:Fin n,(discountedGroupCount g w j0 j+(if j=j0 then 1 else 0)))=∑ j,(activeConicGroup g w j).card :=
    Finset.sum_congr rfl (fun j _=>hterm j)
  rw [Finset.sum_add_distrib,activeConicGroups_card_sum] at he
  simp at he
  omega

open Classical in
theorem discounted_singleton_capacity
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (j0:Fin n)
    (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hc:∀ i,w i≠0→g i≠j0→c i≠0)
    (H:Submodule K (Fin 3→K)) (cap:Nat)
    (hcap:∀ G:Finset I,(∀ i∈G,∀ p:Fin 3,(fun q=>T.U i p q)∈H)→G.card≤cap) :
    (Finset.univ.filter (fun j=>discountedGroupCount g w j0 j=1 ∧
      (groupInnerMatrix g w b c j).mulVecLin.range≤H)).card≤cap+1 := by
  classical
  choose i hi using hact
  have hei:Function.Injective i := by
    intro j k h
    calc j=g (i j):=(hi j).1.symm
      _=g (i k):=congrArg g h
      _=k:=(hi k).1
  let J:=Finset.univ.filter (fun j=>discountedGroupCount g w j0 j=1 ∧ (groupInnerMatrix g w b c j).mulVecLin.range≤H)
  let L:=J.erase j0
  let G:=L.map ⟨i,hei⟩
  have hG:∀ l∈G,∀ p:Fin 3,(fun q=>T.U l p q)∈H := by
    intro l hl p
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hl
    obtain ⟨hne,hJ⟩:=Finset.mem_erase.mp hj
    obtain ⟨_,hcard,hH⟩:=Finset.mem_filter.mp hJ
    have hcard':(activeConicGroup g w j).card=1 := by simpa [discountedGroupCount,hne] using hcard
    have hc':c (i j)≠0:=hc (i j) (hi j).2 (by rw [(hi j).1];exact hne)
    have hb:b (i j)∈H:=hH (activeConicGroup_singleton_image g w b c j (i j) (hi j) hcard' hc')
    change (fun q=>T.U (i j) p q)∈H
    rw [hU _ (hi j).2]
    change A (affineQuad (t (g (i j)))) p • b (i j)∈H
    exact H.smul_mem _ hb
  have h:=hcap G hG
  rw [Finset.card_map] at h
  have hJ:J.card≤L.card+1:=by
    by_cases hj:j0∈J
    · exact (Finset.card_erase_add_one hj).ge
    · simp [L,Finset.erase_eq_of_notMem hj]
  exact hJ.trans (Nat.add_le_add_right h 1)

set_option pp.fullNames true
#print axioms corrected_group_rank_discount
#print axioms discountedGroupCount_sum
#print axioms discounted_singleton_capacity
end M3Integration
