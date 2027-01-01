import FiniteZeroStation
import GenericTwoSource
import PolynomialDirections

/-! Literal grouping by projective rank-one dyads and the generic
evaluation low/high dichotomy. Depends on the verified D local
dependence and polynomial-generic direction interfaces. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I R:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype R] [DecidableEq I]

noncomputable def projectiveGroups (w:I→Matrix P R K) :
    Finset (Submodule K (Matrix P R K)) := by
  classical
  exact (Finset.univ.filter (fun i=>w i≠0)).image (fun i=>K∙w i)

abbrev ProjectiveGroup (w:I→Matrix P R K) :=
  {g // g∈projectiveGroups w}

noncomputable def groupRepresentative (w:I→Matrix P R K) (g:ProjectiveGroup w) : I := by
  classical
  exact Classical.choose (Finset.mem_image.mp g.property)

theorem groupRepresentative_spec (w:I→Matrix P R K) (g:ProjectiveGroup w) :
    w (groupRepresentative w g)≠0 ∧ K∙w (groupRepresentative w g)=g.val := by
  classical
  have hh:=Classical.choose_spec (Finset.mem_image.mp g.property)
  exact ⟨(Finset.mem_filter.mp hh.1).2,hh.2⟩

noncomputable def labelGroup (w:I→Matrix P R K) (i:I) : Option (ProjectiveGroup w) := by
  classical
  exact if hi:w i=0 then none else some
    ⟨K∙w i,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩⟩

theorem labelGroup_none_iff (w:I→Matrix P R K) (i:I) : labelGroup w i=none↔w i=0 := by
  classical
  by_cases hi:w i=0 <;> simp [labelGroup,hi]

theorem labelGroup_some_iff (w:I→Matrix P R K) (i:I) (g:ProjectiveGroup w) :
    labelGroup w i=some g↔w i≠0 ∧ K∙w i=g.val := by
  classical
  by_cases hi:w i=0 <;> simp [labelGroup,hi,Subtype.ext_iff]

theorem groupRepresentative_label (w:I→Matrix P R K) (g:ProjectiveGroup w) :
    labelGroup w (groupRepresentative w g)=some g :=
  (labelGroup_some_iff w _ g).mpr (groupRepresentative_spec w g)

theorem groupRepresentative_proportional (w:I→Matrix P R K) (i:I) (g:ProjectiveGroup w)
    (hi:labelGroup w i=some g) : ∃ c:K,c≠0 ∧ w i=c • w (groupRepresentative w g) := by
  have hi' := (labelGroup_some_iff w i g).mp hi
  have he : K∙w i=K∙w (groupRepresentative w g):=hi'.2.trans (groupRepresentative_spec w g).2.symm
  have hm : w i∈K∙w (groupRepresentative w g):=he ▸ Submodule.mem_span_singleton_self (w i)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c,?_,hc.symm⟩
  intro hz
  exact hi'.1 (by rw [←hc,hz,zero_smul])

noncomputable def labelWeight (w:I→Matrix P R K) (i:I) : K := by
  classical
  exact if h:∃ g:ProjectiveGroup w,labelGroup w i=some g then
    Classical.choose (groupRepresentative_proportional w i (Classical.choose h) (Classical.choose_spec h))
    else 0

theorem labelWeight_spec (w:I→Matrix P R K) (i:I) (g:ProjectiveGroup w)
    (hi:labelGroup w i=some g) : labelWeight w i≠0 ∧
      w i=labelWeight w i • w (groupRepresentative w g) := by
  classical
  let h:∃ g:ProjectiveGroup w,labelGroup w i=some g:=⟨g,hi⟩
  have he:Classical.choose h=g := Option.some.inj ((Classical.choose_spec h).symm.trans hi)
  have hs:=Classical.choose_spec (groupRepresentative_proportional w i (Classical.choose h) (Classical.choose_spec h))
  unfold labelWeight
  rw [dif_pos h]
  exact ⟨hs.1,by simpa only [he] using hs.2⟩

theorem dyadGroup_span (w:I→Matrix P R K) :
    Submodule.span K (Set.range w)=
      Submodule.span K (Set.range fun g:ProjectiveGroup w=>w (groupRepresentative w g)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases hi:labelGroup w i with
    | none =>
      rw [(labelGroup_none_iff w i).mp hi]
      exact Submodule.zero_mem _
    | some g =>
      rw [(labelWeight_spec w i g hi).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.subset_span ⟨groupRepresentative w g,rfl⟩

theorem dyadGroup_distinct (w:I→Matrix P R K) (g h:ProjectiveGroup w) (hgh:g≠h) :
    w (groupRepresentative w h)∉K∙w (groupRepresentative w g) := by
  intro he
  have hle:K∙w (groupRepresentative w h)≤K∙w (groupRepresentative w g) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr he
  have hEq:=Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_singleton (groupRepresentative_spec w g).1,
      finrank_span_singleton (groupRepresentative_spec w h).1])
  apply hgh
  apply Subtype.ext
  exact (groupRepresentative_spec w g).2.symm.trans (hEq.symm.trans (groupRepresentative_spec w h).2)

theorem dyad_equal_implies_first_proportional
    (a b:P→K) (r s:R→K) (ha:a≠0) (hr:r≠0)
    (c:K) (he:Matrix.vecMulVec a r=c • Matrix.vecMulVec b s) :
    ∃ d:K,d≠0 ∧ a=d • b := by
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr
  have hh : a=(c*s q/r q) • b := by
    funext p
    have hh' := congrFun (congrFun he p) q
    change a p*r q=c*(b p*s q) at hh'
    change a p=(c*s q/r q)*b p
    field_simp [hq]
    linear_combination hh'
  refine ⟨c*s q/r q,?_,hh⟩
  intro hz
  exact ha (by rw [hh,hz,zero_smul])

theorem mulVec_mem_pointBank (U:Matrix P Q K) (a:P→K)
    (hU:U∈pointBank a) (eta:Q→K) : U.mulVec eta∈K∙a := by
  have he : U.mulVec eta=∑ q,eta q • (fun p=>U p q) := by
    funext p
    simp [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun q _=>Submodule.smul_mem _ _ (hU q))

theorem generic_group_low_high
    (T:MatrixTape K P Q S I) (eta:Q→K)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (group:I→Option R) (axis:R→P→K) (hA:∀ j,axis j≠0)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (hgrp:∀ j,∀ i∈groupLabels group j,∃ c:K,c≠0 ∧ (T.U i).mulVec eta=c • axis j) :
    ∀ j,LowGroup T group axis j ∨ HighGroup T group j := by
  classical
  intro j
  by_cases hhigh:∃ i∈groupLabels group j,∀ b:P→K,b≠0→T.U i∉pointBank b
  · right
    obtain ⟨i0,hi0,hX⟩:=hhigh
    let X:=T.U i0
    have hprop (i:I) (hi:i∈groupLabels group j):∃ c:K,T.U i=c • X := by
      obtain ⟨c0,hc0,he0⟩:=hgrp j i0 hi0
      obtain ⟨c,hc,he⟩:=hgrp j i hi
      have hdep : ∀ p q,(X.mulVec eta) p*((T.U i).mulVec eta) q=
          (X.mulVec eta) q*((T.U i).mulVec eta) p := by
        intro p q
        rw [he0,he]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      have hloc:∀ x:Q→K,crossProp (X.mulVecLin x) ((T.U i).mulVecLin x):=
        hgen i0 i hdep
      have hX0:X.mulVecLin≠0 := by
        intro hz
        have hh:=LinearMap.congr_fun hz eta
        exact hne i0 hh
      rcases pointwise_dependent_maps X.mulVecLin (T.U i).mulVecLin hX0 hloc with ⟨c,hc⟩|⟨v,hv,hline⟩
      · refine ⟨c,?_⟩
        apply Matrix.mulVecLin_injective
        apply LinearMap.ext
        intro x
        rw [hc]
        change c • X.mulVec x=(c • X).mulVec x
        rw [Matrix.smul_mulVec]
      · exfalso
        apply hX v hv
        intro q
        have hh := (hline (Pi.single q 1)).1
        rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at hh
        exact hh
    let d:I→K := fun i=>if hi:i∈groupLabels group j then Classical.choose (hprop i hi) else 0
    exact ⟨X,d,(fun i hi=>by change T.U i=(if hi':i∈groupLabels group j then Classical.choose (hprop i hi') else 0) • X; rw [dif_pos hi]; exact Classical.choose_spec (hprop i hi)),hX⟩
  · left
    intro i hi
    have hlow:∃ b:P→K,b≠0 ∧ T.U i∈pointBank b := by
      by_contra! hn
      exact hhigh ⟨i,hi,hn⟩
    obtain ⟨b,hb,hU⟩:=hlow
    obtain ⟨c,hc,he⟩:=hgrp j i hi
    have hm:=mulVec_mem_pointBank (T.U i) b hU eta
    rw [he] at hm
    have hM:axis j∈K∙b := by
      have hh: c⁻¹ • (c • axis j)∈K∙b := (K∙b).smul_mem _ hm
      simpa [smul_smul,inv_mul_cancel₀ hc] using hh
    have heq:K∙axis j=K∙b := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hM)
      (by rw [finrank_span_singleton hb,finrank_span_singleton (hA j)])
    change T.U i∈columnBank (K∙axis j)
    rwa [heq]

#print axioms groupRepresentative_spec
#print axioms groupRepresentative_proportional
#print axioms labelWeight_spec
#print axioms dyadGroup_span
#print axioms dyadGroup_distinct
#print axioms dyad_equal_implies_first_proportional
#print axioms generic_group_low_high
end M3Integration
