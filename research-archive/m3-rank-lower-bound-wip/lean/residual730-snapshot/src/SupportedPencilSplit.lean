import RegularSplitClassification
import RankOnePairGeometry
import MMRank.RankOneMatrixSpaces
/-! Regularity and splitting of a noncommon 2D test space with at most
seven supported labels, after trimming identically inactive coordinates. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem activeV_finrank_le730 (T:MatrixTape K P Q S I) (G:Finset I) :
    Module.finrank K (activeV T G)≤G.card:=by
  have he:=finrank_range_le_card (R:=K) (fun i:{j // j∈G}=>T.V i.val)
  rw [Fintype.card_coe] at he
  exact he

theorem rank_le_colAggregate730 (E:Submodule K (Matrix P S K))
    (C:Matrix P S K) (hC:C∈E) : C.rank≤Module.finrank K (colAggregate E):=by
  have hle:C.mulVecLin.range≤colAggregate E:=by
    rintro _ ⟨v,rfl⟩
    change C.mulVec v∈colAggregate E
    have he:C.mulVec v=∑ s,v s • (fun p=>C p s):=by
      funext p
      simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [he]
    apply Submodule.sum_mem
    intro s hs
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C,hC,s,rfl⟩)
  have he:=Submodule.finrank_mono hle
  rwa [Matrix.finrank_range_mulVecLin] at he

theorem supported_pencil_splits730 {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (hG:G.card≤7) (hq:Fintype.card Q=3)
    (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h2:Module.finrank K E=2)
    (hc:2≤Module.finrank K (colAggregate E))
    (hr:2≤Module.finrank K (rowAggregate E)) :
    ∃ a b:P→K,∃ r s:S→K,
      a≠0∧b≠0∧r≠0∧s≠0∧K∙a≠K∙b∧K∙r≠K∙s∧
      E=K∙Matrix.vecMulVec a r⊔K∙Matrix.vecMulVec b s := by
  classical
  have hc' := native_col_mass h G E hE
  have hr' := (row_mass_to_V h G E hE).trans (activeV_finrank_le730 T G)
  rw [hq] at hc' hr'
  have hc2 : Module.finrank K (colAggregate E)=2:=by omega
  have hr2 : Module.finrank K (rowAggregate E)=2:=by omega
  have hreg:∃ C∈E,C.rank=2:=by
    by_contra hn
    have hrank:∀ C∈E,C.rank≤1:=by
      intro C hC
      have hh:=rank_le_colAggregate730 E C hC
      rw [hc2] at hh
      have hn' : C.rank≠2:=fun he=>hn ⟨C,hC,he⟩
      omega
    rcases MMRank.rank_le_one_space_common_factor E hrank with ⟨a,ha⟩|⟨r,hr⟩
    · have hle:colAggregate E≤K∙a:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨C,hC,s,rfl⟩
        obtain ⟨v,rfl⟩:=ha C hC
        exact Submodule.mem_span_singleton.mpr ⟨v s,by funext p; simp [Matrix.vecMulVec_apply,mul_comm]⟩
      have he:=Submodule.finrank_mono hle
      have hcap:Module.finrank K (K∙a)≤1:=by
        by_cases ha0:a=0
        · rw [ha0,Submodule.span_zero_singleton,finrank_bot];omega
        · rw [finrank_span_singleton ha0]
      omega
    · have hle:rowAggregate E≤K∙r:=by
        change colAggregate (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap)≤K∙r
        apply Submodule.span_le.mpr
        rintro _ ⟨C,hC,p,rfl⟩
        obtain ⟨D,hD,rfl⟩:=Submodule.mem_map.mp hC
        obtain ⟨u,rfl⟩:=hr D hD
        exact Submodule.mem_span_singleton.mpr ⟨u p,by funext s; simp [Matrix.vecMulVec_apply]⟩
      have he:=Submodule.finrank_mono hle
      have hcap:Module.finrank K (K∙r)≤1:=by
        by_cases hr0:r=0
        · rw [hr0,Submodule.span_zero_singleton,finrank_bot];omega
        · rw [finrank_span_singleton hr0]
      omega
  let G' := G.filter (fun i=>∃ C∈E,T.gamma C i≠0)
  have hG':G'.card≤8:=(Finset.card_filter_le _ _).trans (by omega)
  have hE':supported T G' E:=by
    intro C hC i hi
    by_cases hmem:i∈G
    · by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨hmem,⟨C,hC,hn⟩⟩)
    · exact hE C hC i hmem
  have ha':∀ i∈G',∃ C∈E,T.gamma C i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  exact regular_supported_pencil_splits h G' hG' hq E hE' h2 hc2 hr2 ha' hreg

#print axioms activeV_finrank_le730
#print axioms rank_le_colAggregate730
#print axioms supported_pencil_splits730
end M3Low223
