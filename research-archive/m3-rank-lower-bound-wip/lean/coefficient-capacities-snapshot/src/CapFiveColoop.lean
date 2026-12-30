import PartialFullDoubleBank
/-! Exact native four-test equality obstruction from a single missing label
whose first held bank loses one independent direction. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem coeffHyperplane (T : MatrixTape K P Q S I)
    (E : Submodule K (Matrix P S K)) (i : I)
    (hi : coeffForm T E i≠0) :
    ∃ F : Submodule K (Matrix P S K),
      F≤E ∧ (∀ C∈F,T.gamma C i=0) ∧ Module.finrank K F+1=Module.finrank K E := by
  let F := (coeffForm T E i).ker.map E.subtype
  refine ⟨F,?_,?_,?_⟩
  · rintro C ⟨v,hv,rfl⟩
    exact v.property
  · rintro C ⟨v,hv,rfl⟩
    exact LinearMap.mem_ker.mp hv
  · have he := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective
      (coeffForm T E i).ker).finrank_eq
    have hh := nonzeroForm_ker_finrank (coeffForm T E i) hi
    change Module.finrank K (coeffForm T E i).ker=Module.finrank K F at he
    omega

theorem activeU_coloop_annihilator
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (F : Submodule K (Matrix P S K)) (G : Finset I) (hF : supported T G F)
    (i : I) (hi : T.U i∉activeU T G) :
    ∃ A : Matrix Q P K,A≠0 ∧ ∀ C∈F,A*C=0 := by
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hi
  obtain ⟨A,hA⟩ := traceLinearMap_surjective f
  refine ⟨A,?_,?_⟩
  · intro hz
    apply hf
    rw [← hA,hz,map_zero]
    rfl
  · intro C hC
    rw [← h.mul_cycleAC A C]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hjG : j∈G
    · have hz : T.alpha A j=0 := by
        change traceLinearMap A (T.U j)=0
        rw [hA]
        exact LinearMap.mem_ker.mp (hker (activeU_mem T G j hjG))
      simp [hz]
    · simp [hF C hC j hjG]

theorem annihilator_colAggregate_le
    (hp : Fintype.card P=3) (E : Submodule K (Matrix P S K))
    (A : Matrix Q P K) (hA : A≠0) (he : ∀ C∈E,A*C=0) :
    Module.finrank K (colAggregate E)≤2 := by
  have hle : colAggregate E≤A.mulVecLin.ker := by
    unfold colAggregate
    apply Submodule.span_le.mpr
    rintro v ⟨C,hC,s,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext q
    exact congrFun (congrFun (he C hC) q) s
  have han := matrix_mulVec_ker_ne_top hA
  have hlt : A.mulVecLin.ker < ⊤ := lt_of_le_of_ne le_top han
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,hp] at hd
  have hh := Submodule.finrank_mono hle
  omega

theorem activeU_erase_coloop [DecidableEq I] (T : MatrixTape K P Q S I)
    (G : Finset I) (i : I) (hi : i∈G)
    (hd : Module.finrank K (activeU T (G.erase i))<Module.finrank K (activeU T G)) :
    T.U i∉activeU T (G.erase i) := by
  intro he
  have hle : activeU T G≤activeU T (G.erase i) := by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    by_cases hj : j.val=i
    · simpa [hj] using he
    · exact activeU_mem T (G.erase i) j.val (Finset.mem_erase.mpr ⟨hj,j.property⟩)
  exact (not_le.mpr hd) (Submodule.finrank_mono hle)

theorem four_single_missing_coloop_impossible [DecidableEq I]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) (h4 : Module.finrank K E=4)
    (hG : G.card≤11) (i : I) (hi : i∈G) (hform : coeffForm T E i≠0)
    (hu : 8≤Module.finrank K (activeU T (G.erase i)))
    (hcoloop : T.U i∉activeU T (G.erase i)) : False := by
  obtain ⟨F,hFE,hFi,hFdim⟩ := coeffHyperplane T E i hform
  have hF : supported T (G.erase i) F := by
    intro C hC j hj
    by_cases he : j=i
    · subst j
      exact hFi C hC
    · exact hE C (hFE hC) j (fun hG=>hj (Finset.mem_erase.mpr ⟨he,hG⟩))
  obtain ⟨A,hA,hAC⟩ := activeU_coloop_annihilator h F (G.erase i) hF i hcoloop
  have hagg := annihilator_colAggregate_le hp F A hA hAC
  have hN := native_three_projected_U_budget hp hs (G.erase i) F
    (nativeThirdExact_of_exact h F) hF (by omega)
  rw [hq,Finset.card_erase_of_mem hi] at hN
  omega

theorem four_miss_one_forbidden [DecidableEq I] {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4) (hG : G.card≤11)
    (hc : Module.finrank K (colAggregate E)=3)
    {d : ℕ} (hr : Module.finrank K (rowAggregate E)=d) (hd : 1≤d)
    (C : Matrix P S K) (hC : C∈E) (hcr : Module.finrank K C.mulVecLin.range≤d-1)
    (i : I) (hi : i∈G) (hform : coeffForm T E i≠0)
    (hactive : activeSlice T C=G.erase i) : False := by
  have hU := col_mass_to_U h G E hE
  have hV := row_mass_to_V h G E hE
  have hlU := labelSpan_rank_loss (K:=K) T.U G (G.erase i) (Finset.erase_subset i G)
  have hlV := labelSpan_rank_loss (K:=K) T.V G (G.erase i) (Finset.erase_subset i G)
  change Module.finrank K (activeU T G)≤Module.finrank K (activeU T (G.erase i))+
    (G.card-(G.erase i).card) at hlU
  change Module.finrank K (activeV T G)≤Module.finrank K (activeV T (G.erase i))+
    (G.card-(G.erase i).card) at hlV
  have hSyl := native_slice_sylvester h C
  dsimp only at hSyl
  rw [hq,hc] at hU
  rw [hq,hr] at hV
  rw [hq,hactive,Finset.card_erase_of_mem hi] at hSyl
  have hg := Finset.card_erase_of_mem hi
  rw [hg] at hlU hlV
  have hu : Module.finrank K (activeU T (G.erase i))=8 := by omega
  have hcoloop := activeU_erase_coloop T G i hi (by omega : Module.finrank K (activeU T (G.erase i))<
    Module.finrank K (activeU T G))
  exact four_single_missing_coloop_impossible h hp hq hs G E hE h4 hG i hi hform (by omega) hcoloop

#print axioms four_single_missing_coloop_impossible
#print axioms four_miss_one_forbidden
end M3Native
