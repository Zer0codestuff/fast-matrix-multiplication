import AdjacentPivotGeometry
/-! Coordinate form of universal strong point-capacity three. Every pivot
and direction below is extracted from the hypothetical exact offender. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [Nonempty S] [DecidableEq I] [DecidableEq Q] [DecidableEq S]

noncomputable def pairPivot (T : MatrixTape K (Option (Fin 2)) Q S I) (i j : I)
    (hi : i∉pointLabels T) (hj : j∉pointLabels T)
    (hi0 : dColumn T i≠0) (hj0 : dColumn T j∉K ∙ dColumn T i) : Pivot T := by
  classical
  have hij : i≠j := fun he=>hj0 (he ▸ Submodule.subset_span (by simp))
  refine ⟨{i,j},by simp [hij],?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro k hk hpair
    simp only [Finset.mem_insert,Finset.mem_singleton] at hpair
    rcases hpair with he|he
    · subst k; exact hi hk
    · subst k; exact hj hk
  · change LinearIndepOn K (dColumn T) (↑({i,j} : Finset I) : Set I)
    rw [show (↑({i,j} : Finset I) : Set I)={i,j} by simp]
    apply (linearIndepOn_pair_iff _ hij hi0).mpr
    intro c he
    exact hj0 (Submodule.mem_span_singleton.mpr ⟨c,he⟩)

theorem pairPivot_val (T : MatrixTape K (Option (Fin 2)) Q S I) (i j : I)
    (hi : i∉pointLabels T) (hj : j∉pointLabels T)
    (hi0 : dColumn T i≠0) (hj0 : dColumn T j∉K ∙ dColumn T i) :
    (pairPivot T i j hi hj hi0 hj0).val={i,j} := rfl

omit [DecidableEq I] in
theorem lineOut_mem (T : MatrixTape K (Option (Fin 2)) Q S I) (w : S→K) (k : I) (hk : k∈lineOut T w) :
    k∉pointLabels T ∧ dColumn T k∉K ∙ w := by
  classical
  have hh := Finset.mem_filter.mp hk
  exact ⟨(Finset.mem_sdiff.mp hh.1).2,hh.2⟩

/-- Four point labels contradict the critical adjacent-pivot geometry. -/
theorem no_four_coordinate_labels
    {T : MatrixTape K (Option (Fin 2)) Q S I} (h : T.IsMinimal)
    (hq : Fintype.card Q=3) (hs : Fintype.card S=3) (hr : Fintype.card I=21)
    (h4 : (pointLabels T).card=4) : False := by
  classical
  obtain ⟨eta,heta,hgood⟩ := offender_common_direction T h.1 hq hs hr h4
  have hD := offender_lane_dim h.1 (by decide) hq hs hr h4
  obtain ⟨j,j',hj,hj',hj0,hj'0⟩ := offender_two_pivots_exist hD
  let Z := lineOut T (dColumn T j)
  have hZc : 4≤Z.card := offender_local_line_cap h (by decide) hq hs hr h4 (dColumn T j)
    (dColumn_mem_outsideLane T j hj) hj0
  have hZ (k : I) (hk : k∈Z) : k∉pointLabels T ∧ dColumn T k∉K ∙ dColumn T j := by
    exact lineOut_mem T (dColumn T j) k hk
  have hZj (k : I) (hk : k∈Z) : k≠j := fun he=>(hZ k hk).2 (he ▸ Submodule.subset_span (by simp))
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0<Z.card from by omega)
  let J := pairPivot T j k hj (hZ k hk).1 hj0 (hZ k hk).2
  have hJval : J.val={j,k} := rfl
  have hRet (l : I) : l∈pivotRetained T J↔l∉pointLabels T ∧ l≠j ∧ l≠k := by
    simp [pivotRetained,hJval,not_or,and_comm,and_left_comm,and_assoc]
  have hZerase : 3≤(Z.erase k).card := by rw [Finset.card_erase_of_mem hk]; omega
  obtain ⟨l₀,hl₀⟩ := Finset.card_pos.mp (show 0<(Z.erase k).card from by omega)
  have hl₀Z := (Finset.mem_erase.mp hl₀).2
  have hl₀k := (Finset.mem_erase.mp hl₀).1
  let J₀ := pairPivot T j l₀ hj (hZ l₀ hl₀Z).1 hj0 (hZ l₀ hl₀Z).2
  have hkRet₀ : k∈pivotRetained T J₀ := by
    simp [pivotRetained,show J₀.val={j,l₀} from rfl,(hZ k hk).1,hZj k hk,Ne.symm hl₀k]
  have hbk : rawDualEval T eta k≠0 := (hgood J₀).2.2.1 ⟨k,hkRet₀⟩
  have hfind : ∃ l∈Z.erase k,rawDualEval T eta l∉K ∙ rawDualEval T eta k := by
    by_contra! hn
    let Rg := (Finset.univ : Finset ↥(pivotRetained T J)).filter (fun i=>i.val∈Z.erase k)
    have hRg : Rg.image Subtype.val=Z.erase k := by
      ext x
      constructor
      · rintro hh
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        have hxZ := (Finset.mem_erase.mp hx).2
        have hxR := (hRet x).mpr ⟨(hZ x hxZ).1,hZj x hxZ,(Finset.mem_erase.mp hx).1⟩
        exact Finset.mem_image.mpr ⟨⟨x,hxR⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    have hcard : Rg.card=(Z.erase k).card := by rw [← hRg,Finset.card_image_of_injective _ Subtype.val_injective]
    have hrJ : Fintype.card ↥(pivotRetained T J)=15 := by rw [Fintype.card_coe,pivotRetained_card T J hr h4]
    have hh := rectangle_V_eval_cap (pivotTape_exact h.1 J).rotate.rotate hs hq (by omega) eta (hgood J)
      Rg (rawDualEval T eta k) hbk (fun i hi=>hn i.val (Finset.mem_filter.mp hi).2)
    omega
  obtain ⟨l,hl,hbl⟩ := hfind
  have hlZ := (Finset.mem_erase.mp hl).2
  have hlk := (Finset.mem_erase.mp hl).1
  let J' := pairPivot T j l hj (hZ l hlZ).1 hj0 (hZ l hlZ).2
  have hJ'val : J'.val={j,l} := rfl
  have hRet' (i : I) : i∈pivotRetained T J'↔i∉pointLabels T ∧ i≠j ∧ i≠l := by
    simp [pivotRetained,hJ'val,not_or,and_comm,and_left_comm,and_assoc]
  have hlRet : l∈pivotRetained T J := (hRet l).mpr ⟨(hZ l hlZ).1,hZj l hlZ,hlk⟩
  have hkRet' : k∈pivotRetained T J' := (hRet' k).mpr ⟨(hZ k hk).1,hZj k hk,Ne.symm hlk⟩
  have hzl : pivotResidual T J eta l≠0 := (hgood J).1 ⟨l,hlRet⟩
  have hbkl : rawDualEval T eta k∉K ∙ rawDualEval T eta l := by
    intro hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
    have hc0 : c≠0 := by intro he; exact hbk (by rw [← hc,he,zero_smul])
    apply hbl
    refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
    rw [← hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

  have hspan : (K ∙ dColumn T j)⊔(K ∙ dColumn T l)=outsideLane T (pointLabels T) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply sup_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (dColumn_mem_outsideLane T j hj)
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (dColumn_mem_outsideLane T l (hZ l hlZ).1)
    · rw [Submodule.finrank_sup_span_singleton (hZ l hlZ).2,finrank_span_singleton hj0,hD]
  let Δ := correctionDifference T J J' eta
  let z := pivotResidual T J eta l
  have hΔj : Δ (dColumn T j)=0 := by
    change correctionDifference T J J' eta (dColumn T j)=0
    rw [← residual_difference]
    rw [pivotResidual_zero T J eta j (by simp [hJval]),pivotResidual_zero T J' eta j (by simp [hJ'val]),sub_self]
  have hΔl : Δ (dColumn T l)=z := by
    change correctionDifference T J J' eta (dColumn T l)=z
    rw [← residual_difference,pivotResidual_zero T J' eta l (by simp [hJ'val]),sub_zero]
  have hdiff (i : I) (hi : i∈pivotRetained T J ∨ i=k) :
      pivotResidual T J eta i-pivotResidual T J' eta i∈K ∙ z := by
    have hi0 : i∉pointLabels T := by
      rcases hi with hi|he
      · exact ((hRet i).mp hi).1
      · subst i; exact (hZ k hk).1
    have hd := dColumn_mem_outsideLane T i hi0
    rw [← hspan] at hd
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hd
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [residual_difference,← hxy,show correctionDifference T J J' eta=Δ from rfl,map_add,map_smul,map_smul,hΔj,hΔl,smul_zero,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨b,rfl⟩
  obtain ⟨C⟩ := exists_regular_pivot h hq hs hr h4 eta heta J (hgood J)
  obtain ⟨C'⟩ := exists_regular_pivot h hq hs hr h4 eta heta J' (hgood J')
  exact adjacent_certificate_contradiction T hs J J' eta C C' k l hkRet' hlRet
    (pivotResidual_zero T J eta k (by simp [hJval])) (pivotResidual_zero T J' eta l (by simp [hJ'val])) hzl hbkl
    (fun i hi hil => (hRet' i).mpr ⟨((hRet i).mp hi).1,((hRet i).mp hi).2.1,hil⟩) hdiff

theorem strong_point3_coordinate_minimal
    {T : MatrixTape K (Option (Fin 2)) Q S I} (h : T.IsMinimal)
    (hq : Fintype.card Q=3) (hs : Fintype.card S=3) (hr : Fintype.card I=21) :
    (pointLabels T).card≤3 := by
  have hc := pointLabels_cap T h.1 (by decide) hq hs (by omega)
  by_contra hn
  exact no_four_coordinate_labels h hq hs hr (by omega)

#print axioms no_four_coordinate_labels
#print axioms strong_point3_coordinate_minimal
end M3Native
