import StationBasis

/-! The full-row-aggregate three-dimensional nine-label section splits
into three disjoint saturated native rank-one stations. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem outer_active_colPoint
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h:Function.Bijective (betaRestrict T G))
    (a:P→K) (r:S→K) (hC:Matrix.vecMulVec a r∈E) :
    colPoint T a (activeSlice T (Matrix.vecMulVec a r)) := by
  classical
  intro i hi q
  have hγ : T.gamma (Matrix.vecMulVec a r) i≠0 := (Finset.mem_filter.mp hi).2
  have hiG : i∈G := by
    by_contra hnot
    exact hγ (hE _ hC i hnot)
  let B:=insideDual T G h ⟨i,hiG⟩
  have he := insideDual_native T hT G E hE h ⟨i,hiG⟩ _ hC
  refine ⟨(T.gamma (Matrix.vecMulVec a r) i)⁻¹*∑ s,r s*B s q,?_⟩
  intro p
  have hh:=congrFun (congrFun he p) q
  change (∑ s,a p*r s*B s q)=T.gamma (Matrix.vecMulVec a r) i*T.U i p q at hh
  simp_rw [mul_assoc,←Finset.mul_sum] at hh
  calc
    T.U i p q = (T.gamma (Matrix.vecMulVec a r) i)⁻¹ *
        (T.gamma (Matrix.vecMulVec a r) i*T.U i p q) := by
      rw [←mul_assoc,inv_mul_cancel₀ hγ,one_mul]
    _ = _ := by rw [←hh]; ring

theorem support_union_two_tests
    (T:MatrixTape K P Q S I) (C D:Matrix P S K) :
    supported T (activeSlice T C ∪ activeSlice T D) (K∙C ⊔ K∙D) := by
  intro X hX i hi
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hX
  change T.gammaLin (x+y) i=0
  have hx0 := activeSlice_supported_span T C x hx i (fun he=>hi (Finset.mem_union_left _ he))
  have hy0 := activeSlice_supported_span T D y hy i (fun he=>hi (Finset.mem_union_right _ he))
  rw [map_add,Pi.add_apply]
  exact add_eq_zero_iff_eq_neg.mpr (by rw [show T.gammaLin x i=0 from hx0,show T.gammaLin y i=0 from hy0,neg_zero])

theorem same_axis_union_impossible [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (a b:P→K) (ha:a≠0) (hb:b≠0) (r s:S→K)
    (hli:LinearIndependent K (![r,s]:Fin 2→S→K))
    (hpa:colPoint T a (activeSlice T (Matrix.vecMulVec a r)))
    (hpb:colPoint T b (activeSlice T (Matrix.vecMulVec b s)))
    (he:K∙a=K∙b) : False := by
  classical
  let C:=Matrix.vecMulVec a r
  let D:=Matrix.vecMulVec b s
  let M:=activeSlice T C ∪ activeSlice T D
  let E:=K∙C ⊔ K∙D
  have hbline:b∈K∙a := he.symm ▸ Submodule.mem_span_singleton_self b
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hbline
  have hpM : colPoint T a M := by
    intro i hi q
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hpa i hi q
    · obtain ⟨d,hd⟩:=hpb i hi q
      refine ⟨d*c,fun p=>?_⟩
      rw [hd,←hc]
      simp [Pi.smul_apply,smul_eq_mul,mul_assoc]
  have h4:=weak_point4 hT hp hq hs hr a ha M hpM
  have hsup : supported T M E := support_union_two_tests T C D
  have hrE : r∈rowAggregate E :=
    outer_test_rowAggregate_contains a r ha E ((show K∙C≤E from le_sup_left) (Submodule.mem_span_singleton_self C))
  have hsE : s∈rowAggregate E :=
    outer_test_rowAggregate_contains b s hb E ((show K∙D≤E from le_sup_right) (Submodule.mem_span_singleton_self D))
  have hspan : Submodule.span K (Set.range (![r,s]:Fin 2→S→K))≤rowAggregate E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j <;> assumption
  have hh := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hh
  have hm := row_mass_to_V hT M E hsup
  have hv : Module.finrank K (activeV T M)≤M.card := by
    have he:=finrank_range_le_card (R:=K) (fun i:{i // i∈M}=>T.V i)
    rw [Fintype.card_coe] at he
    exact he
  rw [hq] at hm
  omega

theorem distinct_axis_disjoint
    (T:MatrixTape K P Q S I) (a b:P→K) (ha:a≠0) (hb:b≠0)
    (A B:Finset I) (hA:colPoint T a A) (hB:colPoint T b B)
    (hne:K∙a≠K∙b) (hU:∀ i∈A,T.U i≠0) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  have hui:=hU i hiA
  have hq : ∃ q:Q,(fun p=>T.U i p q)≠0 := by
    by_contra! hn
    apply hui
    ext p q
    exact congrFun (hn q) p
  obtain ⟨q,hq0⟩:=hq
  let v:P→K:=fun p=>T.U i p q
  obtain ⟨c,hc⟩:=hA i hiA q
  obtain ⟨d,hd⟩:=hB i hiB q
  have hva:v∈K∙a := Submodule.mem_span_singleton.mpr ⟨c,by funext p;exact (hc p).symm⟩
  have hvb:v∈K∙b := Submodule.mem_span_singleton.mpr ⟨d,by funext p;exact (hd p).symm⟩
  have heA:K∙v=K∙a := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem v (K∙a)).mpr hva) (by rw [finrank_span_singleton ha,finrank_span_singleton hq0])
  have heB:K∙v=K∙b := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem v (K∙b)).mpr hvb) (by rw [finrank_span_singleton hb,finrank_span_singleton hq0])
  exact hne (heA.symm.trans heB)

theorem rankone_station_Vrow [DecidableEq I]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (a:P→K) (r:S→K) (ha:a≠0) (hr:r≠0)
    (hq:Fintype.card Q=3) (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3) :
    ∀ i∈activeSlice T (Matrix.vecMulVec a r),T.V i∈(outerRightLin (K:=K) (P:=Q) r).range := by
  let E:=K∙Matrix.vecMulVec a r
  let G:=activeSlice T (Matrix.vecMulVec a r)
  have hcard:G.card=Fintype.card Q*Module.finrank K (colAggregate E) := by
    rw [h3,hq,outer_test_colAggregate a r hr,finrank_span_singleton ha,mul_one]
  apply local_col_output_saturation E (fun C _ A=>hT.mul_cycleAC A C) G
    (activeSlice_supported_span T _) hcard
  intro C hC A
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hC
  refine ⟨c • A.mulVec a,?_⟩
  ext q s
  change (c*∑ p,A q p*a p)*r s=∑ p,A q p*(c*(a p*r s))
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  congr 1
  funext p
  ring

theorem exists_three_stations [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix P S K))
    (hE:supported T G E) (h9:G.card=9) (hE3:Module.finrank K E=3)
    (hrow:Module.finrank K (rowAggregate E)=3) :
    ∃ ts:Basis (Fin 3) K (S→K),∃ axis:Fin 3→P→K,
      (∀ j,axis j≠0) ∧ (∀ j,Matrix.vecMulVec (axis j) (basisRow ts j)∈E) ∧
      (∀ j,colPoint T (axis j) (activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j)))) ∧
      (∀ j,∀ i∈activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j)),
        T.V i∈(outerRightLin (K:=K) (P:=Q) (basisRow ts j)).range) ∧
      G=Finset.univ.biUnion (fun j=>activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j))) := by
  classical
  have hβ := inside_beta_bijective hT G E hE h9 hq hs hrow
  obtain ⟨ts,axis,hA,hline⟩:=exists_evaluation_basis T hT G E hE hβ hs hrow
  have hC := eval_basis_testSpace_outers E hE3 ts axis hA hline
  let C (j:Fin 3):Matrix P S K := Matrix.vecMulVec (axis j) (basisRow ts j)
  let J (j:Fin 3):Finset I:=activeSlice T (C j)
  have hsub (j:Fin 3):J j⊆G := by
    intro i hi
    by_contra hnot
    exact (Finset.mem_filter.mp hi).2 (hE _ (hC j) i hnot)
  have hpoint (j:Fin 3):colPoint T (axis j) (J j) :=
    outer_active_colPoint hT G E hE hβ _ _ (hC j)
  have hne (j k:Fin 3) (hjk:j≠k):K∙axis j≠K∙axis k := by
    intro he
    exact same_axis_union_impossible hT hp hq hs hr _ _ (hA j) (hA k)
      _ _ (basisRow_independent_pair ts j k hjk) (hpoint j) (hpoint k) he
  have hU:=local_three_inside_U_nonzero hT E hE3 hp hq hs G hE h9
  have hd (j k:Fin 3) (hjk:j≠k):Disjoint (J j) (J k) :=
    distinct_axis_disjoint T _ _ (hA j) (hA k) _ _ (hpoint j) (hpoint k)
      (hne j k hjk) (fun i hi=>hU i (hsub j hi))
  have hmin (j:Fin 3):3≤(J j).card := by
    have hh:=native_col_mass hT (J j) (K∙C j) (activeSlice_supported_span T (C j))
    rw [hq,outer_test_colAggregate _ _ (basisRow_ne_zero ts j),finrank_span_singleton (hA j),mul_one] at hh
    exact hh
  let M:=Finset.univ.biUnion J
  have hM:M⊆G := by
    intro i hi
    obtain ⟨j,_,hij⟩:=Finset.mem_biUnion.mp hi
    exact hsub j hij
  have hMc:=Finset.card_le_card hM
  have hec : M.card=∑ j:Fin 3,(J j).card := by
    rw [Finset.card_biUnion]
    exact fun j _ k _ hjk=>hd j k hjk
  rw [Fin.sum_univ_three] at hec
  rw [h9] at hMc
  have h3 (j:Fin 3):(J j).card=3 := by
    have h0:=hmin 0
    have h1:=hmin 1
    have h2:=hmin 2
    fin_cases j
    · change (J 0).card=3; omega
    · change (J 1).card=3; omega
    · change (J 2).card=3; omega
  have hMG:G=M := by
    symm
    apply Finset.eq_of_subset_of_card_le hM
    rw [h9,hec,h3 0,h3 1,h3 2]
  refine ⟨ts,axis,hA,hC,hpoint,?_,hMG⟩
  intro j
  exact rankone_station_Vrow hT _ _ (hA j) (basisRow_ne_zero ts j) hq (h3 j)

#print axioms outer_active_colPoint
#print axioms support_union_two_tests
#print axioms same_axis_union_impossible
#print axioms distinct_axis_disjoint
#print axioms rankone_station_Vrow
#print axioms exists_three_stations
end M3SharpPlane
