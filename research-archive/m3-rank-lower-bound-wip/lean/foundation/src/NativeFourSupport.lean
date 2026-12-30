import NativeThree
/-! Active-support counting and coefficient separation for the native
four-dimensional test bound. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

section RankLoss
variable {X : Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]

def labelSpan (v : I → X) (G : Finset I) : Submodule K X :=
  Submodule.span K (Set.range fun i : {i // i∈G} => v i)

theorem labelSpan_union [DecidableEq I] (v : I → X) (G J : Finset I) :
    labelSpan (K := K) v (G∪J) = labelSpan (K := K) v G ⊔ labelSpan (K := K) v J := by
  classical
  unfold labelSpan
  rw [← Submodule.span_union]
  congr 1
  ext a; constructor
  · rintro ⟨i,rfl⟩
    rcases Finset.mem_union.mp i.property with hi|hi
    · exact Or.inl ⟨⟨i,hi⟩,rfl⟩
    · exact Or.inr ⟨⟨i,hi⟩,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨⟨i,Finset.mem_union_left _ i.property⟩,rfl⟩
    · exact ⟨⟨i,Finset.mem_union_right _ i.property⟩,rfl⟩

theorem labelSpan_rank_loss (v : I → X) (G J : Finset I) (hJ : J⊆G) :
    Module.finrank K (labelSpan (K := K) v G) ≤
      Module.finrank K (labelSpan (K := K) v J) + (G.card-J.card) := by
  classical
  have he : J ∪ (G \ J) = G := Finset.union_sdiff_of_subset hJ
  have hd := Submodule.finrank_add_le_finrank_add_finrank (labelSpan (K := K) v J)
    (labelSpan (K := K) v (G \ J))
  rw [← labelSpan_union,he] at hd
  have hl := finrank_range_le_card (R := K) (fun i : {i // i∈G\J} => v i)
  rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr hJ] at hl
  change Module.finrank K (labelSpan (K := K) v (G \ J)) ≤ G.card-J.card at hl
  omega

end RankLoss

theorem activeSlice_subset {T : MatrixTape K P Q S I} (G : Finset I)
    {E : Submodule K (Matrix P S K)} (hE : supported T G E) {C : Matrix P S K} (hC : C∈E) :
    activeSlice T C⊆G := by
  classical
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (hE C hC i hn)

theorem native_test_active_loss {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (C : Matrix P S K) (hC : C∈E) :
    Fintype.card Q*(Module.finrank K (colAggregate E)+Module.finrank K (rowAggregate E)) ≤
      G.card + (G.card-(activeSlice T C).card) +
      Fintype.card Q * Module.finrank K C.mulVecLin.range := by
  have hsub := activeSlice_subset G hE hC
  have hc := col_mass_to_U h G E hE
  have hr := row_mass_to_V h G E hE
  have hu := labelSpan_rank_loss (K := K) T.U G (activeSlice T C) hsub
  have hv := labelSpan_rank_loss (K := K) T.V G (activeSlice T C) hsub
  change Module.finrank K (activeU T G) ≤ Module.finrank K (activeU T (activeSlice T C)) +
    (G.card-(activeSlice T C).card) at hu
  change Module.finrank K (activeV T G) ≤ Module.finrank K (activeV T (activeSlice T C)) +
    (G.card-(activeSlice T C).card) at hv
  have hs := native_slice_sylvester h C
  dsimp only at hs
  have hc' := Finset.card_le_card hsub
  rw [Nat.mul_add]
  omega

def coeffForm (T : MatrixTape K P Q S I)
    (E : Submodule K (Matrix P S K)) (i : I) : E →ₗ[K] K :=
  (LinearMap.proj i).comp (T.gammaLin.domRestrict E)

noncomputable def supportUnion (T : MatrixTape K P Q S I)
    (G : Finset I) (E : Submodule K (Matrix P S K)) : Finset I := by
  classical
  exact G.filter (fun i => coeffForm T E i≠0)

theorem supportUnion_subset (T : MatrixTape K P Q S I)
    (G : Finset I) (E : Submodule K (Matrix P S K)) : supportUnion T G E⊆G := by
  classical
  exact Finset.filter_subset _ _

theorem supportUnion_supported {T : MatrixTape K P Q S I} (G : Finset I)
    (E : Submodule K (Matrix P S K)) (hE : supported T G E) :
    supported T (supportUnion T G E) E := by
  classical
  intro C hC i hi
  by_cases hG : i∈G
  · have hf : coeffForm T E i=0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨hG,hn⟩)
    exact LinearMap.congr_fun hf ⟨C,hC⟩
  · exact hE C hC i hG

theorem supportUnion_form_nonzero (T : MatrixTape K P Q S I)
    (G : Finset I) (E : Submodule K (Matrix P S K)) :
    ∀ i∈supportUnion T G E, coeffForm T E i≠0 := by
  classical
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem nonzeroForm_surjective {X : Type*} [AddCommGroup X] [Module K X]
    (f : X →ₗ[K] K) (hf : f≠0) : Function.Surjective f := by
  have h : ∃ x,f x≠0 := by
    by_contra hn
    push_neg at hn
    exact hf (LinearMap.ext (fun x => hn x))
  obtain ⟨x,hx⟩ := h
  intro y
  refine ⟨(y/f x) • x,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

theorem nonzeroForm_ker_finrank {X : Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (f : X →ₗ[K] K) (hf : f≠0) :
    Module.finrank K f.ker + 1 = Module.finrank K X := by
  have hh := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (nonzeroForm_surjective f hf),finrank_top,Module.finrank_self] at hh
  omega

/-- Two distinct nonzero coefficient forms cannot be proportional when
a 4D test uses at most ten labels. -/
theorem four_form_nonproportional {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4) (hr : G.card≤10)
    (i j : I) (hi : i∈G) (hj : j∈G) (hij : i≠j)
    (hfi : coeffForm T E i≠0) :
    ∀ c : K, coeffForm T E j ≠ c • coeffForm T E i := by
  classical
  intro c he
  let F := (coeffForm T E i).ker.map E.subtype
  let J := (G.erase i).erase j
  have hF : Module.finrank K F=3 := by
    have hk := nonzeroForm_ker_finrank (coeffForm T E i) hfi
    have hm := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective
      (coeffForm T E i).ker).finrank_eq
    change Module.finrank K (coeffForm T E i).ker=Module.finrank K F at hm
    omega
  have hsupp : supported T J F := by
    intro C hC k hk
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hC
    have hv0 := LinearMap.mem_ker.mp hv
    by_cases hki : k=i
    · subst k
      exact hv0
    by_cases hkj : k=j
    · subst k
      have hh := LinearMap.congr_fun he v
      change T.gamma v.val j = c* (coeffForm T E i v) at hh
      rw [hv0,mul_zero] at hh
      exact hh
    · have hnot : k∉G := by
        intro hG
        exact hk (Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr ⟨hki,hG⟩⟩)
      exact hE v.val v.property k hnot
  have hh := native_three h hp hs J F hsupp hF
  rw [hq] at hh
  have hc : J.card=G.card-2 := by
    simp [J,Finset.card_erase_of_mem hi,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩)]
    omega
  omega

#print axioms native_test_active_loss
#print axioms supportUnion_supported
#print axioms four_form_nonproportional
end M3Native
