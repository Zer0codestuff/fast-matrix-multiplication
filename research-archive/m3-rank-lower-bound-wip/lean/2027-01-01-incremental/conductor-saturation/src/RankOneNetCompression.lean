import BlockCompressionRank
/-! A rank-one matrix space without a common kernel has a common image
line. Proof via a single nonzero kernel test in the sum of two maps. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K V] [FiniteDimensional K S]

theorem kernel_le_of_rankOne_distinct (A B : V→ₗ[K] S)
    (hA : Module.finrank K A.range=1) (hB : Module.finrank K B.range=1)
    (hne : A.range≠B.range) (hs : Module.finrank K (A+B).range≤1) : A.ker≤B.ker := by
  intro x hx
  by_contra hb
  change A x=0 at hx
  have hbx : B x≠0 := hb
  have h0 : (A+B) x=B x := by simp [hx]
  have he : (A+B).range=B.range := by
    have hbspan : B.range=K∙B x := eq_span_singleton_of_mem_of_finrank_eq_one hB ⟨x,rfl⟩ hbx
    have hle : K∙B x≤(A+B).range := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,h0⟩
    rw [← hbspan] at hle
    exact (Submodule.eq_of_le_of_finrank_le hle (by rwa [hB])).symm
  apply hne
  have hle : A.range≤B.range := by
    rintro y ⟨v,rfl⟩
    have hmem : (A+B) v∈B.range := by rw [← he]; exact ⟨v,rfl⟩
    have hsub := B.range.sub_mem hmem (show B v∈B.range from ⟨v,rfl⟩)
    simpa using hsub
  exact Submodule.eq_of_le_of_finrank_le hle (by rw [hA,hB])

theorem rankOne_distinct_kernel_eq (A B : V→ₗ[K] S)
    (hA : Module.finrank K A.range=1) (hB : Module.finrank K B.range=1)
    (hne : A.range≠B.range) (hs : Module.finrank K (A+B).range≤1) : A.ker=B.ker :=
  le_antisymm (kernel_le_of_rankOne_distinct A B hA hB hne hs)
    (kernel_le_of_rankOne_distinct B A hB hA hne.symm (by rw [add_comm B A]; exact hs))

theorem rankOne_net_common_image (N : Submodule K (V→ₗ[K] S))
    (hV : 2≤Module.finrank K V)
    (hr : ∀ T∈N,Module.finrank K T.range≤1)
    (hker : ∀ u : V,u≠0→∃ T∈N,T u≠0) :
    ∃ L : Submodule K S, Module.finrank K L=1 ∧ ∀ T∈N,T.range≤L := by
  classical
  have hV0 : (⊤ : Submodule K V)≠⊥ := by
    intro he
    have hh : Module.finrank K (⊤ : Submodule K V)=0 := by rw [he,finrank_bot]
    rw [finrank_top] at hh
    omega
  obtain ⟨u,_,hu⟩ := (Submodule.ne_bot_iff _).mp hV0
  obtain ⟨A,hA,hAu⟩ := hker u hu
  have hrA : Module.finrank K A.range=1 := by
    have hpos : A.range≠⊥ := by
      intro he
      have hm : A u∈A.range := ⟨u,rfl⟩
      rw [he,Submodule.mem_bot] at hm
      exact hAu hm
    have hh := hr A hA
    by_contra! hbad
    exact hpos (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨A.range,hrA,?_⟩
  by_contra! hbad
  obtain ⟨B,hB,hBne⟩ := hbad
  have hrB : Module.finrank K B.range=1 := by
    have hh := hr B hB
    by_contra! hneq
    have hbot : B.range=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hBne
    rw [hbot]
    exact bot_le
  have hAB : A.range≠B.range := fun he=>hBne he.symm.le
  have hKB := rankOne_distinct_kernel_eq A B hrA hrB hAB (hr _ (N.add_mem hA hB))
  have hnonbot : A.ker≠⊥ := by
    intro he
    have hd := LinearMap.finrank_range_add_finrank_ker A
    rw [hrA,he,finrank_bot] at hd
    omega
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hnonbot
  obtain ⟨C,hC,hCx⟩ := hker x hx0
  have hrC : Module.finrank K C.range=1 := by
    have hpos : C.range≠⊥ := by
      intro he
      have hm : C x∈C.range := ⟨x,rfl⟩
      rw [he,Submodule.mem_bot] at hm
      exact hCx hm
    have hh := hr C hC
    by_contra! hneq
    exact hpos (Submodule.finrank_eq_zero.mp (by omega))
  by_cases he : C.range=A.range
  · have hne : B.range≠C.range := by rw [he]; exact hAB.symm
    have hKC := rankOne_distinct_kernel_eq B C hrB hrC hne (hr _ (N.add_mem hB hC))
    rw [hKB,hKC] at hx
    exact hCx hx
  · have hKC := rankOne_distinct_kernel_eq A C hrA hrC (fun hh=>he hh.symm) (hr _ (N.add_mem hA hC))
    rw [hKC] at hx
    exact hCx hx

theorem rankOne_net_mixed_block_le_two (N : Submodule K (V→ₗ[K] S))
    (hV : 2≤Module.finrank K V)
    (hr : ∀ T∈N,Module.finrank K T.range≤1)
    (hker : ∀ u : V,u≠0→∃ T∈N,T u≠0)
    (A B C D : V→ₗ[K] S) (hA : A∈N) (hB : B∈N) (hC : C∈N) (hD : D∈N) :
    Module.finrank K (mixedPairBlock A B C D).range≤2 := by
  obtain ⟨L,hL,himg⟩ := rankOne_net_common_image N hV hr hker
  have hle : (mixedPairBlock A B C D).range≤L.prod L := by
    rintro y ⟨⟨u,v⟩,rfl⟩
    exact ⟨L.add_mem (himg A hA ⟨u,rfl⟩) (himg B hB ⟨v,rfl⟩),
      L.add_mem (himg C hC ⟨u,rfl⟩) (himg D hD ⟨v,rfl⟩)⟩
  have hh := Submodule.finrank_mono hle
  rwa [(Submodule.prodEquiv L L).finrank_eq,Module.finrank_prod,hL] at hh

#print axioms rankOne_net_common_image
#print axioms rankOne_net_mixed_block_le_two
end M3Foundation
