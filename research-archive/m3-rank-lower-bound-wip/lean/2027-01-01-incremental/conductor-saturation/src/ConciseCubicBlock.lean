import ChartCubicSymmetry
import RankOneNetCompression
/-! Full concise three-quadric symmetrizer-block obstruction, all three
possibilities for the maximum rank of a symmetrizer. The standard
rank-two chart is produced by `rank_two_chart_exists`, not assumed. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [Infinite K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K S]

def cubicSymmetrizerSpace (F : CubicNet K V S) : Submodule K (V→ₗ[K] S) where
  carrier := {T | ∀ u v w,F u v (T w)=F w v (T u)}
  zero_mem' := by intro u v w; simp
  add_mem' := by
    intro T U hT hU u v w
    change ∀ u v w,F u v (T w)=F w v (T u) at hT
    change ∀ u v w,F u v (U w)=F w v (U u) at hU
    simp only [LinearMap.add_apply,map_add,hT,hU]
  smul_mem' := by
    intro a T hT u v w
    change ∀ u v w,F u v (T w)=F w v (T u) at hT
    simp only [LinearMap.smul_apply,map_smul,hT]

theorem cubicSymmetrizerSpace_no_common_kernel (F : CubicNet K V S)
    (A B C D : V→ₗ[K] S) (hA : A∈cubicSymmetrizerSpace F) (hC : C∈cubicSymmetrizerSpace F)
    (hzero : ∀ u : V,∀ a b : K,u≠0→(a≠0∨b≠0)→mixedPairBlock A B C D (a•u,b•u)≠0) :
    ∀ u : V,u≠0→∃ T∈cubicSymmetrizerSpace F,T u≠0 := by
  intro u hu
  by_contra! hh
  exact hzero u 1 0 hu (Or.inl one_ne_zero) (by simp [mixedPairBlock,hh A hA,hh C hC])

theorem rank_le_two_of_nonbijective (T : V→ₗ[K] S)
    (hV : Module.finrank K V=3) (hS : Module.finrank K S=3) (h : ¬Function.Bijective T) :
    Module.finrank K T.range≤2 := by
  have hd := LinearMap.finrank_range_add_finrank_ker T
  rw [hV] at hd
  by_contra! hh
  have hk : T.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hi := LinearMap.ker_eq_bot.mp hk
  exact h ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T) (hV.trans hS.symm)).mp hi⟩

theorem concise_cubic_block_rank_le_four (F : CubicNet K V S)
    (hV : Module.finrank K V=3) (hS : Module.finrank K S=3)
    (hSym : ∀ u v s,F u v s=F v u s)
    (hCV : ∀ u : V,(∀ v s,F u v s=0)→u=0)
    (hCS : ∀ s : S,(∀ u v,F u v s=0)→s=0)
    (A B C D : V→ₗ[K] S) (hA : A∈cubicSymmetrizerSpace F) (hB : B∈cubicSymmetrizerSpace F)
    (hC : C∈cubicSymmetrizerSpace F) (hD : D∈cubicSymmetrizerSpace F)
    (hzero : ∀ u : V,∀ a b : K,u≠0→(a≠0∨b≠0)→mixedPairBlock A B C D (a•u,b•u)≠0)
    (hl : Module.finrank K (mixedPairBlock A C B D).range≤5) :
    Module.finrank K (mixedPairBlock A B C D).range≤4 := by
  classical
  let N := cubicSymmetrizerSpace F
  have hconc : ∀ u v : V,(∀ x s,F u x s=F v x s)→u=v := by
    intro u v he
    apply sub_eq_zero.mp
    apply hCV (u-v)
    intro x s
    simp [map_sub,LinearMap.sub_apply,he]
  have hker := cubicSymmetrizerSpace_no_common_kernel F A B C D hA hC hzero
  by_cases hinv : ∃ T∈N,Function.Bijective T
  · obtain ⟨T,hT,hbij⟩ := hinv
    let e := LinearEquiv.ofBijective T hbij
    exact symmetrized_block_rank_le_four (fun u v s=>F u v s) e hV hSym hconc hT A B C D hA hB hC hD hzero hl
  · have hnot (T : V→ₗ[K] S) (hT : T∈N) : ¬Function.Bijective T := fun ht=>hinv ⟨T,hT,ht⟩
    have hr (T : V→ₗ[K] S) (hT : T∈N) : Module.finrank K T.range≤2 :=
      rank_le_two_of_nonbijective T hV hS (hnot T hT)
    by_cases htwo : ∃ T∈N,Module.finrank K T.range=2
    · obtain ⟨T0,hT0,hT0r⟩ := htwo
      obtain ⟨eV,eS,hchart⟩ := rank_two_chart_exists T0 hV hS hT0r
      let M := N.map (chartMatrix eV eS)
      let Q := chartQuadrics F eV eS
      have href : rankTwoRef∈M := ⟨T0,hT0,chartMatrix_apply_ref eV eS T0 hchart⟩
      have hsing (T : Mat3 K) (hT : T∈M) : T.det=0 := by
        obtain ⟨U,hU,rfl⟩ := hT
        exact chartMatrix_det_zero_of_not_bijective eV eS U (hnot U hU)
      have hsym (T : Mat3 K) (hT : T∈M) : EntrySymmetrizer Q T := by
        obtain ⟨U,hU,rfl⟩ := hT
        exact chartQuadrics_symmetrizer F eV eS U hU
      have hcol : ∃ T∈M,T 0 2≠0∨T 1 2≠0∨T 2 2≠0 := by
        let u := eV (Pi.single 2 (1:K))
        have hu : u≠0 := by
          intro he
          have hh : (Pi.single 2 (1:K) : Fin 3→K)=0 := eV.injective (by simpa [u] using he)
          exact (one_ne_zero : (1:K)≠0) (by simpa using congrFun hh 2)
        obtain ⟨U,hU,huU⟩ := hker u hu
        let T := chartMatrix eV eS U
        refine ⟨T,⟨U,hU,rfl⟩,?_⟩
        by_contra! hn
        have he : T.mulVec (Pi.single 2 (1:K))=0 := by
          funext i
          fin_cases i
          · simpa [Matrix.mulVec_single_one,Matrix.transpose_apply] using hn.1
          · simpa [Matrix.mulVec_single_one,Matrix.transpose_apply] using hn.2.1
          · simpa [Matrix.mulVec_single_one,Matrix.transpose_apply] using hn.2.2
        change (chartMatrix eV eS U).mulVec (Pi.single 2 (1:K))=0 at he
        rw [chartMatrix_mulVec] at he
        apply huU
        apply eS.symm.injective
        simpa [u] using he
      have hsmall := singular_rankTwo_reference_block_rank_le_four M Q href hsing hsym
        (chartQuadrics_symmetric F eV eS hSym) (chartQuadrics_firstTwo_independent F eV eS hCS)
        (chartQuadrics_radical_nonzero F eV eS hCV) hcol
        (chartMatrix eV eS A) (chartMatrix eV eS B) (chartMatrix eV eS C) (chartMatrix eV eS D)
        ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ⟨C,hC,rfl⟩ ⟨D,hD,rfl⟩
      rwa [chartMixedPairBlock_rank] at hsmall
    · have h1 (T : V→ₗ[K] S) (hT : T∈N) : Module.finrank K T.range≤1 := by
        have hle := hr T hT
        by_contra! hh
        exact htwo ⟨T,hT,by omega⟩
      exact le_trans (rankOne_net_mixed_block_le_two N (by omega) h1 hker A B C D hA hB hC hD) (by omega)

#print axioms concise_cubic_block_rank_le_four
end M3Foundation
