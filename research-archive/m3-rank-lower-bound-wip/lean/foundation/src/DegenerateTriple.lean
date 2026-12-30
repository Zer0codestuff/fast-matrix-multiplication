import SymmetricTriple
/-! Rank-one-normal three-dimensional native test space: exact literal
pivot deletion, certified by a kernel inclusion rather than changing a tape. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def rowApply (a : P → K) : Matrix P Q K →ₗ[K] (Q → K) where
  toFun M := Matrix.vecMul a M
  map_add' A B := Matrix.vecMul_add A B a
  map_smul' t A := by simp [Matrix.vecMul_smul]

theorem rowApply_outer (a b : P → K) (r : Q → K) :
    rowApply a (Matrix.vecMulVec b r) = dotProduct a b • r :=
  Matrix.vecMul_vecMulVec a b r

def rowApplyPair (s t : S → K) : Matrix S Q K →ₗ[K] ((Q → K) × (Q → K)) :=
    (rowApply s).prod (rowApply t)

theorem rowApplyPair_surjective (s t x y : S → K)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1) :
    Function.Surjective (rowApplyPair (Q := Q) s t) := by
  intro v
  refine ⟨pairEmbed x y v,?_⟩
  apply Prod.ext
  · change rowApply s (Matrix.vecMulVec x v.1+Matrix.vecMulVec y v.2)=v.1
    simp [map_add,rowApply_outer,hsx,hsy]
  · change rowApply t (Matrix.vecMulVec x v.1+Matrix.vecMulVec y v.2)=v.2
    simp [map_add,rowApply_outer,htx,hty]

theorem native_mul_sum_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Matrix P S K) (B : Matrix S Q K) (G : Finset I)
    (hz : ∀ i ∉ G,T.gamma C i=0) :
    (∑ i ∈ G,(T.beta B i*T.gamma C i) • T.U i) = C*B := by
  rw [← h.mul_cycleCB C B]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  simp [hz i hnot]

/-- Every projected physical row in a rank-one test with nonzero projection
lies in the span of the corresponding projected active literal U labels. -/
theorem row_pivot_span {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (b bp : P → K) (s x : S → K)
    (hb : dotProduct bp b=1) (hs : dotProduct s x=1)
    (hz : ∀ i ∉ G, T.gamma (Matrix.vecMulVec b s) i=0) :
    Submodule.span K (Set.range fun i : {i // i ∈ G} => rowApply bp (T.U i)) = ⊤ := by
  classical
  apply top_unique
  intro r hr
  let B := Matrix.vecMulVec x r
  have he := native_mul_sum_support h (Matrix.vecMulVec b s) B G hz
  have hf : rowApply bp (Matrix.vecMulVec b s * B) = r := by
    simp [B,Matrix.vecMulVec_mul_vecMulVec,hs,rowApply_outer,hb]
  have hsum := congrArg (rowApply bp) he
  rw [hf,map_sum] at hsum
  rw [← hsum]
  simp_rw [map_smul]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

/-- Exact top-row slice identity after deleting independent projected U
pivots: all remaining V coefficient annihilation implies native zero. -/
theorem kernel_after_row_pivots [DecidableEq I] {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G J : Finset I) (hJ : J ⊆ G)
    (bp : P → K) (hli : LinearIndependent K (fun i : {i // i ∈ J} => rowApply bp (T.U i)))
    (C : Matrix P S K) (hC : ∀ i ∉ G,T.gamma C i=0)
    (B : Matrix S Q K) (hB : betaRestrict T (G \ J) B=0)
    (hproj : rowApply bp (C*B)=0) : C*B=0 := by
  classical
  have hsum : (∑ i ∈ J,(T.beta B i*T.gamma C i) • T.U i) = C*B := by
    rw [← native_mul_sum_support h C B G hC]
    apply Finset.sum_subset hJ
    intro i hi hnot
    have he : T.beta B i = 0 := congrFun hB ⟨i,Finset.mem_sdiff.mpr ⟨hi,hnot⟩⟩
    simp [he]
  have hzero := congrArg (rowApply bp) hsum
  rw [hproj,map_sum] at hzero
  simp_rw [map_smul] at hzero
  have hzero' : (∑ i : {i // i∈J}, (T.beta B i*T.gamma C i) • rowApply bp (T.U i)) = 0 := by
    exact (Finset.sum_subtype J (fun _ => Iff.rfl) (fun i : I => (T.beta B i*T.gamma C i) • rowApply bp (T.U i))).symm.trans hzero
  have hc := Fintype.linearIndependent_iff.mp hli _ hzero'
  rw [← hsum]
  apply Finset.sum_eq_zero
  intro i hi
  have he := hc ⟨i,hi⟩
  simp [he]

theorem degenerate_test_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (a b ap bp : P → K) (s t x y : S → K)
    (hpa : dotProduct ap a=1) (hqa : dotProduct bp a=0) (hqb : dotProduct bp b=1)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1)
    (hz : ∀ i ∉ G,T.gamma (Matrix.vecMulVec a s) i=0 ∧
      T.gamma (Matrix.vecMulVec a t) i=0 ∧ T.gamma (Matrix.vecMulVec b s) i=0) :
    3*Fintype.card Q ≤ G.card := by
  classical
  obtain ⟨J,hJ,hli,hcard⟩ := finset_span_basis (K := K) G (fun i => rowApply bp (T.U i))
  rw [row_pivot_span h G b bp s x hqb hsx (fun i hi => (hz i hi).2.2),
    finrank_top,Module.finrank_fintype_fun_eq_card] at hcard
  have hker : (betaRestrict T (G \ J)).ker ≤ (rowApplyPair (Q := Q) s t).ker := by
    intro B hB
    have hB' := LinearMap.mem_ker.mp hB
    have hp (r : S → K) : rowApply bp (Matrix.vecMulVec a r * B)=0 := by
      rw [Matrix.vecMulVec_mul,rowApply_outer,hqa,zero_smul]
    have h1 := kernel_after_row_pivots h G J hJ bp hli (Matrix.vecMulVec a s)
      (fun i hi => (hz i hi).1) B hB' (hp s)
    have h2 := kernel_after_row_pivots h G J hJ bp hli (Matrix.vecMulVec a t)
      (fun i hi => (hz i hi).2.1) B hB' (hp t)
    have hs0 : rowApply s B=0 := by
      have hh := congrArg (rowApply ap) h1
      rw [Matrix.vecMulVec_mul,rowApply_outer,hpa,one_smul] at hh
      simpa only [rowApply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMul_zero] using hh
    have ht0 : rowApply t B=0 := by
      have hh := congrArg (rowApply ap) h2
      rw [Matrix.vecMulVec_mul,rowApply_outer,hpa,one_smul] at hh
      simpa only [rowApply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMul_zero] using hh
    exact LinearMap.mem_ker.mpr (Prod.ext hs0 ht0)
  have hkd := Submodule.finrank_mono hker
  have hr1 := LinearMap.finrank_range_add_finrank_ker (betaRestrict T (G \ J))
  have hr2 := LinearMap.finrank_range_add_finrank_ker (rowApplyPair (Q := Q) s t)
  rw [LinearMap.range_eq_top.mpr (rowApplyPair_surjective s t x y hsx hsy htx hty),
    finrank_top,Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at hr2
  have hr3 := Submodule.finrank_le (betaRestrict T (G \ J)).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr hJ] at hr3
  have hle := Finset.card_le_card hJ
  omega

#print axioms rowApplyPair_surjective
#print axioms row_pivot_span
#print axioms kernel_after_row_pivots
#print axioms degenerate_test_support
end M3Native
