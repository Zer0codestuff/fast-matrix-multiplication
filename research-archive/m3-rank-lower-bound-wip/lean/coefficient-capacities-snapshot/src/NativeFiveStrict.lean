import NativeFiveRankTwoChart
import NativeFiveRegularTripleRank
import NativeAllRankOneBases
/-! Unconditional strict native five-dimensional test rank ≥14 at
matrix-multiplication inner width three. This is the lower-bound-only
statement needed for weak ordinary coefficient capacity four ≤7. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K Q I:Type*} [Field K] [IsAlgClosed K] [Fintype Q] [Fintype I] [Nonempty Q]

theorem square_rank_three_det_ne_zero (C:Matrix (Fin 3) (Fin 3) K) (h:C.rank=3) :
    C.det≠0 := by
  have ht : C.mulVecLin.range=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin,h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hs : Function.Surjective C.mulVec:=LinearMap.range_eq_top.mp ht
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs))

theorem native_five14
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) : 14≤G.card := by
  classical
  by_contra! h13'
  have h13 : G.card≤13:=by omega
  by_cases hall:∀ B:LiteralTestBasis T G E 5,∀ i,(B.test i).val.rank≤1
  · have hh:=native_all_literal_bases_rankOne_mass h hE h5 hall
    rw [hq] at hh
    omega
  push_neg at hall
  obtain ⟨b,k,hk0⟩:=hall
  have hNoPair : ∀ J:Finset (Fin 5),J.card≤2→∀ C∈b.cut J,C.det=0 := by
    intro J hJ C hC
    by_contra hn
    have hc : 2-J.card≤(Finset.univ\J).card := by
      rw [Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨L,hL,hLc⟩:=Finset.exists_subset_card_eq hc
    let J':=J∪L
    have hJL:J⊆J':=Finset.subset_union_left
    have hd:Disjoint J L:=by
      apply Finset.disjoint_left.mpr
      intro i hi hiL
      exact (Finset.mem_sdiff.mp (hL hiL)).2 hi
    have hJ' : J'.card=2 := by
      rw [show J'=J∪L from rfl,Finset.card_union_of_disjoint hd,hLc]
      omega
    exact native_five_regular_pair_impossible h hq G E hE h5 h13 b J' hJ' C (b.cut_mono hJL hC) hn
  have hk2 : (b.test k).val.rank=2 := by
    have hmax := Matrix.rank_le_card_width (b.test k).val
    rw [Fintype.card_fin] at hmax
    by_contra hn
    have he : (b.test k).val.rank=3 := by omega
    exact square_rank_three_det_ne_zero _ he (hNoPair {k} (by simp) _ (b.test_mem_cut {k} k (by simp)))
  have hSing : ∀ L:Finset (Fin 5),k∈L→L.card≤3→∀ C∈b.cut L,C.det=0 := by
    intro L hk hL C hC
    by_contra hn
    have hh:=native_regular_cut_rank_le_one h hq G E hE h13 b hNoPair L hL k hk C hC hn
    omega
  have hh:=native_five_ranktwo_basis14 h hq G E hE h5 b k hk2 hSing
  omega

#print axioms native_five14
end M3Native
