import NativeRankOneGroupMass
import SelectorRankOne
/-! All literal dual bases consist of rank-one physical tests only if
the native support is at least inner-width times test dimension. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]
variable {T:MatrixTape K P Q S I} {G:Finset I}
variable {E:Submodule K (Matrix P S K)} {d:ℕ}

def hasColEdge (b:LiteralTestBasis T G E d) (a:Fin d→P→K) (i:Fin d) : Prop :=
  ∃ j,j≠i∧LiteralAdj b i j∧K∙a i=K∙a j

def hasRowEdge (b:LiteralTestBasis T G E d) (r:Fin d→S→K) (i:Fin d) : Prop :=
  ∃ j,j≠i∧LiteralAdj b i j∧K∙r i=K∙r j

noncomputable def literalRankOneKey (b:LiteralTestBasis T G E d)
    (a:Fin d→P→K) (r:Fin d→S→K) (i:Fin d) :
    Sum (Submodule K (P→K)) (Sum (Submodule K (S→K)) (Fin d)) := by
  classical
  exact if hasColEdge b a i then Sum.inl (K∙a i)
    else if hasRowEdge b r i then Sum.inr (Sum.inl (K∙r i))
    else Sum.inr (Sum.inr i)

theorem literalRankOneKey_eq_on_edge
    (b:LiteralTestBasis T G E d)
    (hAll:∀ B:LiteralTestBasis T G E d,∀ i,(B.test i).val.rank≤1)
    (a:Fin d→P→K) (r:Fin d→S→K) (ha:∀ i,a i≠0) (hr:∀ i,r i≠0)
    (hOuter:∀ i,(b.test i).val=Matrix.vecMulVec (a i) (r i))
    (i j:Fin d) (he:LiteralAdj b i j) :
    literalRankOneKey b a r i=literalRankOneKey b a r j := by
  classical
  by_cases hij:i=j
  · rw [hij]
  rcases literalAdj_common_line b hAll a r ha hr hOuter i j hij he with hc|hs
  · have hi:hasColEdge b a i:=⟨j,Ne.symm hij,he,hc⟩
    have hj:hasColEdge b a j:=⟨i,hij,literalAdj_symm b he,hc.symm⟩
    simp [literalRankOneKey,hi,hj,hc]
  · have hi:hasRowEdge b r i:=⟨j,Ne.symm hij,he,hs⟩
    have hj:hasRowEdge b r j:=⟨i,hij,literalAdj_symm b he,hs.symm⟩
    have hci:¬hasColEdge b a i:=by
      rintro ⟨k,hki,hik,hca⟩
      exact literalAdj_no_mixed_row_col b hAll a r ha hr hOuter j i k (Ne.symm hij) (Ne.symm hki)
        (literalAdj_symm b he) hik hs.symm hca
    have hcj:¬hasColEdge b a j:=by
      rintro ⟨k,hkj,hjk,hca⟩
      exact literalAdj_no_mixed_row_col b hAll a r ha hr hOuter i j k hij (Ne.symm hkj) he hjk hs hca
    simp [literalRankOneKey,hi,hj,hci,hcj,hs]

theorem literalRankOneKey_class (b:LiteralTestBasis T G E d) (a:Fin d→P→K) (r:Fin d→S→K)
    (i:Fin d) :
    (∀ j,literalRankOneKey b a r i=literalRankOneKey b a r j→K∙a i=K∙a j) ∨
    (∀ j,literalRankOneKey b a r i=literalRankOneKey b a r j→K∙r i=K∙r j) := by
  classical
  by_cases hi:hasColEdge b a i
  · left
    intro j he
    by_cases hj:hasColEdge b a j
    · simpa [literalRankOneKey,hi,hj] using he
    · by_cases hr:hasRowEdge b r j <;> simp [literalRankOneKey,hi,hj,hr] at he
  · by_cases hri:hasRowEdge b r i
    · right
      intro j he
      by_cases hj:hasColEdge b a j
      · simp [literalRankOneKey,hi,hri,hj] at he
      · by_cases hrj:hasRowEdge b r j
        · simpa [literalRankOneKey,hi,hri,hj,hrj] using he
        · simp [literalRankOneKey,hi,hri,hj,hrj] at he
    · left
      intro j he
      by_cases hj:hasColEdge b a j
      · simp [literalRankOneKey,hi,hri,hj] at he
      · by_cases hrj:hasRowEdge b r j
        · simp [literalRankOneKey,hi,hri,hj,hrj] at he
        · have hij:i=j:=by simpa [literalRankOneKey,hi,hri,hj,hrj] using he
          rw [hij]

theorem native_all_literal_bases_rankOne_mass
    (h:T.BrentExact) (hE:supported T G E) (hd:Module.finrank K E=d)
    (hAll:∀ B:LiteralTestBasis T G E d,∀ i,(B.test i).val.rank≤1) :
    Fintype.card Q*d≤G.card := by
  classical
  obtain ⟨b⟩:=exists_literalTestBasis h G E hE d hd
  have hn(i:Fin d):(b.test i).val≠0:=fun he=>b.test.ne_zero i (Subtype.ext he)
  have hRank(i:Fin d):Module.finrank K (b.test i).val.mulVecLin.range≤1 := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hAll b i
  choose a r ha hr hOuter using fun i:Fin d=>M3PlaneFilter.matrix_rank_one_outer (b.test i).val (hn i) (hRank i)
  exact native_rankOne_partition_mass h hE b a r ha hr hOuter
    (literalRankOneKey b a r) (literalRankOneKey_eq_on_edge b hAll a r ha hr hOuter)
    (literalRankOneKey_class b a r)

#print axioms native_all_literal_bases_rankOne_mass
end M3Native
