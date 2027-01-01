import ColoopKnownSupport
import ColoopZeroStarTerminal

/-! The both-zero shear coloop is now excluded directly by the
actual no-support-six theorem. No shared native-diagonal subtotal
lemma is needed: the literal support is always at most four or
exactly six, in every characteristic. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

theorem coloopStar_col_nonzero (h:D.VColoop i):P.cLeft 0≠0∨P.cLeft 2≠0:=by
  by_contra hn
  push_neg at hn
  apply D.VColoop_starW_ne i h
  funext j;fin_cases j
  · simpa [cLeft,maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,Matrix.col] using hn.1
  · simpa [cLeft,maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,Matrix.col] using hn.2

theorem coloopStar_row_nonzero (hmax:AtomBound6 (K:=K)) (h:D.VColoop i):P.cRight 0-P.cRight 1≠0∨P.cRight 2≠0:=by
  by_contra hn
  push_neg at hn
  apply D.VColoop_starU_ne hmax i h
  funext j;fin_cases j
  · simpa [cRight,maskEval,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.ev_sub,Matrix.row] using hn.1
  · simpa [cRight,maskEval,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.ev_sub,Matrix.row] using hn.2

theorem coloopKnown_small_false (G:Finset (Fin 11)) (hG:G.card≤3)
    (h:P.coloopKnownSupport⊆G):False:=by
  have hcard:=P.coloopSupport_card
  have h5:=P.coloopSupport_ge_five
  have hm:=Finset.card_le_card h
  omega

theorem coloopKnown_five_false (G:Finset (Fin 11)) (hG:G.card=5)
    (h:P.coloopKnownSupport=G):False:=by
  apply P.coloopSupport_ne_six
  rw [P.coloopSupport_card,h,hG]

include P in
theorem bothzero_coloop_impossible (hmax:AtomBound6 (K:=K)) (h:D.VColoop i)
    (hx1:D.C.x 1=0) (hx5:D.C.x 5=0):False:=by
  classical
  have ht:=D.VColoop_tops_zero hmax i h
  have hM:=P.doubleTop_zero_of_topzero (Or.inl ht.1)
  have he:P.B.val=dyad P.cLeft P.cRight:=P.outer
  rw [he,hx1,hx5] at hM
  obtain ⟨hb0,hb1,hb2,hb3⟩:=doubleTop_zero_dyad 0 0 P.cLeft P.cRight hM
  have hProd:P.cLeft 0*(P.cRight 1-P.cRight 0)=0:=by simpa using hb1
  have hW:=P.coloopStar_col_nonzero h
  have hU:=P.coloopStar_row_nonzero hmax h
  by_cases ht0:P.cLeft 0=0
  · by_cases ht1:P.cLeft 1=0
    · apply P.coloopKnown_small_false {5,6} (by decide)
      intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1] at hk ⊢
    · have hr0:P.cRight 0=0:=(mul_eq_zero.mp hb0).resolve_left ht1
      have ht2:P.cLeft 2≠0:=hW.resolve_left (by simp [ht0])
      by_cases hr1:P.cRight 1=0
      · apply P.coloopKnown_small_false {9,10} (by decide)
        intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1,ht2,hr0,hr1] at hk ⊢
      · by_cases hr2:P.cRight 2=0
        · apply P.coloopKnown_small_false {1,4,6} (by decide)
          intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1,ht2,hr0,hr1,hr2] at hk ⊢
        · apply P.coloopKnown_five_false {1,4,6,9,10} (by decide)
          ext k;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1,ht2,hr0,hr1,hr2]
  · have hr1:P.cRight 1=P.cRight 0:=sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left ht0)
    by_cases hr0:P.cRight 0=0
    · apply P.coloopKnown_small_false {9,10} (by decide)
      intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,hr1,hr0] at hk ⊢
    · have ht1:P.cLeft 1=0:=(mul_eq_zero.mp hb0).resolve_right hr0
      have hr2:P.cRight 2≠0:=hU.resolve_left (by simp [hr1])
      by_cases ht2:P.cLeft 2=0
      · apply P.coloopKnown_small_false {0,3,10} (by decide)
        intro k hk;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1,ht2,hr1,hr0,hr2] at hk ⊢
      · apply P.coloopKnown_five_false {0,3,5,6,10} (by decide)
        ext k;fin_cases k <;>simp [coloopKnownSupport,knownBetaVector,hx1,hx5,ht0,ht1,ht2,hr1,hr0,hr2]

end VColoopData
variable (D:ExactTriangleChart K)

theorem VColoop_shears_nontrivial (hmax:AtomBound6 (K:=K)) (i:Fin 10) (h:D.VColoop i):
    D.C.x 1≠0∨D.C.x 5≠0:=by
  by_contra hn
  push_neg at hn
  obtain ⟨P⟩:=D.VColoop_selector i h
  exact P.bothzero_coloop_impossible hmax h hn.1 hn.2

end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.bothzero_coloop_impossible
#print axioms ExactTriangleChart.VColoop_shears_nontrivial
end M3TwoTriangle
