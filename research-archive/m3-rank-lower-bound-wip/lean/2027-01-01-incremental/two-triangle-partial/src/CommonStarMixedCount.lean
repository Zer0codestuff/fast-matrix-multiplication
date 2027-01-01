import CommonStarDirectionCounts

/-! The new third C test (e2, d e0−c e2) is supported on exactly
the old C union, at most one known exterior label (8) and the
zero-top residual bank. If c≠0 the third native aggregate is full,
so at least ten labels are necessary. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def thirdRow (l:Vec2 K):Vec3 K:=![l 1,0,-l 0]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def thirdKnown (_D:ExactTriangleChart K) (l:Vec2 K):Finset (Fin 11):=by
  classical
  exact if l 1=0 then {0,1,2,4,9,10} else {0,1,2,4,8,9,10}

noncomputable def thirdSupport (l:Vec2 K):Finset TriangleSlots:=oldKnownSet (D.thirdKnown l) (D.starOut l)

theorem third_gamma (i:TriangleSlots) (l:Vec2 K):
    (D.C.extend D.R).gamma (thirdStation (thirdRow l)) i=
      l 1*(D.C.extend D.R).W i 0 2-l 0*(D.C.extend D.R).W i 2 2:=by
  classical
  simp [MatrixTape.gamma,thirdStation,thirdRow,dyad,Matrix.vecMulVec_apply,Fin.sum_univ_succ] <;>ring

theorem third_gamma_residual_iff (i:Fin 10) (l:Vec2 K) (hl:l≠0):
    (D.C.extend D.R).gamma (thirdStation (thirdRow l)) (Sum.inr i)≠0↔i∈D.starOut l:=by
  classical
  let v:=maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)
  have he:(D.C.extend D.R).gamma (thirdStation (thirdRow l)) (Sum.inr i)=-(l 0*v 1-l 1*v 0):=by
    rw [D.third_gamma]
    simp [v,maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,
      M3Foundation.TwoTriangle.Chart.extend] <;>ring
  rw [he,neg_ne_zero]
  change l 0*v 1-l 1*v 0≠0↔i∈D.starOut l
  have hm:i∈D.starOut l↔v∉K∙l:=by simp [starOut,v]
  rw [hm]
  constructor
  · intro hn h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    rw [←hc] at hn
    simp [Pi.smul_apply,smul_eq_mul] at hn
    exact hn (by ring)
  · exact pair_det_ne_of_not_span l v hl

theorem third_gamma_known_support (i:Fin 11) (l:Vec2 K) (hi:i∉D.thirdKnown l):
    (D.C.extend D.R).gamma (thirdStation (thirdRow l)) (Sum.inl i)=0:=by
  classical
  rw [D.third_gamma]
  change l 1*D.C.W i 0 2-l 0*D.C.W i 2 2=0
  by_cases hd:l 1=0
  · fin_cases i <;>simp [thirdKnown,hd] at hi
    all_goals simp [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,hd]
  · fin_cases i <;>simp [thirdKnown,hd] at hi
    all_goals simp [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,hd]

theorem third_supported (l:Vec2 K) (hl:l≠0) (i:TriangleSlots) (hi:i∉D.thirdSupport l):
    (D.C.extend D.R).gamma (thirdStation (thirdRow l)) i=0:=by
  classical
  rcases i with i|i
  · exact D.third_gamma_known_support i l (fun hm=>hi ((oldKnownSet_inl_iff _ _ _).mpr hm))
  · by_contra hn
    exact hi ((oldKnownSet_inr_iff _ _ _).mpr ((D.third_gamma_residual_iff i l hl).mp hn))

theorem thirdOldC_subset (l:Vec2 K) (j:Fin 2):stationSet (Cidx j)⊆D.thirdSupport l:=by
  classical
  intro i hi
  rcases i with i|i
  · apply (oldKnownSet_inl_iff _ _ _).mpr
    by_cases hd:l 1=0
    · have hsub:stationSet (Cidx j)⊆oldKnownSet {0,1,2,4,9,10} ∅:=by fin_cases j <;>decide
      rw [thirdKnown,if_pos hd]
      exact (oldKnownSet_inl_iff _ _ _).mp (hsub hi)
    · have hsub:stationSet (Cidx j)⊆oldKnownSet {0,1,2,4,8,9,10} ∅:=by fin_cases j <;>decide
      rw [thirdKnown,if_neg hd]
      exact (oldKnownSet_inl_iff _ _ _).mp (hsub hi)
  · exact False.elim (stationSet_inr _ _ hi)

theorem mixed_star_exact_three (h2:Module.finrank K D.codeVf=2) (l:Vec2 K) (hl:l≠0)
    (h:∀i:Fin 10,maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)≠0→
      maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)∈K∙l):
    l 0≠0∧l 1≠0∧(D.starOut l)=D.fwdZeroU∧D.fwdZeroU.card=3:=by
  classical
  have hz:=D.commonStar_zero_count_le_three h2
  have ho:=D.starOut_card_le_three h2 l h
  have hc:l 0≠0:=by intro he;have hh:=D.centralStar_count l he;omega
  have hrow:(thirdRow l) 2≠0:=neg_ne_zero.mpr hc
  have h10:=D.thirdStation_support_not_old (thirdRow l) hrow (D.thirdSupport l)
    (D.third_supported l hl) (D.thirdOldC_subset l 0) (D.thirdOldC_subset l 1)
  have hcard:=oldKnownSet_card_le (D.thirdKnown l) (D.starOut l)
  change (D.thirdSupport l).card≤_ at hcard
  have hd:l 1≠0:=by
    intro he
    have hh:(D.thirdKnown l).card=6:=by simp [thirdKnown,he]
    omega
  have hk:(D.thirdKnown l).card=7:=by simp [thirdKnown,hd]
  have h3:(D.starOut l).card=3:=by omega
  have hsub:=D.starOut_subset_zero l h
  refine ⟨hc,hd,Finset.eq_of_subset_of_card_le hsub (by omega),?_⟩
  have he:=Finset.card_le_card hsub
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.third_gamma_residual_iff
#print axioms ExactTriangleChart.third_supported
#print axioms ExactTriangleChart.mixed_star_exact_three
end M3TwoTriangle
