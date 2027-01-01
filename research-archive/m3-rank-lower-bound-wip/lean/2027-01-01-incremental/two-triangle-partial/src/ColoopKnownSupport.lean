import ColoopDoubleTop
import CommonStarSandwichBase
import RankOneSupportSix

/-! Exact coefficients of a normalized single unknown selector.
The two old solo evaluations vanish, whereas the residual singleton
is a unit. Thus a rank-one coloop test can never have total support
at most four or equal to six. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem oldKnownSet_card_eq (G:Finset (Fin 11)) (J:Finset (Fin 10)):
    (oldKnownSet G J).card=G.card+J.card:=by
  classical
  rw [oldKnownSet,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
  · apply Finset.disjoint_left.mpr
    intro j hG hJ
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hG
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hJ
    contradiction

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)
def cLeft (_P:D.VColoopData i):Vec3 K:=(D.R.W i).col 2
def cRight (_P:D.VColoopData i):Vec3 K:=(D.R.U i).row 2

theorem cLeft_ne:P.cLeft≠0:=P.coloop_outer_left_nonzero
theorem cRight_ne:P.cRight≠0:=P.coloop_outer_right_nonzero

def knownBetaVector:Fin 11→K:=![P.cRight 0*(P.cLeft 0+P.cLeft 1),P.cLeft 1*P.cRight 1,
    P.cLeft 1*P.cRight 0,(P.cLeft 0+D.C.x 1*P.cLeft 2)*P.cRight 1,
    (P.cLeft 0+P.cLeft 1)*(-P.cRight 0+P.cRight 1+D.C.x 5*P.cRight 2),
    (P.cLeft 2-D.C.x 0*P.cLeft 1)*P.cRight 0,P.cLeft 2*P.cRight 1,0,0,
    P.cLeft 1*(P.cRight 2-D.C.x 4*P.cRight 0),(P.cLeft 0+P.cLeft 1)*P.cRight 2]

theorem coloop_beta_known_table (j:Fin 11):D.betaKnown P.B.val j=P.knownBetaVector j:=by
  rw [D.betaKnown_eq_raw]
  fin_cases j
  all_goals first
  | exact (D.normalized_V_raw_solos P.B).1
  | exact (D.normalized_V_raw_solos P.B).2
  | (rw [P.outer];simp [knownBetaVector,cLeft,cRight,M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
    M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
    M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,Fintype.sum_prod_type,Fin.sum_univ_succ] <;>ring)

noncomputable def coloopKnownSupport:Finset (Fin 11):=by
  classical
  exact Finset.univ.filter fun j=>P.knownBetaVector j≠0

noncomputable def coloopSupport:Finset TriangleSlots:=activeSlice (D.C.extend D.R).rotate.rotate P.B.val

theorem coloopSupport_eq:P.coloopSupport=oldKnownSet P.coloopKnownSupport {i}:=by
  classical
  ext j
  rcases j with j|j
  · rw [oldKnownSet_inl_iff]
    change (Sum.inl j∈activeSlice (D.C.extend D.R).rotate.rotate P.B.val)↔j∈P.coloopKnownSupport
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,coloopKnownSupport]
    change D.betaKnown P.B.val j≠0↔_
    rw [P.coloop_beta_known_table]
  · rw [oldKnownSet_inr_iff,Finset.mem_singleton]
    change (Sum.inr j∈activeSlice (D.C.extend D.R).rotate.rotate P.B.val)↔j=i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    change D.R.beta P.B.val j≠0↔_
    rw [P.beta_eval]
    by_cases h:j=i <;>simp [h]

theorem coloopSupport_card:P.coloopSupport.card=P.coloopKnownSupport.card+1:=by
  rw [P.coloopSupport_eq,oldKnownSet_card_eq,Finset.card_singleton]

theorem coloopSupport_ge_five:5≤P.coloopSupport.card:=by
  classical
  have hB:P.B.val=Matrix.vecMulVec P.cLeft P.cRight:=P.outer
  have hmin:=rankOne_support_mass D.exact.rotate.rotate P.cLeft P.cRight P.cLeft_ne P.cRight_ne
  rw [←hB] at hmin
  change 3≤P.coloopSupport.card at hmin
  have h4:=exact_noSupportFour D.exact.rotate.rotate (by decide) P.cLeft P.cRight P.cLeft_ne P.cRight_ne
  rw [←hB] at h4
  change P.coloopSupport.card≠4 at h4
  have h3:P.coloopSupport.card≠3:=by
    intro he
    have hatom:CAtom (D.C.extend D.R).rotate.rotate P.coloopSupport:=⟨he,P.cLeft,P.cRight,P.cLeft_ne,P.cRight_ne,by rw [←hB];rfl⟩
    obtain ⟨j,hj⟩:=D.coverB _ hatom
    have hi:Sum.inr i∈P.coloopSupport:=by rw [P.coloopSupport_eq,oldKnownSet_inr_iff];simp
    rw [hj] at hi
    exact stationSet_inr _ _ hi
  omega

theorem coloopSupport_ne_six:P.coloopSupport.card≠6:=by
  have h:=no_rankOne_support_six D.exact.rotate.rotate (by decide) P.cLeft P.cRight P.cLeft_ne P.cRight_ne
  have hB:P.B.val=Matrix.vecMulVec P.cLeft P.cRight:=P.outer
  rw [←hB] at h
  exact h

end VColoopData
end ExactTriangleChart
#print axioms oldKnownSet_card_eq
#print axioms ExactTriangleChart.VColoopData.coloop_beta_known_table
#print axioms ExactTriangleChart.VColoopData.coloopSupport_eq
#print axioms ExactTriangleChart.VColoopData.coloopSupport_ge_five
#print axioms ExactTriangleChart.VColoopData.coloopSupport_ne_six
end M3TwoTriangle
