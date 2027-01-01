import TriangleSupportSets
import CommonStarSandwichCoords

/-! Four zero top masks force a native annihilator of dimension≥5.
The two exact physical sandwich probes force its entries through
at most four free coordinates when x5 is nonzero. When x5 is zero,
its first two columns have dimension at most three, giving a
common-row pencil of dimension at least two. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem star_gFive_zero_gSix_nonzero (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4):D.gFive=0∧D.gSix≠0:=by
  classical
  obtain ⟨B,hB,hβ⟩:=D.starSupport_all_active h2 hz (Sum.inl 5) ((oldKnownSet_inl_iff _ _ _).mpr (by decide))
  have h10:=D.Vactive_ann_B10_zero B hB
  have h20:B 2 0≠0:=by
    change D.betaKnown B 5≠0 at hβ
    rw [D.betaKnown5 B,h10,mul_zero,sub_zero] at hβ
    exact hβ
  have hf:=D.star_sandwich_20 B hB
  have hf0:D.gFive=0:=(mul_eq_zero.mp hf).resolve_right h20
  have hs:=D.star_sandwich_21 B hB
  rw [hf0,zero_mul,zero_add] at hs
  refine ⟨hf0,?_⟩
  intro he;rw [he,zero_mul] at hs;exact h20 hs.symm

theorem star_ann_constraints (B:Mat3 K) (hB:B∈D.StarAnn) (hf:D.gFive=0):
    B 1 0=0 ∧ D.gSix*B 2 1=B 2 0 ∧ B 0 1=B 0 0-D.C.x 1*(B 2 1-B 2 0) ∧
      B 0 1+D.C.x 5*B 0 2=B 0 0 ∧ B 2 1+D.C.x 5*B 2 2=B 2 0*D.fFiveQ:=by
  classical
  have h1:=D.Vactive_ann_B10_zero B hB
  have h2:=D.star_sandwich_21 B hB
  rw [hf,zero_mul,zero_add] at h2
  have h3:=D.star_sandwich_01 B hB
  have hq00:=D.star_sandwich_q00 B hB
  have hq20:=D.star_sandwich_q20 B hB
  refine ⟨h1,h2,?_,hq00,hq20⟩
  linear_combination h3+D.C.x 1*h2

def starFourCoord:Mat3 K→ₗ[K](Fin 4→K) where
  toFun B:=![B 0 0,B 1 1,B 1 2,B 2 0]
  map_add' x y:=by funext j;fin_cases j <;>rfl
  map_smul' c x:=by funext j;fin_cases j <;>rfl

theorem starAnn_nonzero_shear_dim_le4 (hf:D.gFive=0) (hg:D.gSix≠0) (hx:D.C.x 5≠0):Module.finrank K D.StarAnn≤4:=by
  classical
  let E:=D.StarAnn
  let f: E→ₗ[K](Fin 4→K):=starFourCoord.comp E.subtype
  have hi:Function.Injective f:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    let B:Mat3 K:=x.val
    have hb:B∈E:=x.property
    have hh:=D.star_ann_constraints B hb hf
    have h00:B 0 0=0:=congrFun h (0:Fin 4)
    have h11:B 1 1=0:=congrFun h (1:Fin 4)
    have h12:B 1 2=0:=congrFun h (2:Fin 4)
    have h20:B 2 0=0:=congrFun h (3:Fin 4)
    have h21:B 2 1=0:=(mul_eq_zero.mp (hh.2.1.trans h20)).resolve_left hg
    have h01:B 0 1=0:=by rw [hh.2.2.1,h00,h21,h20];ring
    have h02:B 0 2=0:=by
      have he:=hh.2.2.2.1
      rw [h01,h00,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hx
    have h22:B 2 2=0:=by
      have he:=hh.2.2.2.2
      rw [h21,h20,zero_add,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hx
    apply Subtype.ext
    change B=0
    ext i j
    fin_cases i <;>fin_cases j <;>first | exact h00 | exact hh.1 | exact h01 | exact h02 | exact h11 | exact h12 | exact h20 | exact h21 | exact h22
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  change Module.finrank K E≤4
  exact hd

theorem commonStar_z4_nonzero_shear_impossible (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4) (hx:D.C.x 5≠0):False:=by
  classical
  obtain ⟨hf,hg⟩:=D.star_gFive_zero_gSix_nonzero h2 hz
  have hmin:=D.starAnn_dim_ge5 h2 hz
  have hmax:=D.starAnn_nonzero_shear_dim_le4 hf hg hx
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.star_ann_constraints
#print axioms ExactTriangleChart.starAnn_nonzero_shear_dim_le4
#print axioms ExactTriangleChart.commonStar_z4_nonzero_shear_impossible
end M3TwoTriangle
