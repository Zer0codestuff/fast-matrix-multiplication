import TriangleSupportSets
import CommonStarZ4ZeroPencil

/-! Native eight-label common-row saturation puts known W7 and W8
in one physical column plane, hence both e1 and e0. The distinct
known W0 then gives nine literal factors in that plane. This closes
the x5=0 four-zero-top branch without arbitrary span4 capacity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def starPencilSupport:Finset TriangleSlots:=oldKnownSet {7,8,9,10} D.fwdZeroU

theorem starPencil_known_zero (a:Vec3 K) (hx:D.C.x 5=0) (i:Fin 11)
    (hi:i∉({7,8,9,10}:Finset (Fin 11))):D.betaKnown (dyad a (![0,0,1]:Vec3 K)) i=0:=by
  classical
  rw [D.betaKnown_eq_raw]
  have hsmall:i∈({0,1,2,3,4,5,6}:Finset (Fin 11)):=by fin_cases i <;>simp_all
  simp only [Finset.mem_insert,Finset.mem_singleton] at hsmall
  rcases hsmall with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Matrix.vecMulVec_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,hx]

theorem starPencil_support (a:Vec3 K) (hx:D.C.x 5=0)
    (hB:dyad a (![0,0,1]:Vec3 K)∈D.StarAnn) (i:TriangleSlots) (hi:i∉D.starPencilSupport):
    (D.C.extend D.R).rotate.rotate.gamma (dyad a (![0,0,1]:Vec3 K)) i=0:=by
  classical
  rcases i with i|i
  · exact D.starPencil_known_zero a hx i (fun hh=>hi ((oldKnownSet_inl_iff _ _ _).mpr hh))
  · apply D.Vactive_ann_beta_zero _ hB i
    simp [fwdActiveU]
    intro hh
    exact hi ((oldKnownSet_inr_iff _ _ _).mpr hh)

theorem commonStar_z4_zero_shear_impossible (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4) (hx:D.C.x 5=0):False:=by
  classical
  obtain ⟨H,hH,hpencil⟩:=D.starPencil_two_plane h2 hz hx
  have hcard:D.starPencilSupport.card≤8:=by
    have he:=oldKnownSet_card_le ({7,8,9,10}:Finset (Fin 11)) D.fwdZeroU
    have hc:({7,8,9,10}:Finset (Fin 11)).card=4:=by decide
    rw [hc,hz] at he
    exact he
  obtain ⟨h8,hplane⟩:=common_row_eight_physical D.exact.rotate.rotate (by decide) H hH (![0,0,1]:Vec3 K) e2_ne_vec D.starPencilSupport
    (fun a ha i hi=>D.starPencil_support a hx (hpencil a ha) i hi) hcard
  have h7:(D.C.W 7)∈columnBank H:=hplane (Sum.inl 7) ((oldKnownSet_inl_iff _ _ _).mpr (by decide))
  have h8':(D.C.W 8)∈columnBank H:=hplane (Sum.inl 8) ((oldKnownSet_inl_iff _ _ _).mpr (by decide))
  have he1:(![0,1,0]:Vec3 K)∈H:=by
    have he: (D.C.W 7).col 2=(![0,1,0]:Vec3 K):=by
      funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
        M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,dyad,Matrix.vecMulVec_apply]
    rw [←he];exact h7 2
  have he0:(![1,0,0]:Vec3 K)∈H:=by
    have he: (D.C.W 8).col 2=(![1,0,0]:Vec3 K):=by
      funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
        M3Foundation.TwoTriangle.e0,dyad,Matrix.vecMulVec_apply]
    rw [←he];exact h8' 2
  have hw0:D.C.W 0∈columnBank H:=by
    intro j
    fin_cases j
    · have he:(D.C.W 0).col 0=(![1,0,0]:Vec3 K):=by
        funext q;fin_cases q <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
          M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply]
      change (D.C.W 0).col 0∈H
      rw [he];exact he0
    · have he:(D.C.W 0).col 1=(![1,0,0]:Vec3 K):=by
        funext q;fin_cases q <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
          M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply]
      change (D.C.W 0).col 1∈H
      rw [he];exact he0
    · have he:(D.C.W 0).col 2=0:=by
        funext q;fin_cases q <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
          M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply]
      change (D.C.W 0).col 2∈H
      rw [he];exact Submodule.zero_mem _
  let L:=insert (Sum.inl (0:Fin 11)) D.starPencilSupport
  have h0:Sum.inl (0:Fin 11)∉D.starPencilSupport:=by
    intro hm
    exact (by decide : (0:Fin 11)∉({7,8,9,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hm)
  have h9:L.card=9:=by simp [L,h0,h8]
  have hL:∀i∈L,(D.C.extend D.R).rotate.rotate.U i∈columnBank H:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hw0
    · exact hplane i hi
  have hcap:=exact_plane_capacity8 D.exact.rotate.rotate (by decide) H hH L hL
  omega

theorem commonStar_z4_impossible (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4):False:=by
  classical
  by_cases hx:D.C.x 5=0
  · exact D.commonStar_z4_zero_shear_impossible h2 hz hx
  · exact D.commonStar_z4_nonzero_shear_impossible h2 hz hx

end ExactTriangleChart
#print axioms ExactTriangleChart.commonStar_z4_zero_shear_impossible
#print axioms ExactTriangleChart.commonStar_z4_impossible
end M3TwoTriangle
