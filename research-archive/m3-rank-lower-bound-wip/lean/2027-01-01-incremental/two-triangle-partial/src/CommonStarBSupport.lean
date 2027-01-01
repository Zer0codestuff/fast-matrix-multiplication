import CommonStarBExtract

/-! Known B* coefficient evaluations retain only the exact
chart shears. Residual support is confined to the same three
zero-forward labels; the other known labels are fixed by their
physical third-column vectors. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

def Bstar:Mat3 K:=dyad (![0,0,1]:Vec3 K) B.r
noncomputable def Bsupport:Finset TriangleSlots:=activeSlice (D.C.extend D.R).rotate.rotate B.Bstar

theorem Bstar_known_table (j:Fin 11) (h7:j≠7) (h8:j≠8):
    D.betaKnown B.Bstar j=(![0,0,0,D.C.x 1*B.r 1,0,1,B.r 1,0,0,0,0]:Fin 11→K) j:=by
  classical
  change (D.C.extend D.R).beta (dyad (![0,0,1]:Vec3 K) B.r) (Sum.inl j)=_
  rw [beta_outer_right]
  change dotProduct B.r ((D.C.V j).mulVec (![0,0,1]:Vec3 K))=_
  fin_cases j <;>try exact False.elim (h7 rfl) <;>try exact False.elim (h8 rfl)
  all_goals simp [Matrix.mulVec,dotProduct,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.vecMulVec_apply,B.r0,
    Fin.sum_univ_succ,dyad] <;>ring
  all_goals simp_all

theorem Bstar_beta5:D.betaKnown B.Bstar 5=1:=by rw [B.Bstar_known_table 5 (by decide) (by decide)];rfl
theorem Bstar_beta6:D.betaKnown B.Bstar 6=B.r 1:=by rw [B.Bstar_known_table 6 (by decide) (by decide)];rfl

theorem Bstar_known_zero (j:Fin 11) (hj:j∉({3,5,6,7,8}:Finset (Fin 11))):
    D.betaKnown B.Bstar j=0:=by
  classical
  rw [B.Bstar_known_table j (fun he=>hj (he.symm ▸ (by decide))) (fun he=>hj (he.symm ▸ (by decide)))]
  fin_cases j <;>simp_all

theorem Bstar_known_zero_shear (hx:D.C.x 1=0) (j:Fin 11) (hj:j∉({5,6,7,8}:Finset (Fin 11))):
    D.betaKnown B.Bstar j=0:=by
  classical
  rw [B.Bstar_known_table j (fun he=>hj (he.symm ▸ (by decide))) (fun he=>hj (he.symm ▸ (by decide)))]
  fin_cases j <;>simp_all

theorem Bstar_supported_zero_top (i:Fin 10) (hi:i∉D.fwdZeroU):D.R.beta B.Bstar i=0:=by
  classical
  exact D.Vactive_ann_beta_zero _ B.mem i (by simp [fwdActiveU,hi])

theorem Bstar_zero_shear_subset (hx:D.C.x 1=0):
    B.Bsupport⊆oldKnownSet {5,6,7,8} D.fwdZeroU:=by
  classical
  intro i hi
  by_contra hn
  have hnz: (D.C.extend D.R).beta B.Bstar i≠0:=(Finset.mem_filter.mp hi).2
  rcases i with i|i
  · exact hnz (B.Bstar_known_zero_shear hx i (fun hm=>hn ((oldKnownSet_inl_iff _ _ _).mpr hm)))
  · exact hnz (B.Bstar_supported_zero_top i (fun hm=>hn ((oldKnownSet_inr_iff _ _ _).mpr hm)))

theorem Bstar_support5_7 (hx:D.C.x 1=0) (hz:D.fwdZeroU.card=3):B.Bsupport.card=5∨B.Bsupport.card=7:=by
  classical
  have hr0:B.r≠0:=by intro he;have hh:=congrFun he (0:Fin 3);simpa [B.r0] using hh
  have hmin:=rankOne_support_mass D.exact.rotate.rotate (![0,0,1]:Vec3 K) B.r e2_ne_vec hr0
  change 3≤B.Bsupport.card at hmin
  have hmax: B.Bsupport.card≤7:=by
    have hh:=Finset.card_le_card (B.Bstar_zero_shear_subset hx)
    have hcard:=oldKnownSet_card_le ({5,6,7,8}:Finset (Fin 11)) D.fwdZeroU
    have h4:({5,6,7,8}:Finset (Fin 11)).card=4:=by decide
    omega
  have hn3:B.Bsupport.card≠3:=by
    intro he
    have hAtom:CAtom (D.C.extend D.R).rotate.rotate B.Bsupport:=⟨he,![0,0,1],B.r,e2_ne_vec,hr0,rfl⟩
    obtain ⟨j,hj⟩:=D.coverB _ hAtom
    fin_cases j
    · have h1:Sum.inl (1:Fin 11)∈B.Bsupport:=by rw [hj];decide
      exact (Finset.mem_filter.mp h1).2 (B.Bstar_known_zero_shear hx 1 (by decide))
    · have h0:Sum.inl (0:Fin 11)∈B.Bsupport:=by rw [hj];decide
      exact (Finset.mem_filter.mp h0).2 (B.Bstar_known_zero_shear hx 0 (by decide))
  have hn4:B.Bsupport.card≠4:=exact_noSupportFour D.exact.rotate.rotate (by decide) (![0,0,1]:Vec3 K) B.r e2_ne_vec hr0
  have hn6:B.Bsupport.card≠6:=no_rankOne_support_six D.exact.rotate.rotate (by decide) (![0,0,1]:Vec3 K) B.r e2_ne_vec hr0
  omega

end StarBData
end ExactTriangleChart
#print axioms ExactTriangleChart.StarBData.Bstar_known_table
#print axioms ExactTriangleChart.StarBData.Bstar_zero_shear_subset
#print axioms ExactTriangleChart.StarBData.Bstar_support5_7
end M3TwoTriangle
