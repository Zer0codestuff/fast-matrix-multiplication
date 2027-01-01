import ColoopZeroStarData
import CommonColSixSupport
import NativeNineSliceAtom

/-! Independent physical quotient probes on the conservative
nine-label support; both pivots may be deleted even if inactive.
The row-only bank remains literal on the untouched side. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

def zeroStarG9 (_P:D.VColoopData i):Finset TriangleSlots:=oldKnownSet {0,1,2,4,5,7,9,10} {i}
def zeroStarG6 (_P:D.VColoopData i):Finset TriangleSlots:=oldKnownSet {1,4,7,9,10} {i}

theorem zeroStar_supported (hz:maskEval TPlus (D.R.W i)=0) (G:Finset (Fin 11))
    (hG:∀k∉G,D.betaKnown P.B.val k=0) (hB:∀k∉G,Sum.inl k∉stationSet (Bidx 0)):
    supported (D.C.extend D.R).rotate.rotate (oldKnownSet G {i}) (commonColSlice (![0,1,0]:Vec3 K) P.zeroStarPlane):=by
  intro M hM j hj
  obtain ⟨a,b,rfl⟩:=P.zeroStar_family hz M hM
  change (D.C.extend D.R).betaLin (a • normalB 0+b • P.B.val) j=0
  rw [map_add,map_smul,map_smul]
  change a*(D.C.extend D.R).beta (normalB 0) j+b*(D.C.extend D.R).beta P.B.val j=0
  have h0:(D.C.extend D.R).beta (normalB 0) j=0:=by
    rcases j with k|k
    · exact beta_at_zero_of_notmem (D.C.extend D.R) _ _ (D.B_support 0) k (hB k (fun h=>hj ((oldKnownSet_inl_iff _ _ _).mpr h)))
    · exact not_station_slice_coeff_zero (D.C.extend D.R).rotate.rotate (normalB 0) (Bidx 0) (D.B_support 0) k
  have h1:(D.C.extend D.R).beta P.B.val j=0:=by
    rcases j with k|k
    · exact hG k (fun h=>hj ((oldKnownSet_inl_iff _ _ _).mpr h))
    · have hki:k≠i:=fun he=>hj ((oldKnownSet_inr_iff _ _ _).mpr (Finset.mem_singleton.mpr he))
      change D.R.beta P.B.val k=0
      rw [P.beta_eval,if_neg hki]
  rw [h0,h1,mul_zero,mul_zero,add_zero]

theorem zeroStarG9_supported (hz:maskEval TPlus (D.R.W i)=0):
    supported (D.C.extend D.R).rotate.rotate P.zeroStarG9 (commonColSlice (![0,1,0]:Vec3 K) P.zeroStarPlane):=by
  apply P.zeroStar_supported hz _ (fun k hk=>P.zeroStar_known_zero hz k hk)
  intro k hk
  fin_cases k <;>first | exact False.elim (hk (by decide)) | decide

theorem zeroStarG6_supported (hz:maskEval TPlus (D.R.W i)=0) (hr:P.zeroStarRow 0=0):
    supported (D.C.extend D.R).rotate.rotate P.zeroStarG6 (commonColSlice (![0,1,0]:Vec3 K) P.zeroStarPlane):=by
  apply P.zeroStar_supported hz _ (fun k hk=>P.zeroStar_known_small hz hr k hk)
  intro k hk
  fin_cases k <;>first | exact False.elim (hk (by decide)) | decide

theorem zeroStarRow0_ne (hz:maskEval TPlus (D.R.W i)=0):P.zeroStarRow 0≠0:=by
  intro h0
  have h7:=commonColPlane_support_ge_seven D.exact.rotate.rotate (by decide) (![0,1,0]:Vec3 K) e1_ne_vec P.zeroStarPlane
    (P.zeroStarPlane_rank hz) P.zeroStarG6 (P.zeroStarG6_supported hz h0)
  have h6:=oldKnownSet_card_le ({1,4,7,9,10}:Finset (Fin 11)) ({i}:Finset (Fin 10))
  change P.zeroStarG6.card≤_ at h6
  norm_num at h6
  omega

theorem zeroStarPlane_no_e2 (hr:P.zeroStarRow 0≠0):(![0,0,1]:Vec3 K)∉P.zeroStarPlane:=by
  intro h
  obtain ⟨a,b,he⟩:=Submodule.mem_span_pair.mp h
  have hb:=congrFun he (0:Fin 3)
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hb
  have hb0:b=0:=hb.resolve_right hr
  have h2:=congrFun he (2:Fin 3)
  simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb0] at h2

end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.zeroStar_supported
#print axioms ExactTriangleChart.VColoopData.zeroStarG9_supported
#print axioms ExactTriangleChart.VColoopData.zeroStarRow0_ne
#print axioms ExactTriangleChart.VColoopData.zeroStarPlane_no_e2
end M3TwoTriangle
