import VGroupXZero
import TriangleSupportSets

/-! Native beta evaluations on the four homogeneous physical plane
coordinates. The owned solos 7,8 are deliberately not fixed by the
chart and are treated by the exact normalizer. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def groupKnownBeta (C:RawChart K) (θ η:Fin 2→K) (z:Fin 4→K):Fin 11→K:=
  ![θ 0*z 1,-η 0*z 2,z 0,(θ 0+C.x 1*θ 1)*(z 1-η 0*z 3),
    -(η 0-C.x 5*η 1)*(θ 0*z 3+z 2),θ 1*z 1, θ 1*(z 1-η 0*z 3),0,0,
    η 1*z 2,η 1*(θ 0*z 3+z 2)]

-- Only the X=0 restriction is needed: the general beta forms have
-- additional terms in X in some slots, which vanish here.
theorem groupKnownBeta_eq (C:RawChart K) (θ η:Fin 2→K) (z:Fin 4→K) (hx:z 0=0)
    (i:Fin 11) (h7:i≠7) (h8:i≠8):
    M3Foundation.TwoTriangle.beta (planeMatrix θ η z) (C.V i)=
      groupKnownBeta C θ η z i:=by
  fin_cases i
  all_goals first | exact False.elim (h7 rfl) | exact False.elim (h8 rfl) |
    (simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ,planeMatrix,groupKnownBeta,hx] <;>ring)

variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem physical_old7_zero (x:G.E):(D.C.extend D.R).beta (G.physical x) (Sum.inl 7)=0:=
  LinearMap.mem_ker.mp x.val.property.1
theorem physical_old8_zero (x:G.E):(D.C.extend D.R).beta (G.physical x) (Sum.inl 8)=0:=
  LinearMap.mem_ker.mp x.val.property.2

theorem physical_section_supported (L:Finset (Fin 11))
    (hL:∀x:G.E,∀i∉L,(D.C.extend D.R).beta (G.physical x) (Sum.inl i)=0):
    supported (D.C.extend D.R).rotate.rotate (oldKnownSet L J) G.physical.range:=by
  rintro B ⟨x,rfl⟩ i hi
  rcases i with i|i
  · change (D.C.extend D.R).beta (G.physical x) (Sum.inl i)=0
    exact hL x i (fun h=>hi ((oldKnownSet_inl_iff L J i).mpr h))
  · change D.R.beta (G.physical x) i=0
    exact G.coeff_outside_zero x i (fun h=>hi ((oldKnownSet_inr_iff L J i).mpr h))

theorem plane_coeff_of_mem (x:G.E) (hx:(G.physical x) 1 0=0):
    ∃z:Fin 4→K,z 0=0∧G.physical x=planeMatrix G.θ G.η z:=by
  have hp:=G.physical_plane x
  rw [groupDoublePlane_eq_image G.θ G.η G.θNZ] at hp
  obtain ⟨z,hz⟩:=hp
  change planeMatrix G.θ G.η z=G.physical x at hz
  refine ⟨z,?_,hz.symm⟩
  rw [←hz] at hx
  exact hx

end VFullactiveGroup
#print axioms groupKnownBeta_eq
#print axioms VFullactiveGroup.physical_section_supported
end M3TwoTriangle
