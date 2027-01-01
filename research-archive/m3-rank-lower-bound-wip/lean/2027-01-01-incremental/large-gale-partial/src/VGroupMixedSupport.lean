import TriangleSupportSets
import VDoublePlaneAugment

/-! X=0 mixed-purity extremal group: one physical row or column
vanishes identically; adjoining the corresponding old B station
leaves at most ten known+unknown support labels in a double plane. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

def mixedColKnown:Finset (Fin 11):={1,3,4,6,7,9,10}
def mixedRowKnown:Finset (Fin 11):={0,3,4,5,6,8,10}

theorem colzero_plane_coordinates (x:G.E) (hx:(G.physical x) 1 0=0)
    (hc:(G.physical x).col 0=0):∃z:Fin 4→K,z 0=0∧z 1=0∧G.physical x=planeMatrix G.θ G.η z:=by
  obtain ⟨z,hz,he⟩:=G.plane_coeff_of_mem x hx
  rw [he] at hc
  have h0:=congrFun hc (0:Fin 3)
  have h2:=congrFun hc (2:Fin 3)
  have h0':G.θ 0*z 1=0:=by simpa [Matrix.col,planeMatrix] using h0
  have h2':G.θ 1*z 1=0:=by simpa [Matrix.col,planeMatrix] using h2
  have h1:z 1=0:=by
    by_contra hn
    apply G.θNZ
    funext j;fin_cases j
    · exact (mul_eq_zero.mp h0').resolve_right hn
    · exact (mul_eq_zero.mp h2').resolve_right hn
  exact ⟨z,hz,h1,he⟩

theorem rowzero_plane_coordinates (x:G.E) (hx:(G.physical x) 1 0=0)
    (hc:(G.physical x).row 1=0):∃z:Fin 4→K,z 0=0∧z 2=0∧G.physical x=planeMatrix G.θ G.η z:=by
  obtain ⟨z,hz,he⟩:=G.plane_coeff_of_mem x hx
  rw [he] at hc
  have h1:=congrFun hc (1:Fin 3)
  have h2:=congrFun hc (2:Fin 3)
  have h1':G.η 0*z 2=0:=by simpa [planeMatrix,Matrix.row,hz,zero_sub] using h1
  have h2':G.η 1*z 2=0:=by simpa [planeMatrix,Matrix.row] using h2
  have h3:z 2=0:=by
    by_contra hn
    apply G.ηNZ
    funext j;fin_cases j
    · exact (mul_eq_zero.mp h1').resolve_right hn
    · exact (mul_eq_zero.mp h2').resolve_right hn
  exact ⟨z,hz,h3,he⟩

theorem mixed_col_supported (hx:∀x:G.E,(G.physical x) 1 0=0)
    (hc:∀x:G.E,(G.physical x).col 0=0):
    supported (D.C.extend D.R).rotate.rotate (oldKnownSet mixedColKnown J) G.physical.range:=by
  apply G.physical_section_supported
  intro x i hi
  have h7:i≠7:=by intro he;subst i;exact hi (by decide)
  by_cases h8:i=8
  · subst i;exact G.physical_old8_zero x
  obtain ⟨z,hz0,hz1,he⟩:=G.colzero_plane_coordinates x (hx x) (hc x)
  rw [he,←raw_beta_eq (D.C.extend D.R)]
  change M3Foundation.TwoTriangle.beta (planeMatrix G.θ G.η z) (D.C.V i)=0
  rw [groupKnownBeta_eq D.C G.θ G.η z hz0 i h7 h8]
  fin_cases i
  · change groupKnownBeta D.C G.θ G.η z 0=0
    simp [groupKnownBeta,hz0,hz1]
  · exact False.elim (hi (by decide))
  · change groupKnownBeta D.C G.θ G.η z 2=0
    simp [groupKnownBeta,hz0,hz1]
  · exact False.elim (hi (by decide))
  · exact False.elim (hi (by decide))
  · change groupKnownBeta D.C G.θ G.η z 5=0
    simp [groupKnownBeta,hz0,hz1]
  · exact False.elim (hi (by decide))
  · exact False.elim (h7 rfl)
  · exact False.elim (h8 rfl)
  · exact False.elim (hi (by decide))
  · exact False.elim (hi (by decide))

theorem mixed_row_supported (hx:∀x:G.E,(G.physical x) 1 0=0)
    (hc:∀x:G.E,(G.physical x).row 1=0):
    supported (D.C.extend D.R).rotate.rotate (oldKnownSet mixedRowKnown J) G.physical.range:=by
  apply G.physical_section_supported
  intro x i hi
  have h8:i≠8:=by intro he;subst i;exact hi (by decide)
  by_cases h7:i=7
  · subst i;exact G.physical_old7_zero x
  obtain ⟨z,hz0,hz2,he⟩:=G.rowzero_plane_coordinates x (hx x) (hc x)
  rw [he,←raw_beta_eq (D.C.extend D.R)]
  change M3Foundation.TwoTriangle.beta (planeMatrix G.θ G.η z) (D.C.V i)=0
  rw [groupKnownBeta_eq D.C G.θ G.η z hz0 i h7 h8]
  fin_cases i
  · exact False.elim (hi (by decide))
  · change groupKnownBeta D.C G.θ G.η z 1=0
    simp [groupKnownBeta,hz0,hz2]
  · change groupKnownBeta D.C G.θ G.η z 2=0
    simp [groupKnownBeta,hz0,hz2]
  · exact False.elim (hi (by decide))
  · exact False.elim (hi (by decide))
  · exact False.elim (hi (by decide))
  · exact False.elim (hi (by decide))
  · exact False.elim (h7 rfl)
  · exact False.elim (h8 rfl)
  · change groupKnownBeta D.C G.θ G.η z 9=0
    simp [groupKnownBeta,hz0,hz2]
  · exact False.elim (hi (by decide))

end VFullactiveGroup
#print axioms VFullactiveGroup.mixed_col_supported
#print axioms VFullactiveGroup.mixed_row_supported
end M3TwoTriangle
