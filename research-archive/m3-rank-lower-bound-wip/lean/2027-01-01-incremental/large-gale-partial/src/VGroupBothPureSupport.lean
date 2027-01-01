import TriangleSupportSets
import VGroupBothPurePlane

/-! Both pure top directions, X=0, four labels: P=Q=0 removes
at least two distinct known evaluations in addition to the old
normalization and the X evaluation. The full three-dimensional
physical double plane would then have support at most ten, which
is impossible by the certified native double-plane lemma. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}

def bothPureKnown :Finset (Fin 11):={0,1,3,4,5,6,9,10}

theorem erased_bothPure_card (i j:Fin 11) (hi:i=1∨i=3) (hj:j=0∨j=4):
    ((bothPureKnown.erase i).erase j).card=6:=by
  rcases hi with rfl|rfl <;>rcases hj with rfl|rfl <;>decide

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem bothPure_known_cut (hx:∀x:G.E,G.physical x 1 0=0)
    (hP:G.η 0*(G.θ 0+D.C.x 1*G.θ 1)=0) (hQ:G.θ 0*(G.η 0-D.C.x 5*G.η 1)=0):
    ∃i j:Fin 11,(i=1∨i=3)∧(j=0∨j=4)∧
      supported (D.C.extend D.R).rotate.rotate (oldKnownSet ((bothPureKnown.erase i).erase j) J) G.physical.range:=by
  classical
  let i:Fin 11:=if G.η 0=0 then 1 else 3
  let j:Fin 11:=if G.θ 0=0 then 0 else 4
  have hi:i=1∨i=3:=by by_cases h:G.η 0=0 <;>simp [i,h]
  have hj:j=0∨j=4:=by by_cases h:G.θ 0=0 <;>simp [j,h]
  refine ⟨i,j,hi,hj,?_⟩
  apply G.physical_section_supported
  intro x l hl
  by_cases h7:l=7
  · subst l;exact G.physical_old7_zero x
  by_cases h8:l=8
  · subst l;exact G.physical_old8_zero x
  obtain ⟨z,hz,he⟩:=G.plane_coeff_of_mem x (hx x)
  rw [he,←raw_beta_eq (D.C.extend D.R)]
  change M3Foundation.TwoTriangle.beta (planeMatrix G.θ G.η z) (D.C.V l)=0
  rw [groupKnownBeta_eq D.C G.θ G.η z hz l h7 h8]
  by_cases hli:l=i
  · subst l
    by_cases h:G.η 0=0
    · simp [i,h,groupKnownBeta]
    · have h':G.θ 0+D.C.x 1*G.θ 1=0:=(mul_eq_zero.mp hP).resolve_left h
      simp [i,h,h',groupKnownBeta]
  · by_cases hlj:l=j
    · subst l
      by_cases h:G.θ 0=0
      · simp [j,h,groupKnownBeta]
      · have h':G.η 0-D.C.x 5*G.η 1=0:=(mul_eq_zero.mp hQ).resolve_left h
        simp [j,h,h',groupKnownBeta]
    · have hnot:l∉bothPureKnown:=by
        intro hh;apply hl
        exact Finset.mem_erase.mpr ⟨hlj,Finset.mem_erase.mpr ⟨hli,hh⟩⟩
      fin_cases l
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · change groupKnownBeta D.C G.θ G.η z 2=0
        simp [groupKnownBeta,hz]
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))
      · exact False.elim (h7 rfl)
      · exact False.elim (h8 rfl)
      · exact False.elim (hnot (by decide))
      · exact False.elim (hnot (by decide))

theorem bothPure_group_not_four (hJ:J.card=4) (hx:∀x:G.E,G.physical x 1 0=0)
    (hp:G.p 0=0) (hq:G.q 0=0):False:=by
  have h3:Module.finrank K G.physical.range=3:=by
    rw [G.physical_range_eq_Xzero hJ hx,zeroXPlane_rank G.θ G.η G.θNZ G.ηNZ]
  obtain ⟨hP,hQ⟩:=G.both_pure_params hJ hx hp hq
  obtain ⟨i,j,hi,hj,hs⟩:=G.bothPure_known_cut hx hP hQ
  let L:=oldKnownSet ((bothPureKnown.erase i).erase j) J
  have hL:L.card≤10:=by
    have hh:=oldKnownSet_card_le ((bothPureKnown.erase i).erase j) J
    rw [erased_bothPure_card i j hi hj,hJ] at hh
    exact hh
  let t:Vec3 K:=![G.θ 0,0,G.θ 1]
  let r:Vec3 K:=![0,-G.η 0,G.η 1]
  obtain ⟨p,hp',hp₀,hpt⟩:=common_two_rows_kernel (![0,1,0]:Vec3 K) t
  obtain ⟨q,hq',hq₀,hqr⟩:=common_two_rows_kernel (![1,1,0]:Vec3 K) r
  have hP':∀C∈G.physical.range,leftApply p C=0:=by
    rintro C ⟨x,rfl⟩
    exact groupPlane_left_zero _ _ _ (G.physical_plane x) p
      (by rw [dotProduct_comm];exact hp₀) (by rw [dotProduct_comm];exact hpt)
  have hQ':∀C∈G.physical.range,leftApply q C.transpose=0:=by
    rintro C ⟨x,rfl⟩
    exact groupPlane_right_zero _ _ _ (G.physical_plane x) q
      (by rw [dotProduct_comm];exact hq₀) (by rw [dotProduct_comm];exact hqr)
  have hh:=M3NoConic.native_double_plane_support_three_far D.exact.rotate.rotate (by decide)
    L G.physical.range hs h3 p q hp' hq' hP' hQ'
  omega

theorem fullactive_group_cap (hJ:J.Nonempty):J.card≤3∧(J.card=3→G.p 0=0∧G.q 0=0):=by
  classical
  by_cases hX:∃x:G.E,G.physical x 1 0≠0
  · have hh:=G.X_nonzero_group_le_two hJ hX
    exact ⟨by omega,fun he=>False.elim (by omega)⟩
  have hx:∀x:G.E,G.physical x 1 0=0:=by
    intro x;by_contra hn;exact hX ⟨x,hn⟩
  have h:=G.X_zero_dimension hJ hx
  by_cases hpq:G.p 0≠0∨G.q 0≠0
  · have hc:J.card≤3:=h.2.1 hpq
    have hnot:J.card≠3:=by
      intro he
      rcases h.2.2.2 hpq with hcol|hrow
      · exact G.mixed_col_group_not_three he hx hcol
      · exact G.mixed_row_group_not_three he hx hrow
    exact ⟨hc,fun he=>False.elim (hnot he)⟩
  · have hp:G.p 0=0:=by by_contra hn;exact hpq (Or.inl hn)
    have hq:G.q 0=0:=by by_contra hn;exact hpq (Or.inr hn)
    have hnot:J.card≠4:=fun he=>G.bothPure_group_not_four he hx hp hq
    exact ⟨by omega,fun _=>⟨hp,hq⟩⟩

end VFullactiveGroup
#print axioms VFullactiveGroup.bothPure_known_cut
#print axioms VFullactiveGroup.bothPure_group_not_four
#print axioms VFullactiveGroup.fullactive_group_cap
end M3TwoTriangle
