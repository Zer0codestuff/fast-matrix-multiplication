import CommonStarBSupportFinal

/-! Exact two-residual factor support and nonzero coefficients
of the final extracted rank-one B* slice. The e0 sandwich at
one literal W coordinate proves the old U7 shear x2 is zero. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

structure BTwoLabels (l:Vec2 K) where
  i:Fin 10
  j:Fin 10
  distinct:i≠j
  inI:i∈D.starOut l
  inJ:j∈D.starOut l
  support:B.Bsupport=oldKnownSet {5,6,7} {i,j}
  bi:D.R.beta B.Bstar i≠0
  bj:D.R.beta B.Bstar j≠0
  b7:D.betaKnown B.Bstar 7≠0
  b8:D.betaKnown B.Bstar 8=0

noncomputable def BtwoLabels (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (hx:D.C.x 1=0):BTwoLabels B l:=by
  classical
  obtain ⟨h5,h7,h8,_,_⟩:=B.Bstar_support_final l hc hd h3 heq hx
  let J:Finset (Fin 10):=Finset.univ.filter fun i=>Sum.inr i∈B.Bsupport
  have hJ:J⊆D.starOut l:=by
    intro i hi
    have hh:=B.Bstar_zero_shear_subset hx (Finset.mem_filter.mp hi).2
    exact heq.symm ▸ (oldKnownSet_inr_iff _ _ _).mp hh
  have hSupp:B.Bsupport=oldKnownSet {5,6,7} J:=by
    ext i
    rcases i with i|i
    · constructor
      · intro hi
        have hk:=(oldKnownSet_inl_iff _ _ _).mp (B.Bstar_zero_shear_subset hx hi)
        have hn8:i≠8:=by intro he;rw [he] at hi;exact h8 hi
        apply (oldKnownSet_inl_iff _ _ _).mpr
        simp at hk ⊢
        omega
      · intro hi
        have hk:=(oldKnownSet_inl_iff _ _ _).mp hi
        simp at hk
        rcases hk with rfl|rfl|rfl
        · exact (B.Bstar_known_mem 5).mpr (by rw [B.Bstar_beta5];exact one_ne_zero)
        · exact (B.Bstar_known_mem 6).mpr (by rw [B.Bstar_beta6];exact B.r1)
        · exact h7
    · simp [J,oldKnownSet_inr_iff]
  have hcard:B.Bsupport.card=3+J.card:=by
    rw [hSupp,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  have hJ2:J.card=2:=by omega
  let ex:=Finset.card_eq_two.mp hJ2
  let i:=Classical.choose ex
  let j:=Classical.choose (Classical.choose_spec ex)
  have hij: i≠j:=(Classical.choose_spec (Classical.choose_spec ex)).1
  have he:J={i,j}:=(Classical.choose_spec (Classical.choose_spec ex)).2
  have hi:i∈J:=by rw [he];simp
  have hj:j∈J:=by rw [he];simp
  have hb (k:Fin 10) (hk:k∈J):D.R.beta B.Bstar k≠0:=(Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
  refine ⟨i,j,hij,hJ hi,hJ hj,?_,hb i hi,hb j hj,(B.Bstar_known_mem 7).mp h7,?_⟩
  · rw [hSupp,he]
  · by_contra hn
    exact h8 ((B.Bstar_known_mem 8).mpr hn)

namespace BTwoLabels
variable {B} {l:Vec2 K} (P:BTwoLabels B l)

theorem beta_other_zero (k:Fin 10) (hi:k≠P.i) (hj:k≠P.j):D.R.beta B.Bstar k=0:=by
  classical
  by_contra hn
  have hm:Sum.inr k∈B.Bsupport:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  rw [P.support] at hm
  have he: k∈({P.i,P.j}:Finset (Fin 10)):=(oldKnownSet_inr_iff _ _ _).mp hm
  simp [hi,hj] at he

include P in
theorem Bstar_x2_zero (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (hx:D.C.x 1=0):D.C.x 2=0:=by
  classical
  have h:=congrFun (congrFun (D.star_B_sandwich l hc hd h3 heq B.Bstar B.mem (basisE 1)) (1:Fin 3)) (2:Fin 3)
  have hz0:=B.Bstar_known_zero_shear hx 0 (by decide)
  have hz1:=B.Bstar_known_zero_shear hx 1 (by decide)
  have hz2:=B.Bstar_known_zero_shear hx 2 (by decide)
  have hz3:=B.Bstar_known_zero_shear hx 3 (by decide)
  have hz4:=B.Bstar_known_zero_shear hx 4 (by decide)
  have hz9:=B.Bstar_known_zero_shear hx 9 (by decide)
  have hz10:=B.Bstar_known_zero_shear hx 10 (by decide)
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Matrix.add_apply,Matrix.row,Matrix.mulVec,
    dotProduct,basisE,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
    Matrix.vecMulVec_apply,hz0,hz1,hz2,hz3,hz4,hz9,hz10,P.b8,hx] at h
  exact h.resolve_right P.b7

end BTwoLabels
end StarBData
end ExactTriangleChart
#print axioms ExactTriangleChart.StarBData.BtwoLabels
#print axioms ExactTriangleChart.StarBData.BTwoLabels.beta_other_zero
#print axioms ExactTriangleChart.StarBData.BTwoLabels.Bstar_x2_zero
end M3TwoTriangle
