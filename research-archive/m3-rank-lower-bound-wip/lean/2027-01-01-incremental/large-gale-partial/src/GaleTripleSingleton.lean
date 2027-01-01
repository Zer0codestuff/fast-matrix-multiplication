import VGroupXCase

/-! A three-label X-nonzero group splits into a singleton and a pair.
Any normalized test with X=0 has zero coefficient at the singleton,
since the nonzero affine parameter times its lam-weight is X. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem gale_three_X_zero_coeff (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hz:∀x:X,∑ i:J,(α x i)*(lam i)=0)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hXne:∃x:X,F x 0≠0) (hcard:Fintype.card J=3)
    (x:X) (hx:F x 0=0):
    ∃i:J,α x i=0:=by
  classical
  obtain ⟨G,hG,hGc,hM⟩:=normDyad_split α F lam hlam A B base hpair hz hX hXne
  let t:K:=-trace02 (normDyad lam A B base)
  have ht:t≠0:=by
    intro ht0
    obtain ⟨y,hy⟩:=hXne
    have hm:=two_group_X_moments G (α y) lam hlam A B base t (F y 0) hM (hz y) (hX y)
    exact hy (by simpa [ht0] using hm.1)
  have hm:=two_group_X_moments G (α x) lam hlam A B base t (F x 0) hM (hz x) (hX x)
  have hc:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
  rw [Finset.card_univ,hcard] at hc
  have hc₁:=Finset.card_pos.mpr hG
  have hc₀:=Finset.card_pos.mpr hGc
  have hcase:G.card=1∨(Finset.univ\G).card=1:=by omega
  rcases hcase with hg|hg
  · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hg
    have he:=hm.1
    rw [hi,Finset.sum_singleton,hx] at he
    exact ⟨i,(mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left ht)).resolve_right (hlam i)⟩
  · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hg
    have he:=hm.2
    rw [hi,Finset.sum_singleton,hx] at he
    exact ⟨i,(mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr ht))).resolve_right (hlam i)⟩

namespace VFullactiveGroup
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)} (G:VFullactiveGroup D J)

theorem triple_X_zero_coeff (hJ:J.card=3) (hX:∃x:G.E,(G.physical x) 1 0≠0)
    (x:G.E) (hx:(G.physical x) 1 0=0):∃i:{i // i∈J},G.coeff x i=0:=by
  let X:=↥G.E
  let L:={i : Fin 10 // i∈J}
  letI : AddCommGroup X := inferInstanceAs (AddCommGroup ↥G.E)
  letI : Module K X := inferInstanceAs (Module K ↥G.E)
  letI : FiniteDimensional K X := inferInstanceAs (FiniteDimensional K ↥G.E)
  letI : Fintype L := inferInstanceAs (Fintype {i : Fin 10 // i∈J})
  letI : DecidableEq L := inferInstanceAs (DecidableEq {i : Fin 10 // i∈J})
  let α:X→ₗ[K](L→K):=G.coeff
  let F:X→ₗ[K](Fin 3→K):=G.cornerProj (0:Vec3 K) (0:Vec3 K)
  let w:L→K:=G.lam
  let A:L→Vec3 K:=G.leftCorner
  let B:L→Vec3 K:=G.rightCorner
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by rw [hJ];decide)
  let base:L:=⟨i,hi⟩
  have hw:∀i:L,w i≠0:=G.lamNZ
  have hpair:∀i j:L,∃x:X,α x=Pi.single i (w i)⁻¹-Pi.single j (w j)⁻¹:=G.pair_coeff
  have hz:∀x:X,∑i:L,α x i*w i=0:=G.coeff_hyperplane
  have hXc:∀x:X,(∑i:L,α x i • dyad (A i) (B i))=F x 0 • cornerD:=G.X_corner
  have hXne:∃x:X,F x 0≠0:=hX
  have hx':F x 0=0:=hx
  have hc:Fintype.card L=3:=by change Fintype.card {i // i∈J}=3;rw [Fintype.card_coe,hJ]
  have he:∃i:L,α x i=0:=gale_three_X_zero_coeff (K:=K) (X:=X) (J:=L) α F w hw A B base
    hpair hz hXc hXne hc x hx'
  exact he

end VFullactiveGroup
#print axioms gale_three_X_zero_coeff
#print axioms VFullactiveGroup.triple_X_zero_coeff
end M3TwoTriangle
