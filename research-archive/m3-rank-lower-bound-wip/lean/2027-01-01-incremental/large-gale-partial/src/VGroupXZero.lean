import GaleXZeroDimension

/-! X=0 application to the exact physical plane. Nonpure on both
sides means at most two labels; nonpure on one means at most three;
the both-pure case has at most four. The subsequent physical support
lemmas exclude the extremal cases. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem leftCorner_first_nonzero (hp:G.p 0≠0):∀i:{i // i∈J},G.leftCorner i 0≠0:=by
  intro i
  have he:=line_first_nonzero _ _ hp (G.topUNZ i i.property) (G.topU i i.property)
  have hU:D.R.U i 1 0≠0:=by simpa [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_coord] using he
  change D.R.U i 0 0≠0
  rw [(D.residual_U_constraints i).1]
  exact neg_ne_zero.mpr hU

theorem rightCorner_first_nonzero (hq:G.q 0≠0):∀i:{i // i∈J},G.rightCorner i 0≠0:=by
  intro i
  have he:=line_first_nonzero _ _ hq (G.topWNZ i i.property) (G.topW i i.property)
  simpa [rightCorner,Matrix.row,maskEval,M3Foundation.TwoTriangle.reverse,M3Foundation.TwoTriangle.ev_coord] using he

set_option maxHeartbeats 600000 in
/-- Typed translation of the abstract equal-dyad corner vanishing to
actual normalized physical testers. -/
theorem X_zero_corner_vanish (hJ:J.Nonempty) (hx:∀x:G.E,G.physical x 1 0=0)
    (ell q:Vec3 K) (hℓ₀:ell 1=0) (hq₀:q 0+q 1=0):
    (G.p 0≠0→G.q 0≠0→(∀x:G.E,G.cornerProj ell q x 1=0)∧(∀x:G.E,G.cornerProj ell q x 2=0))∧
    (G.p 0≠0∨G.q 0≠0→(∀x:G.E,G.cornerProj ell q x 1=0)∨(∀x:G.E,G.cornerProj ell q x 2=0)):=by
  let X:=↥G.E
  let L:={i : Fin 10 // i∈J}
  letI : AddCommGroup X := inferInstanceAs (AddCommGroup ↥G.E)
  letI : Module K X := inferInstanceAs (Module K ↥G.E)
  letI : FiniteDimensional K X := inferInstanceAs (FiniteDimensional K ↥G.E)
  letI : Fintype L := inferInstanceAs (Fintype {i : Fin 10 // i∈J})
  letI : DecidableEq L := inferInstanceAs (DecidableEq {i : Fin 10 // i∈J})
  let α:X→ₗ[K](L→K):=G.coeff
  let F:X→ₗ[K](Fin 3→K):=G.cornerProj ell q
  let w:L→K:=G.lam
  let A:L→Vec3 K:=G.leftCorner
  let B:L→Vec3 K:=G.rightCorner
  let c:L→K:=G.yProbe ell
  let d:L→K:=G.kProbe q
  obtain ⟨i,hi⟩:=hJ
  let base:L:=⟨i,hi⟩
  have hw:∀i:L,w i≠0:=G.lamNZ
  have hpair:∀i j:L,∃x:X,α x=Pi.single i (w i)⁻¹-Pi.single j (w j)⁻¹:=G.pair_coeff
  have hXc:∀x:X,(∑i:L,α x i • dyad (A i) (B i))=F x 0 • cornerD:=G.X_corner
  have hYc:∀x:X,(∑i:L,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K):=G.Y_corner ell q hℓ₀
  have hKc:∀x:X,(∑i:L,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K):=G.K_corner ell q hq₀
  have hzero:∀x:X,F x 0=0:=hx
  have hv:=Xzero_corner_vanish (K:=K) (X:=X) (J:=L) α F w hw A B base c d hpair hXc hYc hKc hzero
  constructor
  · intro hp hq
    have ha:∀i:L,A i 0≠0:=G.leftCorner_first_nonzero hp
    have hb:∀i:L,B i 0≠0:=G.rightCorner_first_nonzero hq
    exact hv.1 ha hb
  · intro hpq
    have hab:(∀i:L,A i 0≠0)∨(∀i:L,B i 0≠0):=
      hpq.elim (fun hp=>Or.inl (G.leftCorner_first_nonzero hp)) (fun hq=>Or.inr (G.rightCorner_first_nonzero hq))
    exact hv.2 hab

set_option maxHeartbeats 600000 in
theorem X_zero_dimension (hJ:J.Nonempty) (hx:∀x:G.E,G.physical x 1 0=0):
    J.card≤4 ∧
    (G.p 0≠0 ∨ G.q 0≠0→J.card≤3) ∧
    (G.p 0≠0→G.q 0≠0→J.card≤2) ∧
    (G.p 0≠0 ∨ G.q 0≠0→
      (∀x:G.E,(G.physical x).col 0=0) ∨ (∀x:G.E,(G.physical x).row 1=0)):=by
  classical
  obtain ⟨ell,hℓ₀,hℓ₁⟩:=exists_col_probe G.θ G.θNZ
  obtain ⟨q,hq₀,hq₁⟩:=exists_row_probe G.η G.ηNZ
  let X:=↥G.E
  letI : AddCommGroup X := inferInstanceAs (AddCommGroup ↥G.E)
  letI : Module K X := inferInstanceAs (Module K ↥G.E)
  letI : FiniteDimensional K X := inferInstanceAs (FiniteDimensional K ↥G.E)
  let F:X→ₗ[K](Fin 3→K):=G.cornerProj ell q
  have hDim:=G.E_dim hJ
  have hProj:Module.finrank K G.E≤Module.finrank K F.range+1:=
    G.cornerProj_rank_lower ell q hℓ₀ hℓ₁ hq₀ hq₁
  have hzero:∀x:G.E,F x 0=0:=hx
  have hv:=G.X_zero_corner_vanish hJ hx ell q hℓ₀ hq₀
  have hv' (h:G.p 0≠0∨G.q 0≠0):(∀x:G.E,F x 1=0)∨(∀x:G.E,F x 2=0):=hv.2 h
  refine ⟨?_,?_,?_,?_⟩
  · have hr:=@Xzero_projected_rank K X _ _ _ _ F hzero
    omega
  · intro hn
    have hr:=@Xzero_one_more_rank K X _ _ _ _ F hzero (hv' hn)
    omega
  · intro hp hq'
    have he:=hv.1 hp hq'
    have hr:=@Xzero_three_coord_rank K X _ _ _ _ F hzero he.1 he.2
    omega
  · intro hn
    rcases hv' hn with hy|hk
    · left
      intro x
      have hm:=G.physical_plane x
      rw [groupDoublePlane_eq_image G.θ G.η G.θNZ] at hm
      obtain ⟨z,hz⟩:=hm
      change planeMatrix G.θ G.η z=G.physical x at hz
      have h0:=hx x
      have h1:=hy x
      change dotProduct ell ((G.physical x).col 0)=0 at h1
      rw [←hz] at h0 h1 ⊢
      have hz0:z 0=0:=by simpa [planeMatrix] using h0
      rw [plane_col_probe G.θ G.η z ell hℓ₀ hℓ₁] at h1
      funext a;fin_cases a <;>simp [Matrix.col,planeMatrix,hz0,h1]
    · right
      intro x
      have hm:=G.physical_plane x
      rw [groupDoublePlane_eq_image G.θ G.η G.θNZ] at hm
      obtain ⟨z,hz⟩:=hm
      change planeMatrix G.θ G.η z=G.physical x at hz
      have h0:=hx x
      have h2:=hk x
      change dotProduct ((G.physical x).row 1) q=0 at h2
      rw [←hz] at h0 h2 ⊢
      have hz0:z 0=0:=by simpa [planeMatrix] using h0
      rw [plane_row_probe G.θ G.η z q hq₀ hq₁] at h2
      funext a;fin_cases a <;>simp [Matrix.row,planeMatrix,hz0,h2]

#print axioms X_zero_corner_vanish
#print axioms X_zero_dimension
end VFullactiveGroup
end M3TwoTriangle
