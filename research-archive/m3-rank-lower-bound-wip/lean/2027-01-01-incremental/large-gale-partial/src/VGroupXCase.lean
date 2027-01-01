import VGroupCorners

/-! Typed bridge of the generic X≠0 dimension estimate to the exact
physical normalized group. Separate the rank and pure-Z conversion
from the dependent section submodule to avoid repeated whnf expansion.
The hypotheses and the final conclusion are unchanged. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

/-- A nonzero matrix in the physical plane with its three corner
coordinates zero is a nonzero scalar multiple of the pure-Z dyad. -/
theorem plane_pureZ_of_corner_zero (θ η:Fin 2→K) (hθ:θ≠0)
    (ell q:Vec3 K) (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![θ 0,0,θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1)
    (B:Mat3 K) (hB:B∈groupDoublePlane θ η) (hB0:B≠0)
    (hF:cornerCoord ell q B=0):∃c:K,c≠0∧B=c • dyad ![θ 0,0,θ 1] ![0,-η 0,η 1]:=by
  rw [groupDoublePlane_eq_image θ η hθ] at hB
  obtain ⟨z,hz⟩:=hB
  change planeMatrix θ η z=B at hz
  have h0:=congrFun hF (0:Fin 3)
  have h1:=congrFun hF (1:Fin 3)
  have h2:=congrFun hF (2:Fin 3)
  change B 1 0=0 at h0
  change dotProduct ell (B.col 0)=0 at h1
  change dotProduct (B.row 1) q=0 at h2
  rw [←hz] at h0 h1 h2
  have hz0:z 0=0:=by simpa [planeMatrix] using h0
  have hz1:z 1=0:=by rwa [plane_col_probe θ η z ell hℓ₀ hℓ₁] at h1
  have hz2:z 2=0:=by rwa [plane_row_probe θ η z q hq₀ hq₁] at h2
  have hz3:z 3≠0:=by
    intro he
    apply hB0
    rw [←hz]
    ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,hz0,hz1,hz2,he]
  refine ⟨z 3,hz3,?_⟩
  rw [←hz]
  ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,hz0,hz1,hz2,
    Matrix.smul_apply,smul_eq_mul] <;>ring

variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem cornerProj_rank_lower (ell q:Vec3 K)
    (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![G.θ 0,0,G.θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-G.η 0,G.η 1]:Vec3 K) q=1):
    Module.finrank K G.E≤Module.finrank K (G.cornerProj ell q).range+1:=by
  let X:=↥G.E
  letI : AddCommGroup X := inferInstanceAs (AddCommGroup ↥G.E)
  letI : Module K X := inferInstanceAs (Module K ↥G.E)
  letI : FiniteDimensional K X := inferInstanceAs (FiniteDimensional K ↥G.E)
  let L:X→ₗ[K]Mat3 K:=G.physical
  let F:X→ₗ[K](Fin 3→K):=G.cornerProj ell q
  have hi:Function.Injective L:=G.physical_inj
  have himg:∀x:X,L x∈groupDoublePlane G.θ G.η:=G.physical_plane
  have he:F=(cornerCoord ell q).comp L:=rfl
  have hh:Module.finrank K X≤Module.finrank K ((cornerCoord ell q).comp L).range+1:=
    @physical_corner_rank_lower K _ X _ _ _ L hi G.θ G.η G.θNZ himg
      ell q hℓ₀ hℓ₁ hq₀ hq₁
  rw [←he] at hh
  exact hh

set_option maxHeartbeats 600000 in
theorem X_nonzero_coordinate_dimension (hJ:J.Nonempty) (hX:∃x:G.E,(G.physical x) 1 0≠0)
    (ell q:Vec3 K) (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![G.θ 0,0,G.θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-G.η 0,G.η 1]:Vec3 K) q=1):
    J.card≤3∧(J.card=3→∃x:G.E,x≠0∧G.cornerProj ell q x=0):=by
  let X:=↥G.E
  let L:= {i : Fin 10 // i∈J}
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
  have hAB:(∀i:L,A i 0≠0)∧(∀i:L,B i 0≠0):=G.corners_first_nonzero hX
  have hpair:∀i j:L,∃x:X,α x=Pi.single i (w i)⁻¹-Pi.single j (w j)⁻¹:=G.pair_coeff
  have hz:∀x:X,∑i:L,α x i*w i=0:=G.coeff_hyperplane
  have hXc:∀x:X,(∑i:L,α x i • dyad (A i) (B i))=F x 0 • cornerD:=G.X_corner
  have hYc:∀x:X,(∑i:L,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K):=G.Y_corner ell q hℓ₀
  have hKc:∀x:X,(∑i:L,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K):=G.K_corner ell q hq₀
  have hXne:∃x:X,F x 0≠0:=hX
  have hDim:Module.finrank K X+1=Fintype.card L:=by
    change Module.finrank K G.E+1=Fintype.card {i // i∈J}
    rw [Fintype.card_coe];exact G.E_dim ⟨i,hi⟩
  have hProj:Module.finrank K X≤Module.finrank K F.range+1:=
    G.cornerProj_rank_lower ell q hℓ₀ hℓ₁ hq₀ hq₁
  have hgen:Fintype.card L≤3∧(Fintype.card L=3→∃x:X,x≠0∧F x=0):=
    gale_X_dimension (K:=K) (X:=X) (J:=L) α F w hw A B base
      hAB.1 hAB.2 c d hpair hz hXc hYc hKc hXne hDim hProj
  change Fintype.card {i // i∈J}≤3∧(Fintype.card {i // i∈J}=3→∃x:G.E,x≠0∧G.cornerProj ell q x=0) at hgen
  rw [Fintype.card_coe] at hgen
  exact hgen

set_option maxHeartbeats 500000 in
theorem X_nonzero_case (hJ:J.Nonempty) (hX:∃x:G.E,(G.physical x) 1 0≠0):
    J.card≤3 ∧ (J.card=3→∃x:G.E,x≠0∧
      G.physical x=dyad ![G.θ 0,0,G.θ 1] ![0,-G.η 0,G.η 1]):=by
  obtain ⟨ell,hℓ₀,hℓ₁⟩:=exists_col_probe G.θ G.θNZ
  obtain ⟨q,hq₀,hq₁⟩:=exists_row_probe G.η G.ηNZ
  have he:=G.X_nonzero_coordinate_dimension hJ hX ell q hℓ₀ hℓ₁ hq₀ hq₁
  refine ⟨he.1,?_⟩
  intro hcard
  obtain ⟨x,hx,hFx⟩:=he.2 hcard
  have hB0:G.physical x≠0:=by
    intro h
    apply hx
    apply G.physical_inj
    rw [h,map_zero]
  have hF:cornerCoord ell q (G.physical x)=0:=hFx
  obtain ⟨c,hc,hp⟩:=plane_pureZ_of_corner_zero G.θ G.η G.θNZ ell q hℓ₀ hℓ₁ hq₀ hq₁
    (G.physical x) (G.physical_plane x) hB0 hF
  refine ⟨c⁻¹ • x,smul_ne_zero (inv_ne_zero hc) hx,?_⟩
  rw [map_smul,hp,smul_smul,inv_mul_cancel₀ hc,one_smul]

#print axioms M3TwoTriangle.plane_pureZ_of_corner_zero
#print axioms cornerProj_rank_lower
#print axioms X_nonzero_coordinate_dimension
#print axioms X_nonzero_case
end VFullactiveGroup
end M3TwoTriangle
