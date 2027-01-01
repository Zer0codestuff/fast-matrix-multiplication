import FirstRepLinear
import T2ConciseProduct
/-! Native conductor representative rank equals its product rank when
its first-code domain is one-dimensional; cubic linearization preserves rank. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K:Type*} [Field K]
variable {I:Type*} [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.firstRep_rank_of_e_d_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (d:T.conductorD eta) (hd:T.conductorD eta=K∙d.val):
    Module.finrank K (h.firstRepLin eta d).range=Module.finrank K (T.conductorE eta):=by
  let C:=h.firstRepLin eta d
  have he:C.range.map T.gammaLin=T.conductorE eta:=by
    apply le_antisymm
    · rintro w ⟨_,⟨u,rfl⟩,rfl⟩
      have hh:T.gammaLin (C u)=T.maskLin eta u*d.val:=funext (h.gamma_firstRepLin eta d u)
      rw [hh]
      exact mul_mem_productSpan (show T.maskLin eta u∈T.maskSpace eta from ⟨u,rfl⟩) d.property
    · apply Submodule.span_le.mpr
      rintro w ⟨m,hm,z,hz,rfl⟩
      obtain ⟨u,rfl⟩:=hm
      rw [hd] at hz
      obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hz
      refine ⟨C (a•u),⟨_,rfl⟩,?_⟩
      have hh:T.gammaLin (C (a•u))=T.maskLin eta (a•u)*d.val:=funext (h.gamma_firstRepLin eta d (a•u))
      rw [hh,map_smul]
      funext i
      change (a*T.maskLin eta u i)*d.val i=T.maskLin eta u i*(a*d.val i)
      ring
  exact ((Submodule.equivMapOfInjective T.gammaLin h.gammaLin_injective C.range).finrank_eq).trans (congrArg (fun L:Submodule K (I→K)=>Module.finrank K L) he)

theorem conductorCubicLinear_ker (C:(Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K):
    (conductorCubicLinear C).ker=C.ker:=by
  ext u
  constructor
  · intro hu
    change C u=0
    ext p s
    have he:conductorCubicLinear C u=0:=hu
    have hh:=LinearMap.congr_fun (LinearMap.congr_fun he (Pi.single p (1:K))) (Pi.single s (1:K))
    simp only [LinearMap.zero_apply] at hh
    change dotProduct (Matrix.vecMul (Pi.single p 1) (C u)) (Pi.single s 1)=0 at hh
    simpa [Matrix.single_one_vecMul,Matrix.row,dotProduct_single_one] using hh
  · intro hu
    change conductorCubicLinear C u=0
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro s
    change dotProduct (Matrix.vecMul v (C u)) s=0
    rw [show C u=0 from hu,Matrix.vecMul_zero,zero_dotProduct]

theorem conductorCubicLinear_rank (C:(Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K):
    Module.finrank K (conductorCubicLinear C).range=Module.finrank K C.range:=by
  have h1:=LinearMap.finrank_range_add_finrank_ker C
  let F:(Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]K)):=conductorCubicLinear C
  have h2:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Fin 3→K) (V₂:=((Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]K))) F
  change Module.finrank K (conductorCubicLinear C).range+Module.finrank K (conductorCubicLinear C).ker=Module.finrank K (Fin 3→K) at h2
  rw [conductorCubicLinear_ker] at h2
  omega

#print axioms MatrixTape.BrentExact.firstRep_rank_of_e_d_one
#print axioms conductorCubicLinear_rank
end M3Foundation
