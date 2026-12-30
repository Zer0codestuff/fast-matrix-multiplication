import PlaneFiveRestriction730
import Mathlib.Algebra.Algebra.Operations
/-! Quotient-free diagonal normalization of the two physical rank-five
codes to the shared critical-product interface. -/
open scoped BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [Fintype I]

theorem weightMap_map_map730 (D:Submodule K (I→K)) (u v:I→K):
    (D.map (weightMap u)).map (weightMap v)=D.map (weightMap (fun i=>v i*u i)):=by
  have hh:(weightMap v).comp (weightMap u)=weightMap (fun i=>v i*u i):=by
    ext w i
    change v i*(u i*w i)=(v i*u i)*w i
    ring
  ext z
  constructor
  · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,hw,(LinearMap.congr_fun hh w).symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨weightMap u w,⟨w,hw,rfl⟩,LinearMap.congr_fun hh w⟩

theorem weightMap_map_top730 (u:I→K) (hu:∀i,u i≠0):
    (⊤:Submodule K (I→K)).map (weightMap u)=⊤:=by
  apply top_unique
  intro v hv
  refine ⟨fun i=>v i/u i,Submodule.mem_top,?_⟩
  funext i
  change u i*(v i/u i)=v i
  field_simp [hu i]

theorem weightMap_mul730 (D E:Submodule K (I→K)) (u v:I→K):
    (D*E).map (weightMap (fun i=>u i*v i))=
      D.map (weightMap u)*E.map (weightMap v):=by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change weightMap (fun i=>u i*v i) (x*y)∈D.map (weightMap u)*E.map (weightMap v)
    have he:weightMap (fun i=>u i*v i) (x*y)=weightMap u x*weightMap v y:=by
      funext i
      change (u i*v i)*(x i*y i)=(u i*x i)*(v i*y i)
      ring
    rw [he]
    exact Submodule.mul_mem_mul ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  · apply Submodule.mul_le.mpr
    rintro x ⟨x,hx,rfl⟩ y ⟨y,hy,rfl⟩
    refine ⟨x*y,Submodule.mul_mem_mul hx hy,?_⟩
    funext i
    change (u i*v i)*(x i*y i)=(u i*x i)*(v i*y i)
    ring

theorem exact_five_normalized730 (D D' R:Submodule K (I→K)) (u v s:I→K)
    (hu:∀i,u i≠0) (hs:∀i,s i≠0)
    (hD:Module.finrank K D=5) (hR:Module.finrank K R=6)
    (hsD:s∈D) (hD' : D'.map (weightMap s)≤R)
    (hR':R=D.map (weightMap u)⊔D.map (weightMap v))
    (hprod:D*D'=⊤):
    ∃S S' R':Submodule K (I→K),
      Module.finrank K S=5∧(1:I→K)∈S∧
      R'=S⊔S.map (diagLin (fun i=>v i/u i))∧Module.finrank K R'=6∧
      S'≤R'∧S*S'=⊤:=by
  let S:=D.map (weightMap (fun i=> (s i)⁻¹))
  let S':=D'.map (weightMap (fun i=> (u i)⁻¹))
  let R':=R.map (weightMap (fun i=> (s i)⁻¹*(u i)⁻¹))
  have hsI:Function.Injective (weightMap (fun i=> (s i)⁻¹)):=weightMap_injective _ (fun i=>inv_ne_zero (hs i))
  have huI:Function.Injective (weightMap (fun i=> (s i)⁻¹*(u i)⁻¹)):=weightMap_injective _ (fun i=>mul_ne_zero (inv_ne_zero (hs i)) (inv_ne_zero (hu i)))
  refine ⟨S,S',R',?_,?_,?_,?_,?_,?_⟩
  · exact (Submodule.equivMapOfInjective _ hsI D).finrank_eq.symm.trans hD
  · exact ⟨s,hsD,funext (fun i=>inv_mul_cancel₀ (hs i))⟩
  · change R.map (weightMap _) = _
    rw [hR',Submodule.map_sup,weightMap_map_map730,weightMap_map_map730]
    have he:(fun i=>(s i)⁻¹*(u i)⁻¹*u i)=(fun i=>(s i)⁻¹):=by
      funext i;field_simp [hu i]
    rw [he]
    change S⊔D.map (weightMap _) =S⊔S.map (diagLin _)
    rw [←weightMap_eq_diagLin]
    change S⊔D.map (weightMap _)=S⊔(D.map (weightMap _)).map (weightMap _)
    rw [weightMap_map_map730]
    have hh:(fun i=>(s i)⁻¹*(u i)⁻¹*v i)=(fun i=>(v i/u i)*(s i)⁻¹):=by
      funext i
      field_simp [hu i] <;> ring
    rw [hh]
  · exact (Submodule.equivMapOfInjective _ huI R).finrank_eq.symm.trans hR
  · have he:=Submodule.map_mono (f:=weightMap (fun i=>(s i)⁻¹*(u i)⁻¹)) hD'
    rw [weightMap_map_map730] at he
    have hh:(fun i=>(s i)⁻¹*(u i)⁻¹*s i)=(fun i=>(u i)⁻¹):=by
      funext i;field_simp [hs i]
    rw [hh] at he
    exact he
  · change D.map _*D'.map _=⊤
    rw [←weightMap_mul730,hprod]
    exact weightMap_map_top730 _ (fun i=>mul_ne_zero (inv_ne_zero (hs i)) (inv_ne_zero (hu i)))

#print axioms weightMap_map_map730
#print axioms weightMap_map_top730
#print axioms weightMap_mul730
#print axioms exact_five_normalized730
end M3Low223
