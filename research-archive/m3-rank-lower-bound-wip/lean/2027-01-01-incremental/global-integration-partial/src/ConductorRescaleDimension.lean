import FirstProductGeneric
import RescaleAtomGeneric

/-! Exact normalization transport. The implementation uses
U'=c⁻¹U, W'=cW, so D'=c²D, E'=cE, Z'=cZ. The native
representative matrices themselves are unchanged. -/
noncomputable section
open Classical
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

def wordScale (c:I→K) (hc:∀ i,c i≠0) : (I→K)≃ₗ[K](I→K) where
  toFun w:=fun i=>c i*w i
  invFun w:=fun i=>(c i)⁻¹*w i
  left_inv w:=by funext i;change (c i)⁻¹*(c i*w i)=w i;rw [←mul_assoc,inv_mul_cancel₀ (hc i),one_mul]
  right_inv w:=by funext i;change c i*((c i)⁻¹*w i)=w i;rw [←mul_assoc,mul_inv_cancel₀ (hc i),one_mul]
  map_add' w z:=by funext i;exact mul_add _ _ _
  map_smul' a w:=by funext i;change c i*(a*w i)=a*(c i*w i);ring

theorem conductorD_word_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (w:I→K) :
    w∈T.conductorD eta↔∀ u:Fin 3→K,∃ B:MatThree K,∀ i,
      T.gamma B i=T.maskLin eta u i*w i := by
  constructor
  · intro h
    obtain ⟨R,hR⟩:=T.exists_conductor_rep eta w h
    exact fun u=>⟨R u,hR u⟩
  · intro h m hm
    obtain ⟨u,rfl⟩:=hm
    obtain ⟨B,hB⟩:=h u
    exact ⟨B,funext hB⟩

theorem conductorZ_word_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (w:I→K) :
    w∈T.secondZ eta↔∀ u:Fin 3→K,∃ B:MatThree K,B.mulVec eta=0∧∀ i,
      T.beta B i=T.maskLin eta u i*w i := by
  constructor
  · intro hw u
    obtain ⟨B,hB,he⟩:=hw (T.maskLin eta u) ⟨u,rfl⟩
    exact ⟨B,hB,fun i=>congrFun he i⟩
  · intro h m hm
    obtain ⟨u,rfl⟩:=hm
    obtain ⟨B,hB,h⟩:=h u
    exact ⟨B,hB,funext h⟩

theorem conductorD_rescale_map
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) :
    (T.rescaleU c).conductorD eta=(T.conductorD eta).map
      (wordScale (fun i=>c i*c i) (fun i=>mul_ne_zero (hc i) (hc i))).toLinearMap := by
  let f:=wordScale (fun i=>c i*c i) (fun i=>mul_ne_zero (hc i) (hc i))
  ext w
  constructor
  · intro hw
    let x:=f.symm w
    refine ⟨x,?_ ,f.apply_symm_apply w⟩
    apply (conductorD_word_iff T eta x).mpr
    intro u
    obtain ⟨B,hB⟩:=(conductorD_word_iff (T.rescaleU c) eta w).mp hw u
    refine ⟨B,?_⟩
    intro i
    have hh:=hB i
    rw [rescaleU_gamma,T.rescaleU_mask] at hh
    change T.gamma B i=T.maskLin eta u i*((c i*c i)⁻¹*w i)
    field_simp [hc i] at hh ⊢
    linear_combination hh
  · rintro ⟨x,hx,rfl⟩
    apply (conductorD_word_iff (T.rescaleU c) eta (f x)).mpr
    intro u
    obtain ⟨B,hB⟩:=(conductorD_word_iff T eta x).mp hx u
    refine ⟨B,?_⟩
    intro i
    rw [rescaleU_gamma,T.rescaleU_mask,hB]
    change c i*(T.maskLin eta u i*x i)=((c i)⁻¹*T.maskLin eta u i)*((c i*c i)*x i)
    field_simp [hc i]

theorem conductorZ_rescale_map
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) :
    (T.rescaleU c).secondZ eta=(T.secondZ eta).map (wordScale c hc).toLinearMap := by
  let f:=wordScale c hc
  ext w
  constructor
  · intro hw
    let x:=f.symm w
    refine ⟨x,?_ ,f.apply_symm_apply w⟩
    apply (conductorZ_word_iff T eta x).mpr
    intro u
    obtain ⟨B,hB,hh⟩:=(conductorZ_word_iff (T.rescaleU c) eta w).mp hw u
    refine ⟨B,hB,?_⟩
    intro i
    have hh':=hh i
    rw [T.rescaleU_beta,T.rescaleU_mask] at hh'
    change T.beta B i=T.maskLin eta u i*((c i)⁻¹*w i)
    rw [hh']
    ring
  · rintro ⟨x,hx,rfl⟩
    apply (conductorZ_word_iff (T.rescaleU c) eta (f x)).mpr
    intro u
    obtain ⟨B,hB,hh⟩:=(conductorZ_word_iff T eta x).mp hx u
    refine ⟨B,hB,?_⟩
    intro i
    rw [T.rescaleU_beta,T.rescaleU_mask,hh]
    change T.maskLin eta u i*x i=((c i)⁻¹*T.maskLin eta u i)*(c i*x i)
    field_simp [hc i]

theorem maskSpace_rescale_map
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) :
    (T.rescaleU c).maskSpace eta=(T.maskSpace eta).map
      (wordScale (fun i=>(c i)⁻¹) (fun i=>inv_ne_zero (hc i))).toLinearMap := by
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨T.maskLin eta u,⟨u,rfl⟩,funext (fun i=>(T.rescaleU_mask c eta u i).symm)⟩
  · rintro ⟨x,⟨u,rfl⟩,rfl⟩
    exact ⟨u,funext (fun i=>T.rescaleU_mask c eta u i)⟩

theorem conductorE_rescale_map
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) :
    (T.rescaleU c).conductorE eta=(T.conductorE eta).map (wordScale c hc).toLinearMap := by
  unfold MatrixTape.conductorE productSpan
  rw [Submodule.map_span,maskSpace_rescale_map T eta c hc,conductorD_rescale_map T eta c hc]
  congr 1
  ext w
  constructor
  · rintro ⟨m,⟨x,hx,rfl⟩,d,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨x*y,⟨x,hx,y,hy,rfl⟩,?_⟩
    funext i
    change c i*(x i*y i)=((c i)⁻¹*x i)*((c i*c i)*y i)
    field_simp [hc i]
  · rintro ⟨w,⟨x,hx,y,hy,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    funext i
    change c i*(x i*y i)=((c i)⁻¹*x i)*((c i*c i)*y i)
    field_simp [hc i]

theorem conductor_rescale_dimensions
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (c:I→K) (hc:∀ i,c i≠0) :
    Module.finrank K ((T.rescaleU c).conductorD eta)=Module.finrank K (T.conductorD eta)∧
    Module.finrank K ((T.rescaleU c).conductorE eta)=Module.finrank K (T.conductorE eta)∧
    Module.finrank K ((T.rescaleU c).secondZ eta)=Module.finrank K (T.secondZ eta) := by
  rw [conductorD_rescale_map T eta c hc,conductorE_rescale_map T eta c hc,conductorZ_rescale_map T eta c hc]
  simp [LinearEquiv.finrank_map_eq]

set_option pp.fullNames true
#print axioms wordScale
#print axioms conductorD_rescale_map
#print axioms conductorZ_rescale_map
#print axioms conductorE_rescale_map
#print axioms conductor_rescale_dimensions
end M3Integration
