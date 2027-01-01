import OffDiagonalInfinite
import DyadMDS

/-! Separate physical basis gauges of a 3-by-3 dyad bank. These preserve
rank-one projective finiteness and expose the diagonal-unit chart. -/
open scoped BigOperators Matrix
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def gaugeCols (L:(Fin 3→K)≃ₗ[K] (Fin 3→K)) : MatThree K≃ₗ[K] MatThree K where
  toFun M p q:=L (fun j=>M j q) p
  invFun M p q:=L.symm (fun j=>M j q) p
  left_inv M:=by ext p q; exact congrFun (L.symm_apply_apply (fun j=>M j q)) p
  right_inv M:=by ext p q; exact congrFun (L.apply_symm_apply (fun j=>M j q)) p
  map_add':=by intro M N; ext p q; exact congrFun (L.map_add (fun j=>M j q) (fun j=>N j q)) p
  map_smul':=by intro a M; ext p q; exact congrFun (L.map_smul a (fun j=>M j q)) p

def gaugeRows (R:(Fin 3→K)≃ₗ[K] (Fin 3→K)) : MatThree K≃ₗ[K] MatThree K :=
  ((Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).trans (gaugeCols R)).trans
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K)

def dyadGauge (L R:(Fin 3→K)≃ₗ[K] (Fin 3→K)) : MatThree K≃ₗ[K] MatThree K :=
  (gaugeCols L).trans (gaugeRows R)

theorem gaugeCols_outer (L:(Fin 3→K)≃ₗ[K] (Fin 3→K)) (a b:Fin 3→K) :
    gaugeCols L (Matrix.vecMulVec a b)=Matrix.vecMulVec (L a) b := by
  ext p q
  change L (fun j=>a j*b q) p=L a p*b q
  have he:(fun j=>a j*b q)=b q • a := by funext j;simp [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_smul]
  simp [Pi.smul_apply,smul_eq_mul,mul_comm]

theorem gaugeRows_outer (R:(Fin 3→K)≃ₗ[K] (Fin 3→K)) (a b:Fin 3→K) :
    gaugeRows R (Matrix.vecMulVec a b)=Matrix.vecMulVec a (R b) := by
  change (gaugeCols R (Matrix.vecMulVec a b).transpose).transpose=_
  have he:(Matrix.vecMulVec a b).transpose=Matrix.vecMulVec b a := by
    ext p q
    simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,mul_comm]
  rw [he,gaugeCols_outer]
  ext p q
  simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,mul_comm]

theorem dyadGauge_outer (L R:(Fin 3→K)≃ₗ[K] (Fin 3→K)) (a b:Fin 3→K) :
    dyadGauge L R (Matrix.vecMulVec a b)=Matrix.vecMulVec (L a) (R b) := by
  change gaugeRows R (gaugeCols L (Matrix.vecMulVec a b))=_
  rw [gaugeCols_outer,gaugeRows_outer]

theorem dyadGauge_symm_outer (L R:(Fin 3→K)≃ₗ[K] (Fin 3→K)) (a b:Fin 3→K) :
    (dyadGauge L R).symm (Matrix.vecMulVec a b)=Matrix.vecMulVec (L.symm a) (R.symm b) := by
  apply (dyadGauge L R).injective
  rw [LinearEquiv.apply_symm_apply,dyadGauge_outer,L.apply_symm_apply,R.apply_symm_apply]

theorem dyadGauge_finite_lines (L R:(Fin 3→K)≃ₗ[K] (Fin 3→K))
    (W:Submodule K (MatThree K)) (hfin:(rankOneLines W).Finite) :
    (rankOneLines (W.map (dyadGauge L R).toLinearMap)).Finite := by
  classical
  apply (hfin.image (fun H=>H.map (dyadGauge L R).toLinearMap)).subset
  rintro H ⟨a,b,ha,hb,hW,rfl⟩
  let a':=L.symm a
  let b':=R.symm b
  have ha':a'≠0 := by intro he;apply ha;change L.symm a=0 at he;rw [←L.apply_symm_apply a,he,map_zero]
  have hb':b'≠0 := by intro he;apply hb;change R.symm b=0 at he;rw [←R.apply_symm_apply b,he,map_zero]
  have hW':Matrix.vecMulVec a' b'∈W := by
    obtain ⟨M,hM,he⟩:=hW
    have hh:=congrArg (dyadGauge L R).symm he
    simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at hh
    rw [dyadGauge_symm_outer] at hh
    exact hh ▸ hM
  refine ⟨K∙Matrix.vecMulVec a' b',⟨a',b',ha',hb',hW',rfl⟩,?_⟩
  change (K∙Matrix.vecMulVec a' b').map (dyadGauge L R).toLinearMap=K∙Matrix.vecMulVec a b
  rw [Submodule.map_span,Set.image_singleton]
  change K∙(dyadGauge L R (Matrix.vecMulVec a' b'))=_
  rw [dyadGauge_outer,L.apply_symm_apply,R.apply_symm_apply]

noncomputable def diagonalGauge (v:Fin 3→K) (hv:∀ p,v p≠0) :
    (Fin 3→K)≃ₗ[K] (Fin 3→K) where
  toFun a p:=(v p)⁻¹*a p
  invFun a p:=v p*a p
  left_inv a:=by funext p;change v p*((v p)⁻¹*a p)=a p;rw [←mul_assoc,mul_inv_cancel₀ (hv p),one_mul]
  right_inv a:=by funext p;change (v p)⁻¹*(v p*a p)=a p;rw [←mul_assoc,inv_mul_cancel₀ (hv p),one_mul]
  map_add':=by intro a b;funext p;simp [mul_add]
  map_smul':=by intro c a;funext p;simp [mul_left_comm]

theorem diagonalGauge_vec (v:Fin 3→K) (hv:∀ p,v p≠0) :
    diagonalGauge v hv v=1 := by
  funext p
  exact inv_mul_cancel₀ (hv p)

theorem diagonalGauge_single (v:Fin 3→K) (hv:∀ p,v p≠0) (j:Fin 3) :
    diagonalGauge v hv (Pi.single j 1)=((v j)⁻¹) • (Pi.single j (1:K)) := by
  classical
  funext p
  by_cases hp:p=j
  · subst p; simp [diagonalGauge,Pi.single_apply]
  · simp [diagonalGauge,Pi.single_apply,hp]

#print axioms dyadGauge_outer
#print axioms dyadGauge_symm_outer
#print axioms dyadGauge_finite_lines
#print axioms diagonalGauge_vec
#print axioms diagonalGauge_single
end M3Integration
