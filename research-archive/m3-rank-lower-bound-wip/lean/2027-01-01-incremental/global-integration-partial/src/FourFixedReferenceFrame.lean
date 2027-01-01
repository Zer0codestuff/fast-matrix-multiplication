import SymbolicReferenceFrameGauge
import ArbitraryReferenceProjectiveDegree
import MovingResponseFrame

/-! Choose a reference basis and a fourth general-position vector.
Every coordinate of its basis expansion is nonzero by the exact
three-reference determinant hypothesis. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I]

theorem fourth_general_position_coordinates
    (v:Fin 4→Fin 3→K)
    (hTriple:∀i j k:Fin 4,i≠j→i≠k→j≠k→(fixedTriple (v i) (v j) (v k)).det≠0):
    ∃ (V:MatThree K)(b:Fin 3→K),V.det≠0∧(∀i:Fin 3,V.col i=v (Fin.castLE (by decide:3≤4) i))∧
      V.mulVec b=v 3∧∀i,b i≠0 := by
  let V:=fixedTriple (v 0) (v 1) (v 2)
  have hV:V.det≠0:=hTriple 0 1 2 (by decide) (by decide) (by decide)
  let b:=V⁻¹.mulVec (v 3)
  have hb:V.mulVec b=v 3:=by
    change V.mulVec (V⁻¹.mulVec (v 3))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),Matrix.one_mulVec]
  refine ⟨V,b,hV,?_,hb,?_⟩
  · intro j
    funext p
    fin_cases j <;>rfl
  · intro j hz
    have hcell(p:Fin 3):v 3 p=v 0 p*b 0+v 1 p*b 1+v 2 p*b 2:=by
      have hh:=congrFun hb p
      change V.mulVec b p=v 3 p at hh
      simpa [V,fixedTriple,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using hh.symm
    fin_cases j
    · have hD:(fixedTriple (v 1) (v 2) (v 3)).det≠0:=hTriple 1 2 3 (by decide) (by decide) (by decide)
      apply hD
      rw [Matrix.det_fin_three]
      simp [fixedTriple]
      change b (0:Fin 3)=0 at hz
      simp_rw [hcell]
      simp only [hz,mul_zero,zero_add]
      ring
    · have hD:(fixedTriple (v 0) (v 2) (v 3)).det≠0:=hTriple 0 2 3 (by decide) (by decide) (by decide)
      apply hD
      rw [Matrix.det_fin_three]
      simp [fixedTriple]
      change b (1:Fin 3)=0 at hz
      simp_rw [hcell]
      simp only [hz,mul_zero,add_zero]
      ring
    · have hD:(fixedTriple (v 0) (v 1) (v 3)).det≠0:=hTriple 0 1 3 (by decide) (by decide) (by decide)
      apply hD
      rw [Matrix.det_fin_three]
      simp [fixedTriple]
      change b (2:Fin 3)=0 at hz
      simp_rw [hcell]
      simp only [hz,mul_zero,add_zero]
      ring

theorem primitive_degree_one_gauge_from_rational_references
    {L X:Type*} [Field L] [Fintype X]
    (e:K→+*L) (φ:MvPolynomial X K→+*L) (hφ:Function.Injective φ)
    (hC:∀c:K,φ (MvPolynomial.C c)=e c)
    (v:I→Fin 3→K) (hv:∀i,v i≠0)
    (hTriple:∀i j k,i≠j→i≠k→j≠k→(fixedTriple (v i) (v j) (v k)).det≠0)
    (hI:7≤Fintype.card I)
    (u:I→Fin 3→MvPolynomial X K) (hu:∀i,u i≠0) (hU:∀i r,(u i r).IsHomogeneous 1)
    (A:MatThree L) (hA:A.det≠0) (sigma:I→L) (hsigma:∀i,sigma i≠0)
    (hmodel:∀i,(fun j=>φ (u i j))=sigma i • A.mulVec (fun j=>e (v i j))):
    ∃ (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K))(d:Nat),d≤1∧P.det≠0∧
      (∀i j,(P i j).IsHomogeneous d)∧
      (∀i r s,u i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
        (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*u i s)∧
      (∃c:L,c≠0∧P.map φ=c • A) := by
  let j:Fin 4↪I:=⟨fun k=>((Fintype.equivFin I).symm) (Fin.castLE (by omega:4≤Fintype.card I) k),
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective (by omega:4≤Fintype.card I))⟩
  let v4:Fin 4→Fin 3→K:=fun k=>v (j k)
  obtain ⟨V,b,hV,hcol,hb,hb0⟩:=fourth_general_position_coordinates v4 (fun i k l hi hk hl=>
    hTriple _ _ _ (fun h=>hi (j.injective h)) (fun h=>hk (j.injective h)) (fun h=>hl (j.injective h)))
  let k:Fin 3→I:=fun l=>j (Fin.castLE (by decide:3≤4) l)
  let F:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=fun r l=>u (k l) r
  let f4:=u (j 3)
  let sig:Fin 3→L:=fun l=>sigma (k l)
  have heF:F.map φ=A*V.map e*Matrix.diagonal sig:=by
    ext r l
    rw [Matrix.mul_diagonal]
    have he:=congrFun (hmodel (k l)) r
    have hVcol:(V.map e).col l=(fun q=>e (v (k l) q)):=by
      funext q
      exact congrArg e (congrFun (hcol l) q)
    change φ (u (k l) r)=((A*V.map e).col l r)*sig l
    rw [Matrix.col_mul_eq_mulVec_col,hVcol]
    simpa [sig,Pi.smul_apply,smul_eq_mul,mul_comm] using he
  have hef4:(fun l=>φ (f4 l))=sigma (j 3) • A.mulVec ((V.map e).mulVec (fun q=>e (b q))):=by
    rw [show (V.map e).mulVec (fun q=>e (b q))=(fun q=>e (v (j 3) q)) from by
      funext q
      have hq:=congrArg e (congrFun hb q)
      simpa [v4,Matrix.mulVec,dotProduct,map_sum,map_mul] using hq]
    exact hmodel (j 3)
  obtain ⟨P,hP,hHom,hCross,c,hc,hPmap⟩:=polynomial_frame_gauge_of_injective_model e φ hφ hC V hV b hb0 F f4
    (fun r l=>hU _ r) (hU _) v u A hA sig (fun l=>hsigma (k l)) (sigma (j 3)) (hsigma _) heF hef4
    (fun i=>⟨sigma i,hmodel i⟩)
  obtain ⟨g,Q,d,hg,hd,hQ,hPQ,hHomQ,hPrim⟩:=primitive_homogeneous_matrix_extract P 4 hHom hP
  have hCrossQ:=arbitrary_reference_cross_cancel P Q g hg hPQ v u hCross
  have hd1:=arbitrary_reference_projective_degree_le_one Q v hTriple hv u d hI hQ hu hPrim hHomQ
    (fun i r=>(hU i r).totalDegree_le) hCrossQ
  have hg0:φ g≠0:=fun hz=>hg (hφ (hz.trans (map_zero φ).symm))
  have he:φ g • Q.map φ=c • A:=by
    calc
      _=(g • Q).map φ:=by ext i j;simp [Matrix.smul_apply,smul_eq_mul,map_mul]
      _=P.map φ:=by rw [←hPQ]
      _=_:=hPmap
  have hQmap:Q.map φ=(c/φ g) • A:=by
    ext i j
    have hh:=congrFun (congrFun he i) j
    change φ g*(Q.map φ) i j=c*A i j at hh
    change (Q.map φ) i j=(c/φ g)*A i j
    field_simp [hg0]
    linear_combination hh
  exact ⟨Q,d,hd1,hQ,hHomQ,hCrossQ,⟨c/φ g,div_ne_zero hc hg0,hQmap⟩⟩

set_option pp.fullNames true
#print axioms fourth_general_position_coordinates
#print axioms primitive_degree_one_gauge_from_rational_references
end M3Integration
