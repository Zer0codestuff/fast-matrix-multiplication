import PolynomialFrameGauge
import ArbitraryPrimitiveGauge

/-! Lift a rational generic projectivity to one homogeneous degree4
polynomial matrix directly by its four literal reference images.
Injectivity of the fraction embedding proves cross identities;
no separate specialization-open construction is needed. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K L X I:Type*} [Field K] [Field L]

theorem polynomial_frame_gauge_of_injective_model [Fintype X]
    (e:K→+*L) (φ:MvPolynomial X K→+*L) (hφ:Function.Injective φ)
    (hC:∀c:K,φ (MvPolynomial.C c)=e c)
    (V:Matrix (Fin 3) (Fin 3) K) (hV:V.det≠0)
    (b:Fin 3→K) (hb:∀i,b i≠0)
    (F:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (f4:Fin 3→MvPolynomial X K)
    (hF:∀i j,(F i j).IsHomogeneous 1) (hf4:∀i,(f4 i).IsHomogeneous 1)
    (v:I→Fin 3→K) (u:I→Fin 3→MvPolynomial X K)
    (A:Matrix (Fin 3) (Fin 3) L) (hA:A.det≠0)
    (sigma:Fin 3→L) (hsigma:∀j,sigma j≠0) (s:L) (hs:s≠0)
    (heF:F.map φ=A*V.map e*Matrix.diagonal sigma)
    (hef4:(fun j=>φ (f4 j))=s • A.mulVec ((V.map e).mulVec (fun j=>e (b j))))
    (hu:∀i,∃r:L,(fun j=>φ (u i j))=r • A.mulVec (fun j=>e (v i j))):
    ∃P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K),P.det≠0∧(∀i j,(P i j).IsHomogeneous 4)∧
      (∀i r s,u i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
        (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*u i s)∧
      (∃c:L,c≠0∧P.map φ=c • A) := by
  let P:=frameGauge F f4 (fun i=>MvPolynomial.C ((b i)⁻¹)) (V⁻¹.map MvPolynomial.C)
  have hV':(V.map e).det≠0:=by
    change (e.mapMatrix V).det≠0
    rw [←RingHom.map_det]
    exact map_ne_zero e |>.mpr hV
  have hb':∀i,e (b i)≠0:=fun i=>map_ne_zero e |>.mpr (hb i)
  obtain ⟨c,hc,hframe⟩:=frameGauge_eq_scalar A (V.map e) (F.map φ) (fun j=>φ (f4 j))
    (fun j=>e (b j)) sigma s hA hV' hb' hsigma hs heF hef4
  have hVi:V⁻¹.map e=(V.map e)⁻¹:=by
    have hh:V.map e*V⁻¹.map e=1:=by
      rw [←Matrix.map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)]
      exact Matrix.map_one e (map_zero e) (map_one e)
    calc
      V⁻¹.map e = (V.map e)⁻¹*(V.map e*V⁻¹.map e):=by
        rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV'),Matrix.one_mul]
      _=_:=by rw [hh,Matrix.mul_one]
  have hPmap:P.map φ=c • A:=by
    unfold P
    rw [frameGauge_map]
    have he:(φ ∘ fun i=>MvPolynomial.C ((b i)⁻¹))=fun i=>(e (b i))⁻¹:=by
      funext i
      simp [Function.comp_apply,hC,map_inv₀]
    have hW:(V⁻¹.map MvPolynomial.C).map φ=V⁻¹.map e:=by ext i j;exact hC _
    rw [he,hW,hVi]
    exact hframe
  have hd:P.det≠0:=by
    intro hz
    have hzero:(P.map φ).det=0:=by
      change (φ.mapMatrix P).det=0
      rw [←RingHom.map_det,hz,map_zero]
    rw [hPmap,Matrix.det_smul] at hzero
    exact (mul_ne_zero (pow_ne_zero _ hc) hA) hzero
  refine ⟨P,hd,frameGauge_homogeneous F f4 _ _ hF hf4,?_,⟨c,hc,hPmap⟩⟩
  intro i r q
  apply hφ
  rw [map_mul,map_mul]
  have hv(j:Fin 3):φ ((P.mulVec (fun k=>MvPolynomial.C (v i k))) j)=
      c*(A.mulVec (fun k=>e (v i k))) j:=by
    rw [RingHom.map_mulVec,hPmap,Matrix.smul_mulVec]
    simp [Function.comp_def,hC,Pi.smul_apply,smul_eq_mul]
  obtain ⟨w,hw⟩:=hu i
  have hU(j:Fin 3):φ (u i j)=w*(A.mulVec (fun k=>e (v i k))) j:=congrFun hw j
  rw [hU,hU,hv,hv]
  ring

set_option pp.fullNames true
#print axioms polynomial_frame_gauge_of_injective_model
end M3Integration
