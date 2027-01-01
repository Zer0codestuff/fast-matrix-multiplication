import H4PassiveReferenceBudget
import H4PassiveReferenceGeometry

/-! Native moving H4 passive-reference label bound, after the exact
rational left/right frame has been extracted. All high labels, even
multiple labels in one passive group, are counted by literal span3. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Foundation
open scoped Matrix BigOperators
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J]

theorem symbolicMatrixEvalPoly_vector_nonzero (U:MatThree K) (hU:U≠0):
    (fun p=>symbolicMatrixEvalPoly U p)≠0 := by
  intro hz
  apply hU
  ext p q
  have hh:=symbolicMatrixEvalPoly_coeff U p q
  rw [show symbolicMatrixEvalPoly U p=0 from congrFun hz p,MvPolynomial.coeff_zero] at hh
  exact hh.symm

theorem symbolic_passive_high_labels_le_five
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (v:J→Fin 3→K) (hv:∀j,v j≠0) (t:J→SourceField K) (ht:Function.Injective t)
    (A H:MatThree (SourceField K)) (hA:A.det≠0) (hH:H.det≠0)
    (tau:J→SourceField K) (htau:∀j,tau j≠0)
    (hV:∀j,H.mulVec (sourceConstVec (v j))=tau j • affineQuad (t j))
    (hJ:7≤Fintype.card J) (rep:J→I) (hUrep:∀j,T.U (rep j)≠0)
    (sigma:J→SourceField K) (hS:∀j,sigma j≠0)
    (hU:∀j,((symbolicTape T).U (rep j)).mulVec (symbolicSource K)=sigma j • A.mulVec (affineQuad (t j)))
    (G:Finset I) (g:I→J) (rho:I→SourceField K)
    (hrho:∀i∈G,rho i≠0)
    (hUG:∀i∈G,((symbolicTape T).U i).mulVec (symbolicSource K)=rho i • A.mulVec (affineQuad (t (g i))))
    (hHigh:∀i∈G,∀a b:Fin 3→K,T.U i≠Matrix.vecMulVec a b):G.card≤5 := by
  let L:=SourceField K
  let e:=sourceEmbedding K
  let φ: MvPolynomial (Fin 3) K→+*L:=algebraMap (MvPolynomial (Fin 3) K) L
  have hφ:Function.Injective φ:=IsFractionRing.injective _ _
  have hφC:∀c:K,φ (MvPolynomial.C c)=e c:=fun _=>rfl
  have hTriple:=conic_fixed_reference_triples e v t ht H tau htau hV
  let u:J→Fin 3→MvPolynomial (Fin 3) K:=fun j=>symbolicMatrixEvalPoly (T.U (rep j))
  let sig:J→L:=fun j=>sigma j/tau j
  let R:=A*H
  have hR:R.det≠0:=by change (A*H).det≠0;rw [Matrix.det_mul];exact mul_ne_zero hA hH
  have hmodel(j:J):(fun p=>φ (u j p))=sig j • R.mulVec (fun q=>e (v j q)):=by
    have he:∀p,φ (u j p)=((symbolicTape T).U (rep j)).mulVec (symbolicSource K) p:=
      fun p=>symbolicMatrixEvalPoly_symbolic (T.U (rep j)) p
    simp_rw [he]
    exact relative_reference_eval A H (sourceConstVec (v j)) (t j) (tau j) (sigma j)
      (htau j) (hS j) _ (hV j) (hU j)
  obtain ⟨P,d,hd,hP,hHom,hCross,c,hc,hPmap⟩:=primitive_degree_one_gauge_from_rational_references e φ hφ hφC
    v hv hTriple hJ u (fun j=>symbolicMatrixEvalPoly_vector_nonzero _ (hUrep j))
    (fun j r=>symbolicMatrixEvalPoly_homogeneous _ r) R hR sig (fun j=>div_ne_zero (hS j) (htau j)) hmodel
  apply high_fixed_reference_label_count T h hi P d hHom hd hP G (fun i=>v (g i)) hHigh (fun i _=>hv (g i))
  intro i hi r s
  apply hφ
  rw [map_mul,map_mul]
  have hu:(fun p=>φ (symbolicMatrixEvalPoly (T.U i) p))=(rho i/tau (g i)) • R.mulVec (sourceConstVec (v (g i))):=by
    have he:∀p,φ (symbolicMatrixEvalPoly (T.U i) p)=((symbolicTape T).U i).mulVec (symbolicSource K) p:=
      fun p=>symbolicMatrixEvalPoly_symbolic (T.U i) p
    simp_rw [he]
    exact relative_reference_eval A H (sourceConstVec (v (g i))) (t (g i)) (tau (g i)) (rho i)
      (htau (g i)) (hrho i hi) _ (hV (g i)) (hUG i hi)
  have hp(q:Fin 3):φ ((P.mulVec (fun j=>MvPolynomial.C (v (g i) j))) q)=c*R.mulVec (sourceConstVec (v (g i))) q:=by
    rw [RingHom.map_mulVec,hPmap,Matrix.smul_mulVec]
    rfl
  have hu'(q:Fin 3):φ (symbolicMatrixEvalPoly (T.U i) q)=
      (rho i/tau (g i))*R.mulVec (sourceConstVec (v (g i))) q:=congrFun hu q
  rw [hu',hu',hp,hp]
  ring

set_option pp.fullNames true
#print axioms symbolicMatrixEvalPoly_vector_nonzero
#print axioms symbolic_passive_high_labels_le_five
end M3Integration
