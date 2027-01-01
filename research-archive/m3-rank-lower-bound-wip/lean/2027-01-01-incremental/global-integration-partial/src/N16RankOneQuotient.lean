import NormalEvalAffine
import AdjugateNormalCombination
import AdjugateNodeBudget
import DefectOneRegularFibre
import ConicFibreExistence

/-! Elementary nonsymmetric n16 one-dimensional quotient terminal.
No rank-one curve geometry or residue comparison is needed. The
literal common projected row coefficients are explicit premises here;
the preceding split-defect and quotient-rank reduction supplies them. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem primitive_adjugate_eval_kernel
    (N:Fin 3→MatThree K) (M:Matrix (Fin 3) (Fin 3) K[X])
    (hM:M=(normalQuadraticColumns N).transpose) (hdet:M.det=0)
    (g:K[X]) (u c v d:Fin 3→K[X])
    (hu:∑ i,c i*u i=1) (hv:∑ i,d i*v i=1)
    (hfac:∀ i j,M.adjugate i j=g*u i*v j)
    (z:K) (hz:g.eval z≠0) :
    (Matrix.of fun j p:Fin 3=>(N j).transpose.mulVec (affineQuad z) p).mulVecLin.ker=
      K∙(fun p=>(u p).eval z) := by
  let A:MatThree K:=Matrix.of fun j p:Fin 3=>(N j).transpose.mulVec (affineQuad z) p
  have he: M.map (Polynomial.evalRingHom z)=A := by
    ext j p
    change (M j p).eval z=_
    rw [hM,Matrix.transpose_apply,normalQuadraticColumns_eval]
    rfl
  have hA:A.det=0 := by
    rw [←he]
    change ((Polynomial.evalRingHom z).mapMatrix M).det=0
    rw [←(Polynomial.evalRingHom z).map_det,hdet,map_zero]
  have hAdj:A.adjugate=g.eval z • Matrix.vecMulVec (fun p=>(u p).eval z) (fun p=>(v p).eval z) := by
    rw [←he]
    change ((Polynomial.evalRingHom z).mapMatrix M).adjugate=_
    rw [←RingHom.map_adjugate]
    ext i j
    change (M.adjugate i j).eval z=_
    rw [hfac]
    simp [Matrix.smul_apply,Matrix.vecMulVec_apply]
    ring
  exact adjugate_factor_kernel A hA _ _ (primitive_polynomial_vector_nonzero_at u c hu z)
    (primitive_polynomial_vector_nonzero_at v d hv z) _ hz hAdj

theorem fixed_n16_rankOneQuotient_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E E':Submodule K (MatThree K)) (hEE':E≤E')
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (N:Fin 3→MatThree K) (hN:LinearIndependent K N) (hNE':∀ j,N j∈frobNormalBank E')
    (g:I→Fin n) (w k:I→K) (t:Fin n→K) (ht:Function.Injective t) (hn:8≤n)
    (hact:∀ j:Fin n,∃ i:I,g i=j∧w i≠0)
    (hV:∀ i,w i≠0→T.V i≠0)
    (Z:MatThree K) (hZ:Z∉E) (ell:Fin 3→K) (hell:ell≠0)
    (hf:∀ i,w i≠0→∀ q:Fin 3,
      Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s)-(k i*ell q) • Z∈E)
    (hVE:∀ i,w i≠0→∀ q:Fin 3,
      Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s)∈E')
    (P:Finset (Fin n)) (hP:6≤P.card)
    (hPact:∀ j∈P,∃ i:I,g i=j∧w i≠0∧k i≠0) : False := by
  let M:Matrix (Fin 3) (Fin 3) K[X]:=(normalQuadraticColumns N).transpose
  have hNE:∀ j,N j∈frobNormalBank E := by
    intro j
    apply (mem_frobNormalBank_iff E (N j)).mpr
    intro C hC
    exact (mem_frobNormalBank_iff E' (N j)).mp (hNE' j) C (hEE' hC)
  have hdet:M.det=0 := by
    by_contra h0
    have hdeg:M.det.natDegree≤6:=det_quadratic_degree_le _ (fun j p=>quadraticPoly_degree_le _ _ _)
    let S:=Finset.univ.image t
    have hS:S.card=n:=by rw [Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin]
    have hroots:S.val⊆M.det.roots := by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (show z∈S from hz)
      obtain ⟨i,hiG,hw⟩:=hact j
      obtain ⟨q,hq⟩:∃ q:Fin 3,(fun s=>T.V i q s)≠0 := by
        by_contra! h
        apply hV i hw
        ext p q
        exact congrFun (h p) q
      apply (Polynomial.mem_roots h0).mpr
      change M.det.eval (t j)=0
      change (Polynomial.evalRingHom (t j)) M.det=0
      rw [(Polynomial.evalRingHom (t j)).map_det]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨fun s=>T.V i q s,hq,?_⟩
      funext k
      have hh: frobToDual (N k) (Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s))=0:=
        (mem_frobNormalBank_iff E' (N k)).mp (hNE' k) _ (hVE i hw q)
      rw [frobToDual_apply,hiG] at hh
      change (∑ p:Fin 3,(M k p).eval (t j)*T.V i q p)=0
      simp only [M,Matrix.transpose_apply,normalQuadraticColumns_eval,Matrix.mulVec,dotProduct]
      simp only [Matrix.vecMulVec_apply] at hh
      rw [Finset.sum_comm] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have he:=Polynomial.card_le_degree_of_subset_roots (Z:=S) hroots
    omega
  have hminor:¬∀ p q i j,M p i*M q j=M p j*M q i := by
    intro hh
    apply normalQuadraticColumns_not_rankone (frobNormalBank E) F hF N hN hNE
    intro p q i j
    have h:=hh i j p q
    simpa [M,mul_comm] using h
  obtain ⟨f,u,c,v,d,hf0,hu,hv,hfac,hdeg⟩:=quadratic_adjugate_factor M hdet hminor
    (fun p q=>quadraticPoly_degree_le _ _ _)
  have hu0:∃ i,u i≠0:=by
    by_contra! h
    simp [h] at hu
  have hv0:∃ j,v j≠0:=by
    by_contra! h
    simp [h] at hv
  have hvpos:=adjugate_normal_factor_positive N hN M rfl hdet f hf0 u v hu0 hv0 hfac
  let r(z:K):Fin 3→K:=fun p=>(u p).eval z
  have hline(j:Fin n)(hj:f.eval (t j)≠0)(s:Fin 3→K)
      (hs:Matrix.vecMulVec (affineQuad (t j)) s∈E') : s∈K∙r (t j) :=
    regular_conic_rowline E' (affineQuad (t j)) N hNE' _ (fun _ _=>rfl) _ 
      (primitive_adjugate_eval_kernel N M rfl hdet f u c v d hu hv hfac (t j) hj) s hs
  have hprojecting:(P.filter (fun j=>f.eval (t j)≠0)).card≤3 := by
    let J:=P.filter (fun j=>f.eval (t j)≠0)
    choose i hiG hwi hki using hPact
    let sel:{j // j∈J}→I:=fun j=>i j.val (Finset.mem_filter.mp j.property).1
    have hsel:Function.Injective sel:=by
      intro a b h
      apply Subtype.ext
      exact (hiG a.val _).symm.trans ((congrArg g h).trans (hiG b.val _))
    let S:=Finset.univ.image sel
    have hS:S.card=J.card:=by rw [Finset.card_image_of_injective _ hsel,Finset.card_univ,Fintype.card_coe]
    have hpoint:=strong_pointCapacity hT.rotate (by decide) (by decide) (by decide) hi.le ell hell S
    have hmem:∀ l∈S,∀ q:Fin 3,(fun p=>T.V l p q)∈K∙ell := by
      intro l hl q
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hl
      have hj: j.val∈P:=(Finset.mem_filter.mp j.property).1
      obtain ⟨b,hb⟩:=regular_projecting_literal_column E E' hEE' Z hZ (affineQuad (t j.val)) (r (t j.val)) ell
        (by intro he;have hh:=congrFun he 0;simpa [affineQuad] using hh) (primitive_polynomial_vector_nonzero_at u c hu _) hell
        (T.V (sel j)) (k (sel j)) (hki j.val hj)
        (fun p=>by simpa [sel,hiG j.val hj] using hf (sel j) (hwi j.val hj) p)
        (fun p=>by simpa [sel,hiG j.val hj] using hVE (sel j) (hwi j.val hj) p)
        (hline j.val (Finset.mem_filter.mp j.property).2)
      change (fun p=>T.V (sel j) p q)∈K∙ell
      rw [hb]
      exact Submodule.mem_span_singleton.mpr ⟨b q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
    have hh:=hpoint hmem
    rw [hS] at hh
    exact hh
  have hregular(hconst:∀ p,(u p).natDegree=0):
      (Finset.univ.filter (fun j:Fin n=>f.eval (t j)≠0)).card≤3 := by
    let J:=Finset.univ.filter (fun j:Fin n=>f.eval (t j)≠0)
    let r0:Fin 3→K:=fun p=>(u p).coeff 0
    have hr(z:K):r z=r0 := by
      funext p
      change (u p).eval z=(u p).coeff 0
      have he:u p=Polynomial.C ((u p).coeff 0):=Polynomial.eq_C_of_natDegree_le_zero (by rw [hconst])
      conv_lhs => rw [he,Polynomial.eval_C]
    have hr0:r0≠0:=by rw [←hr 0];exact primitive_polynomial_vector_nonzero_at u c hu 0
    choose i hiG hw using hact
    let sel:{j // j∈J}→I:=fun j=>i j.val
    have hsel:Function.Injective sel:=by
      intro a b h;apply Subtype.ext;exact (hiG a.val).symm.trans ((congrArg g h).trans (hiG b.val))
    let S:=Finset.univ.image sel
    have hS:S.card=J.card:=by rw [Finset.card_image_of_injective _ hsel,Finset.card_univ,Fintype.card_coe]
    have hcap:=exact_native_row_point T.rotate hT.rotate hi.le (K∙r0) (finrank_span_singleton hr0) S
    have hmem:∀ l∈S,∀ p:Fin 3,(fun q=>T.rotate.U l p q)∈K∙r0 := by
      intro l hl p
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hl
      rw [←hr (t j.val)]
      apply hline j.val (Finset.mem_filter.mp j.property).2
      change Matrix.vecMulVec (affineQuad (t j.val)) (fun q=>T.V (sel j) p q)∈E'
      simpa [sel,hiG j.val] using hVE (i j.val) (hw j.val) p
    have hh:=hcap hmem
    rw [hS] at hh
    exact hh
  exact adjugate_nodeBudget_impossible t ht (by simpa) P hP f hf0 u v hu0 hvpos hdeg hprojecting hregular

set_option pp.fullNames true
#print axioms primitive_adjugate_eval_kernel
#print axioms fixed_n16_rankOneQuotient_impossible
end M3Integration
