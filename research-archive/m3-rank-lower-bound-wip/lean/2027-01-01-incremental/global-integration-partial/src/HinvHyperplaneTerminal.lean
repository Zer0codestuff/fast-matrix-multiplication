import HinvPlaneConstantRank
import HinvPolynomialParameter
import Mathlib.Algebra.MvPolynomial.Funext

/-! Any nonzero linear relation on the sextic normal reduces the
problem to a three-dimensional plane without changing its degree
or specified right-kernel conic. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem rank_three_hyperplane (L:(Fin 4→F)→ₗ[F]F) (hL:L≠0):
    Module.finrank F L.ker=3 := by
  have hR:L.range=⊤:=by
    obtain ⟨x,hx⟩:∃x,L x≠0:=by
      by_contra hn
      push Not at hn
      exact hL (LinearMap.ext fun x=>hn x)
    apply LinearMap.range_eq_top.mpr
    intro b
    refine ⟨(b/L x) • x,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have h:=L.finrank_range_add_finrank_ker
  rw [hR,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

theorem sextic_det_pullback_zero {n:Nat} (M:(Fin n→F)→ₗ[F]MatThree F)
    (k:Fin n→MvPolynomial (Fin 2) F) (hK:SexticKernelData M k):
    aeval (affineCurve k) (linearMatrixPolynomial M).det=0 := by
  apply Polynomial.funext
  intro t
  rw [affineCurve_substitution,binaryAffine_eval]
  change eval ![t,1] _ = _
  have hx:(![t,1]:Fin 2→F)≠0:=by intro hz;have he:=congrFun hz 1;simp at he
  rw [show eval ![t,1] (aeval k (linearMatrixPolynomial M).det)=
    (M (fun j=>eval ![t,1] (k j))).det by
      rw [eval_comp_substitution]
      rw [RingHom.map_det]
      change ((linearMatrixPolynomial M).map (eval (fun j=>eval ![t,1] (k j)))).det=_
      rw [linearMatrixPolynomial_eval]]
  simpa using (hK ![t,1] hx).2.1

theorem hinv_linear_relation_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k)
    (L:(Fin 4→F)→ₗ[F]F) (hL:L≠0)
    (hzero:∀x:Fin 2→F,L (fun j=>eval x (k j))=0)
    (hA:∀y:Fin 4→F,y≠0→L y=0→(M y).det=0→(M y).adjugate≠0):False := by
  let N:=L.ker
  let b:=Module.finBasisOfFinrankEq F N (rank_three_hyperplane L hL)
  obtain ⟨x0,hx0⟩:∃x,L x≠0:=by
    by_contra hn
    push Not at hn
    exact hL (LinearMap.ext fun x=>hn x)
  let g:(Fin 4→F)→ₗ[F](Fin 4→F):=LinearMap.id-
    (LinearMap.smulRight L ((L x0)⁻¹ • x0))
  have hg(x:Fin 4→F):g x∈N:=by
    apply LinearMap.mem_ker.mpr
    change L (x-L x • ((L x0)⁻¹ • x0))=0
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hx0,mul_one,sub_self]
  let pr:=g.codRestrict N hg
  let B:(Fin 3→F)≃ₗ[F]N:=b.equivFun.symm
  let e:(Fin 3→F)→ₗ[F](Fin 4→F):=N.subtype.comp B.toLinearMap
  let c:(Fin 4→F)→ₗ[F](Fin 3→F):=B.symm.toLinearMap.comp pr
  let k':Fin 3→MvPolynomial (Fin 2) F:=polynomialLinearImage c k
  let M':(Fin 3→F)→ₗ[F]MatThree F:=M.comp e
  have hEval(x:Fin 2→F):e (fun j=>eval x (k' j))=fun j=>eval x (k j):=by
    have hc:(fun j=>eval x (k' j))=c (fun j=>eval x (k j)):=funext (polynomialLinearImage_eval c k x)
    rw [hc]
    change (B (B.symm (pr (fun j=>eval x (k j))))).val=_
    rw [B.apply_symm_apply]
    change (fun j=>eval x (k j))-L (fun j=>eval x (k j)) • ((L x0)⁻¹ • x0)=_
    rw [hzero,zero_smul,sub_zero]
  have hk':∀i,(k' i).IsHomogeneous 6:=polynomialLinearImage_homogeneous c k 6 hk
  have hb':BinaryBasepointFree k':=by
    intro x hx
    by_contra hn
    push Not at hn
    have hz:(fun j=>eval x (k' j))=0:=funext hn
    have hh:=hEval x
    rw [hz,map_zero] at hh
    obtain ⟨j,hj⟩:=hbase x hx
    exact hj (congrFun hh.symm j)
  have hK':SexticKernelData M' k':=by
    intro x hx
    change let T:=M (e (fun j=>eval x (k' j)));T.adjugate≠0∧T.det=0∧T.mulVec (fun i=>eval x (binaryVeronese i))=0
    rw [hEval]
    exact hK x hx
  have hA':∀y:Fin 3→F,y≠0→(M' y).det=0→(M' y).adjugate≠0:=by
    intro y hy hd
    apply hA (e y) _ _ hd
    · intro hz
      apply hy
      apply B.injective
      apply Subtype.ext
      simpa [e] using hz
    · exact LinearMap.mem_ker.mp (B y).property
  exact hinv_plane_terminal M' k' hk' hb' hK' (sextic_det_pullback_zero M' k' hK') hA'

set_option pp.fullNames true
#print axioms rank_three_hyperplane
#print axioms sextic_det_pullback_zero
#print axioms hinv_linear_relation_impossible
end M3Integration
