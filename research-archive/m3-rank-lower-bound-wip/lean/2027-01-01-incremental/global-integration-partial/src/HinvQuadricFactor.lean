import HinvHyperplaneTerminal
import HomogeneousFactor
import HinvBinaryDegreeRigidity

/-! Any nonzero homogeneous quadratic relation is either prime or
has a degree-one factor. On the integral binary parameter ring,
a factor vanishes identically; its evaluation is one nonzero
linear functional. This removes all reducible quadric strata. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F X:Type*} [Field F] [IsAlgClosed F] [Fintype X]

theorem homogeneous_nonunit_degree_pos (p:MvPolynomial X F) (hp:p≠0) (hn:¬IsUnit p):
    0<p.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
  rw [he] at hp hn
  exact hn (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr (fun h=>hp (by simp [h]))))

theorem quadratic_prime_or_linear_factors
    (Q:MvPolynomial X F) (hQ:Q≠0) (hHom:Q.IsHomogeneous 2):
    Prime Q∨∃ P R:MvPolynomial X F,P≠0∧R≠0∧P.IsHomogeneous 1∧R.IsHomogeneous 1∧Q=P*R := by
  by_cases hp:Irreducible Q
  · exact Or.inl (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)
  · right
    have hunit:¬IsUnit Q:=by
      intro hu
      have hh:Q.totalDegree=0:=unit_totalDegree_zero hu
      rw [hHom.totalDegree hQ] at hh
      omega
    have hex:∃ P R:MvPolynomial X F,Q=P*R∧¬IsUnit P∧¬IsUnit R:=by
      by_contra hn
      apply hp
      rw [irreducible_iff]
      refine ⟨hunit,?_⟩
      intro P R hEq
      by_contra hnu
      push Not at hnu
      exact hn ⟨P,R,hEq,hnu.1,hnu.2⟩
    obtain ⟨P,R,he,hP,hR⟩:=hex
    have hP0:P≠0:=by intro hz;apply hQ;rw [he,hz,zero_mul]
    have hR0:R≠0:=by intro hz;apply hQ;rw [he,hz,mul_zero]
    have hPos:=homogeneous_nonunit_degree_pos P hP0 hP
    have hPos':=homogeneous_nonunit_degree_pos R hR0 hR
    have hProd:(P*R).IsHomogeneous 2:=he ▸ hHom
    have hDeg:=hProd.totalDegree (mul_ne_zero hP0 hR0)
    rw [totalDegree_mul_of_isDomain hP0 hR0] at hDeg
    have h1:P.totalDegree=1:=by omega
    have h2:R.totalDegree=1:=by omega
    obtain ⟨hP',hR'⟩:=M3Atoms.homogeneous_factors hP0 hR0 hProd
    exact ⟨P,R,hP0,hR0,h1 ▸ hP',h2 ▸ hR',he⟩

theorem linear_homogeneous_eval_functional
    (P:MvPolynomial X F) (hP:P≠0) (hHom:P.IsHomogeneous 1):
    ∃ L:(X→F)→ₗ[F]F,L≠0∧∀x,eval x P=L x := by
  let f:(X→F)→ₗ[F]MvPolynomial X F := {
    toFun c:=∑i:X,c i • MvPolynomial.X i
    map_add' c d:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c d:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum] }
  have hspan:homogeneousSubmodule X F 1≤f.range:=by
    rw [homogeneousSubmodule_one_eq_span_X]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    simp [f,Pi.single_apply,ite_smul]
  obtain ⟨c,hc⟩:=hspan hHom
  let L:(X→F)→ₗ[F]F := {
    toFun x:=dotProduct c x
    map_add' x y:=dotProduct_add _ _ _
    map_smul' a x:=by rw [dotProduct_smul];rfl }
  have hEval(x:X→F):eval x P=L x:=by
    rw [←hc]
    simp [f,L,map_sum,map_smul,smul_eq_mul,dotProduct]
  refine ⟨L,?_,hEval⟩
  intro hz
  apply hP
  apply MvPolynomial.funext
  intro x
  rw [hEval,hz,map_zero]
  rfl

theorem hinv_reducible_quadric_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k)
    (Q:MvPolynomial (Fin 4) F) (hQ:Q≠0) (hHom:Q.IsHomogeneous 2)
    (hQzero:aeval k Q=0) (hPrime:¬Prime Q)
    (hA:∀y:Fin 4→F,y≠0→eval y Q=0→(M y).det=0→(M y).adjugate≠0):False := by
  obtain ⟨P,R,hP,hR,hPH,hRH,hQR⟩:=
    (quadratic_prime_or_linear_factors Q hQ hHom).resolve_left hPrime
  rw [hQR,map_mul] at hQzero
  rcases mul_eq_zero.mp hQzero with hP0|hR0
  · obtain ⟨L,hL,hEval⟩:=linear_homogeneous_eval_functional P hP hPH
    apply hinv_linear_relation_impossible M k hk hbase hK L hL
    · intro x
      rw [←hEval,←eval_comp_substitution,hP0,map_zero]
    · intro y hy hLz hd
      apply hA y hy _ hd
      rw [hQR,map_mul,hEval,hLz,zero_mul]
  · obtain ⟨L,hL,hEval⟩:=linear_homogeneous_eval_functional R hR hRH
    apply hinv_linear_relation_impossible M k hk hbase hK L hL
    · intro x
      rw [←hEval,←eval_comp_substitution,hR0,map_zero]
    · intro y hy hLz hd
      apply hA y hy _ hd
      rw [hQR,map_mul,hEval,hLz,mul_zero]

set_option pp.fullNames true
#print axioms quadratic_prime_or_linear_factors
#print axioms linear_homogeneous_eval_functional
#print axioms hinv_reducible_quadric_impossible
end M3Integration
