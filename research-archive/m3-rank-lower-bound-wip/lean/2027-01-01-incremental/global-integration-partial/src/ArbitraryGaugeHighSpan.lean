import ArbitraryReferenceProjectiveDegree

/-! A genuinely high literal U (not an outer product) has a
primitive degree-one evaluation vector. The relative projective
gauge of degree at most one then gives a constant scalar and
puts U in the span of the three literal gauge-column matrices,
for arbitrary fixed reference vectors. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem symbolicMatrixEvalPoly_coeff (U:MatThree K) (r c:Fin 3):
    (symbolicMatrixEvalPoly U r).coeff (Finsupp.single c 1)=U r c := by
  rw [symbolicMatrixEvalPoly,MvPolynomial.coeff_sum]
  apply Eq.trans (Finset.sum_eq_single c _ _) (by simp)
  · intro j hj hne
    simp [MvPolynomial.coeff_X,Finsupp.single_eq_single_iff,Ne.symm hne]
  · simp

theorem symbolicMatrixEvalPoly_homogeneous (U:MatThree K) (r:Fin 3):
    (symbolicMatrixEvalPoly U r).IsHomogeneous 1 := by
  unfold symbolicMatrixEvalPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem symbolic_literal_high_primitive (U:MatThree K)
    (hHigh:∀ a b:Fin 3→K,U≠Matrix.vecMulVec a b):
    (fun r=>symbolicMatrixEvalPoly U r)≠0∧PrimitiveVector (fun r=>symbolicMatrixEvalPoly U r) := by
  have hU:U≠0:=by intro hz;apply hHigh 0 0;rw [hz,Matrix.zero_vecMulVec]
  have hf:(fun r=>symbolicMatrixEvalPoly U r)≠0:=by
    intro hz
    apply hU
    ext r c
    have hh:=symbolicMatrixEvalPoly_coeff U r c
    rw [show symbolicMatrixEvalPoly U r=0 from congrFun hz r,MvPolynomial.coeff_zero] at hh
    exact hh.symm
  refine ⟨hf,?_⟩
  intro g hdiv
  have hg:g≠0:=by
    intro hz
    apply hf
    funext j
    have hh:=hdiv j
    rw [hz,zero_dvd_iff] at hh
    exact hh
  by_contra hn
  have hd:0<g.totalDegree:=by
    by_contra hd0
    have hh:g.totalDegree=0:=by omega
    obtain ⟨c,hc⟩:∃c:K,g=MvPolynomial.C c:=⟨g.coeff 0,(MvPolynomial.totalDegree_eq_zero_iff_eq_C (p:=g)).mp hh⟩
    have hc0:c≠0:=by intro hz;exact hg (by rw [hc,hz,map_zero])
    exact hn (hc.symm ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  choose q hq using hdiv
  have hqdeg(i:Fin 3):(q i).totalDegree=0:=by
    by_cases hz:q i=0
    · simp [hz]
    · have hh:=(symbolicMatrixEvalPoly_homogeneous U i).totalDegree_le
      have he:symbolicMatrixEvalPoly U i=g*q i:=hq i
      rw [he,totalDegree_mul_of_isDomain hg hz] at hh
      omega
  let a:Fin 3→K:=fun i=>(q i).coeff 0
  let b:Fin 3→K:=fun j=>g.coeff (Finsupp.single j 1)
  have hqa(i:Fin 3):q i=MvPolynomial.C (a i):=(MvPolynomial.totalDegree_eq_zero_iff_eq_C (p:=q i)).mp (hqdeg i)
  apply hHigh a b
  ext i j
  have hh:=congrArg (fun p:MvPolynomial (Fin 3) K=>p.coeff (Finsupp.single j 1)) (hq i)
  rw [symbolicMatrixEvalPoly_coeff,hqa,mul_comm,MvPolynomial.coeff_C_mul] at hh
  exact hh

def arbitraryGaugeLiteralColumn (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)) (j:Fin 3):MatThree K:=
  fun r c=>(P r j).coeff (Finsupp.single c 1)

theorem arbitrary_reference_high_literal_span
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)) (d:Nat)
    (hP:∀i j,(P i j).IsHomogeneous d) (hd:d≤1) (hDet:P.det≠0)
    (U:MatThree K) (hHigh:∀a b:Fin 3→K,U≠Matrix.vecMulVec a b)
    (v:Fin 3→K) (hv:v≠0)
    (hcross:∀r s,symbolicMatrixEvalPoly U r*(P.mulVec (fun j=>MvPolynomial.C (v j))) s=
      (P.mulVec (fun j=>MvPolynomial.C (v j))) r*symbolicMatrixEvalPoly U s):
    U∈Submodule.span K (Set.range (arbitraryGaugeLiteralColumn P)) := by
  let f:Fin 3→MvPolynomial (Fin 3) K:=symbolicMatrixEvalPoly U
  let g:=P.mulVec (fun j=>MvPolynomial.C (v j))
  have hgn:g≠0:=arbitrary_reference_vector_nonzero P hDet v hv
  obtain ⟨hf,hprim⟩:=symbolic_literal_high_primitive U hHigh
  obtain ⟨q,hq⟩:=primitiveVector_proportional f g hf hprim (fun r s=>by rw [hcross,mul_comm])
  have hq0:q≠0:=by intro hz;apply hgn;funext r;simp [hq r,hz]
  obtain ⟨r,hr⟩:∃r,f r≠0:=by by_contra hn;push Not at hn;exact hf (funext hn)
  have hg (r:Fin 3):(g r).IsHomogeneous d:=by
    change (∑j:Fin 3,P r j*MvPolynomial.C (v j)).IsHomogeneous d
    apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    simpa using (hP r j).mul (MvPolynomial.isHomogeneous_C _ _)
  have hfr:(f r).totalDegree=1:=(symbolicMatrixEvalPoly_homogeneous U r).totalDegree hr
  have hgr:=(hg r).totalDegree_le
  rw [hq,totalDegree_mul_of_isDomain hq0 hr,hfr] at hgr
  have hqdeg:q.totalDegree=0:=by omega
  let c:=q.coeff 0
  have hc:q=MvPolynomial.C c:=(MvPolynomial.totalDegree_eq_zero_iff_eq_C (p:=q)).mp hqdeg
  have hc0:c≠0:=by intro hz;exact hq0 (by rw [hc,hz,map_zero])
  have hmat:∑j:Fin 3,v j • arbitraryGaugeLiteralColumn P j=c • U:=by
    ext i j
    have hh:=congrArg (fun p:MvPolynomial (Fin 3) K=>p.coeff (Finsupp.single j 1)) (hq i)
    change (∑k:Fin 3,P i k*MvPolynomial.C (v k)).coeff (Finsupp.single j 1)=_
      at hh
    rw [hc,MvPolynomial.coeff_C_mul] at hh
    simp only [f,symbolicMatrixEvalPoly_coeff] at hh
    simp_rw [mul_comm (P i _),MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul] at hh
    simpa [arbitraryGaugeLiteralColumn,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh
  let S:=Submodule.span K (Set.range (arbitraryGaugeLiteralColumn P))
  have hmem:c • U∈S:=by
    rw [←hmat]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  exact (S.smul_mem_iff hc0).mp hmem

set_option pp.fullNames true
#print axioms symbolicMatrixEvalPoly_coeff
#print axioms symbolicMatrixEvalPoly_homogeneous
#print axioms symbolic_literal_high_primitive
#print axioms arbitrary_reference_high_literal_span
end M3Integration
