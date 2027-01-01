import H5FiniteRootPhysical

/-! Three finite, distinct exceptional nodes carrying the same
nonzero physical row give all of that row's native pointbank.
The source-closure native normal guard rules this out. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem affine_quad_three_det (z:Fin 3→F) (hz:Function.Injective z):
    (Matrix.of fun p j:Fin 3=>affineQuad (z j) p).det≠0 := by
  let M:MatThree F:=Matrix.of fun p j=>affineQuad (z j) p
  have he:M.det=(z 1-z 0)*(z 2-z 0)*(z 2-z 1):=by
    rw [Matrix.det_fin_three]
    simp [M,affineQuad]
    ring
  change M.det≠0
  rw [he]
  have h10:z 1-z 0≠0:=sub_ne_zero.mpr (fun h=>(by decide:(1:Fin 3)≠0) (hz h))
  have h20:z 2-z 0≠0:=sub_ne_zero.mpr (fun h=>(by decide:(2:Fin 3)≠0) (hz h))
  have h21:z 2-z 1≠0:=sub_ne_zero.mpr (fun h=>(by decide:(2:Fin 3)≠1) (hz h))
  exact mul_ne_zero (mul_ne_zero h10 h20) h21

theorem three_affine_quad_gauged_span (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (z:Fin 3→F)
    (hz:Function.Injective z):
    Submodule.span F (Set.range fun j=>A (affineQuad (z j)))=⊤ := by
  let M:MatThree F:=Matrix.of fun p j=>affineQuad (z j) p
  have hD:M.det≠0:=affine_quad_three_det z hz
  have hr:M.rank=3:=by rw [Matrix.rank_of_det_ne_zero hD,Fintype.card_fin]
  have hSpan:Submodule.span F (Set.range M.col)=⊤:=Submodule.eq_top_of_finrank_eq (by
    rw [Matrix.finrank_span_range_col,hr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
  have he:Submodule.span F (Set.range fun j=>A (affineQuad (z j)))=(Submodule.span F (Set.range M.col)).map A.toLinearMap:=by
    rw [Submodule.map_span,←Set.range_comp];rfl
  rw [he,hSpan,Submodule.map_top,LinearMap.range_eq_top.mpr A.surjective]

variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_root_rowbank_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T)
    (r:Fin 3→SourceField K) (hr:r≠0)
    (hfull:∀a:Fin 3→SourceField K,Matrix.vecMulVec a r∈Submodule.span (SourceField K) (Set.range S.C)):False := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  let E:=mappedHinvTestBank S
  let r':Fin 3→L:=fun j=>e (r j)
  have hr':r'≠0:=by
    intro hz
    exact hr (funext fun j=>e.injective (by simpa [r'] using congrFun hz j))
  have hMapped(A:MatThree (SourceField K))(hA:A∈Submodule.span (SourceField K) (Set.range S.C)):A.map e∈E:=by
    refine Submodule.span_induction (motive:=fun M _=>M.map e∈E) ?_ ?_ ?_ ?_ hA
    · rintro B ⟨j,rfl⟩
      exact Submodule.subset_span ⟨j,rfl⟩
    · rw [Matrix.map_zero _ (map_zero _)];exact Submodule.zero_mem _
    · intro A B hA hB hA' hB'
      rw [Matrix.map_add _ (map_add e)]
      exact Submodule.add_mem _ hA' hB'
    · intro c A hA hA'
      have he:(c • A).map e=e c • A.map e:=by ext p q;simp [Matrix.smul_apply,smul_eq_mul,map_mul]
      rw [he]
      exact Submodule.smul_mem _ _ hA'
  have hSingle(j:Fin 3):Matrix.vecMulVec (Pi.single j (1:L)) r'∈E:=by
    have hh:=hMapped _ (hfull (Pi.single j 1))
    have he:(Matrix.vecMulVec (Pi.single j (1:SourceField K)) r).map e=
      Matrix.vecMulVec (Pi.single j (1:L)) r':=by
      ext p q
      by_cases hp:p=j <;> simp [Matrix.vecMulVec_apply,r',Pi.single_apply,hp]
    rwa [he] at hh
  have hFull(a:Fin 3→L):Matrix.vecMulVec a r'∈E:=by
    have he:Matrix.vecMulVec a r'=∑j:Fin 3,a j • Matrix.vecMulVec (Pi.single j (1:L)) r':=by
      ext p q
      simp [Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (hSingle j))
  exact native_subspace_no_full_rowbank (extendedSymbolicTape T) ((symbolicTape_exact hm.1).map e) hi
    (extendedSymbolicSource K) (extendedSymbolicSource_nonzero K) E (mapped_hinv_test_bank_mem S)
    (mapped_hinv_test_bank_dim S) (fun u hu B hz=>symbolic_support_zeroFree_extension hm hi hAtoms e u B hu hz)
    r' hr' hFull

theorem h5_at_most_two_equal_root_rows
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (N:H5LeftNullData S.r) (r:Fin 3→SourceField K) (hr:r≠0):
    (Finset.univ.filter (fun j:Fin S.n=>
      (quinticPoly N.b).eval (S.t j)=0∧h5FiniteRootRow N (S.t j)∈SourceField K∙r)).card≤2 := by
  let F:=SourceField K
  let E:=Submodule.span F (Set.range S.C)
  let J:=Finset.univ.filter (fun j:Fin S.n=>
      (quinticPoly N.b).eval (S.t j)=0∧h5FiniteRootRow N (S.t j)∈F∙r)
  by_contra hn
  change ¬ J.card≤2 at hn
  have h3:3≤Fintype.card J:=by rw [Fintype.card_coe];omega
  let j:Fin 3→J:=fun k=>(Fintype.equivFin J).symm (Fin.castLE h3 k)
  have hj:Function.Injective j:=(Fintype.equivFin J).symm.injective.comp (Fin.castLE_injective h3)
  let z:Fin 3→F:=fun k=>S.t (j k).val
  have hz:Function.Injective z:=S.ht.comp (Subtype.val_injective.comp hj)
  have hMem(k:Fin 3):Matrix.vecMulVec (S.A (affineQuad (z k))) r∈E:=by
    have hJ:(quinticPoly N.b).eval (z k)=0∧h5FiniteRootRow N (z k)∈F∙r:=by
      have hh:=(Finset.mem_filter.mp (j k).property).2
      exact hh
    have hu:=h5_finite_root_bank_mem S N (z k) hJ.1
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hJ.2
    have hc0:c≠0:=by intro he;exact hu.2 (by rw [←hc,he,zero_smul])
    have he:Matrix.vecMulVec (S.A (affineQuad (z k))) (h5FiniteRootRow N (z k))=
      c • Matrix.vecMulVec (S.A (affineQuad (z k))) r:=by rw [←hc,Matrix.vecMulVec_smul]
    have hm:=hu.1
    rw [he] at hm
    exact (E.smul_mem_iff hc0).mp hm
  have hle:(Submodule.span F (Set.range fun j=>S.A (affineQuad (z j)))).map (commonRightLin r)≤E:=by
    rw [Submodule.map_span,←Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hMem k
  rw [three_affine_quad_gauged_span S.A z hz,Submodule.map_top] at hle
  exact symbolic_root_rowbank_impossible hm hi hAtoms S r hr (fun a=>hle ⟨a,rfl⟩)

set_option pp.fullNames true
#print axioms affine_quad_three_det
#print axioms three_affine_quad_gauged_span
#print axioms symbolic_root_rowbank_impossible
#print axioms h5_at_most_two_equal_root_rows
end M3Integration
