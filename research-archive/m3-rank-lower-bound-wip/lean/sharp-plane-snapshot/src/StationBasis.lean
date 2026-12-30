import RowThreeBasis

/-! Coordinate rank-one tests in the full row-aggregate equality. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

noncomputable def basisRow (ts:Basis (Fin 3) K (S→K)) (j:Fin 3) : S→K :=
  dualAxis (LinearMap.id : (S→K)→ₗ[K] (S→K)) (ts.coord j)

theorem basisRow_dot (ts:Basis (Fin 3) K (S→K)) (j k:Fin 3) :
    dotProduct (basisRow ts j) (ts k)=if j=k then 1 else 0 := by
  classical
  rw [basisRow,dualAxis_dot,LinearMap.id_apply,Basis.coord_apply,Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

theorem basisRow_ne_zero (ts:Basis (Fin 3) K (S→K)) (j:Fin 3) : basisRow ts j≠0 := by
  intro he
  have hh:=basisRow_dot ts j j
  rw [he,zero_dotProduct,if_pos rfl] at hh
  exact zero_ne_one hh

theorem basisRow_independent_pair (ts:Basis (Fin 3) K (S→K)) (j k:Fin 3) (hjk:j≠k) :
    LinearIndependent K (![basisRow ts j,basisRow ts k]:Fin 2→S→K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0:=congrArg (fun v:S→K=>dotProduct v (ts j)) hc
  have h1:=congrArg (fun v:S→K=>dotProduct v (ts k)) hc
  simp [add_dotProduct,smul_dotProduct,basisRow_dot,hjk,Ne.symm hjk] at h0 h1
  intro i
  fin_cases i <;> assumption

theorem vecMulVec_mulVec_row (a:P→K) (r t:S→K) :
    (Matrix.vecMulVec a r).mulVec t=dotProduct r t • a := by
  funext p
  change ∑ s,a p*r s*t s = dotProduct r t*a p
  simp_rw [mul_assoc,←Finset.mul_sum]
  change a p*dotProduct r t=dotProduct r t*a p
  ring

theorem eval_basis_testSpace_outers
    (E:Submodule K (Matrix P S K)) (hE:Module.finrank K E=3)
    (ts:Basis (Fin 3) K (S→K)) (axis:Fin 3→P→K)
    (hA:∀ j,axis j≠0)
    (hline:∀ j C,C∈E→C.mulVec (ts j)∈K∙axis j) :
    ∀ j,Matrix.vecMulVec (axis j) (basisRow ts j)∈E := by
  classical
  let L (j:Fin 3):Submodule K (P→K):=K∙axis j
  let f:E→ₗ[K] (∀ j:Fin 3,L j) :=
    { toFun:=fun C j=>⟨C.val.mulVec (ts j),hline j C.val C.property⟩
      map_add':=by intro C D; funext j; apply Subtype.ext; simp [Matrix.add_mulVec]
      map_smul':=by intro c C; funext j; apply Subtype.ext; simp [Matrix.smul_mulVec] }
  have hi : Function.Injective f := by
    intro C D he
    apply Subtype.ext
    apply Matrix.mulVecLin_injective
    apply ts.ext
    intro j
    exact congrArg Subtype.val (congrFun he j)
  have hdim : Module.finrank K E=Module.finrank K (∀ j:Fin 3,L j) := by
    rw [hE,Module.finrank_pi_fintype]
    simp [L,finrank_span_singleton (hA _)]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  intro j
  let w : ∀ k:Fin 3,L k := fun k=>if h:k=j then ⟨axis k,Submodule.mem_span_singleton_self _⟩ else 0
  obtain ⟨C,hC⟩:=hs w
  have he : C.val=Matrix.vecMulVec (axis j) (basisRow ts j) := by
    apply Matrix.mulVecLin_injective
    apply ts.ext
    intro k
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,vecMulVec_mulVec_row,basisRow_dot]
    have hh := congrArg Subtype.val (congrFun hC k)
    change C.val.mulVec (ts k)=(w k).val at hh
    by_cases hk:k=j
    · subst k
      simpa [w] using hh
    · simpa [w,hk,Ne.symm hk] using hh
  exact he ▸ C.property

theorem outer_test_colAggregate (a:P→K) (r:S→K) (hr:r≠0) :
    colAggregate (K∙Matrix.vecMulVec a r)=K∙a := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨C,hC,s,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hC
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c*r s,?_⟩
    funext p
    simp [Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · apply Submodule.span_le.mpr
    intro v hv
    have hv' : v=a := Set.mem_singleton_iff.mp hv
    subst v
    obtain ⟨s,hs⟩:=M3Pointcap.exists_nonzero_coord hr
    have h : (fun p=>Matrix.vecMulVec a r p s)∈colAggregate (K∙Matrix.vecMulVec a r) :=
      Submodule.subset_span ⟨_,Submodule.mem_span_singleton_self _,s,rfl⟩
    have h' := (colAggregate (K∙Matrix.vecMulVec a r)).smul_mem (r s)⁻¹ h
    have he : (r s)⁻¹ • (fun p=>Matrix.vecMulVec a r p s)=a := by
      funext p
      simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [he] at h'
    exact h' 

theorem outer_test_rowAggregate_contains (a:P→K) (r:S→K) (ha:a≠0)
    (E:Submodule K (Matrix P S K)) (hC:Matrix.vecMulVec a r∈E) :
    r∈rowAggregate E := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  have hm : (fun s=>Matrix.vecMulVec a r p s)∈rowAggregate E := by
    apply Submodule.subset_span
    exact ⟨(Matrix.vecMulVec a r).transpose,⟨_,hC,rfl⟩,p,rfl⟩
  have hh := (rowAggregate E).smul_mem (a p)⁻¹ hm
  convert hh using 1
  funext s
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,←mul_assoc,hp]

theorem activeSlice_supported_span (T:MatrixTape K P Q S I) (C:Matrix P S K) :
    supported T (activeSlice T C) (K∙C) := by
  intro C' hC' i hi
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hC'
  have hz : T.gamma C i=0 := by
    classical
    by_contra he
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)
  change T.gammaLin (c • C) i=0
  rw [map_smul,Pi.smul_apply]
  change c • T.gamma C i=0
  rw [hz,smul_zero]

theorem local_three_inside_U_nonzero
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (hE:Module.finrank K E=3)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (G:Finset I) (hG:supported T G E) (h9:G.card=9) :
    ∀ i∈G,T.U i≠0 := by
  classical
  intro i hi hui
  let T' : MatrixTape K P Q S I := ⟨T.U,T.V,fun j=>if j=i then 0 else T.W j⟩
  have hlocal : localAC T' E := by
    intro C hC A
    rw [←hT.mul_cycleAC A C]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji:j=i
    · subst j
      have he:T.alpha A i=0 := by simp [MatrixTape.alpha,MatrixTape.rotate,MatrixTape.gamma,hui]
      simp [T',MatrixTape.gamma,he]
    · have he:T'.gamma C j=T.gamma C j := by simp [MatrixTape.gamma,T',hji]
      rw [he]
      rfl
  have hsup : supported T' (G.erase i) E := by
    intro C hC j hj
    by_cases he:j=i
    · subst j
      simp [MatrixTape.gamma,T']
    · have hnot:j∉G := fun hjG=>hj (Finset.mem_erase.mpr ⟨he,hjG⟩)
      simpa [MatrixTape.gamma,T',he] using hG C hC j hnot
  have hh:=local_native_three T' E hlocal hp hq hs hE (G.erase i) hsup
  rw [Finset.card_erase_of_mem hi,h9] at hh
  omega

#print axioms basisRow_dot
#print axioms basisRow_independent_pair
#print axioms eval_basis_testSpace_outers
#print axioms outer_test_colAggregate
#print axioms outer_test_rowAggregate_contains
#print axioms activeSlice_supported_span
#print axioms local_three_inside_U_nonzero
end M3SharpPlane
