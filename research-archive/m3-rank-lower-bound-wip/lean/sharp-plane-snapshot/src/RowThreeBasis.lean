import PlaneRowTwo

/-! Row-aggregate-three equality: the nine literal V coefficients are a
basis. Choosing three independent physical columns of their dual basis
already forces a coordinate decomposition of the native test space. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem inside_beta_bijective {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h9:G.card=9) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hrow:Module.finrank K (rowAggregate E)=3) :
    Function.Bijective (betaRestrict T G) := by
  have hmass := row_mass_to_V hT G E hE
  rw [hq,hrow,←betaRestrict_finrank] at hmass
  have htop : (betaRestrict T G).range=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,h9]
    exact hmass
  have hsurj := LinearMap.range_eq_top.mp htop
  have hd : Module.finrank K (Matrix S Q K)=Module.finrank K ({i // i∈G}→K) := by
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,hq,hs,h9]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsurj,hsurj⟩

noncomputable def insideDual (T:MatrixTape K P Q S I) (G:Finset I)
    (h:Function.Bijective (betaRestrict T G)) (i:{i // i∈G}) : Matrix S Q K :=
  (LinearEquiv.ofBijective (betaRestrict T G) h).symm (Pi.single i 1)

theorem insideDual_coeff (T:MatrixTape K P Q S I) (G:Finset I)
    (h:Function.Bijective (betaRestrict T G)) (i j:{i // i∈G}) :
    T.beta (insideDual T G h i) j.val=(Pi.single i (1:K):{i // i∈G}→K) j :=
  congrFun ((LinearEquiv.ofBijective (betaRestrict T G) h).apply_symm_apply (Pi.single i 1)) j

theorem insideDual_expansion (T:MatrixTape K P Q S I) (G:Finset I)
    (h:Function.Bijective (betaRestrict T G)) (B:Matrix S Q K) :
    (∑ i:{i // i∈G}, T.beta B i.val • insideDual T G h i)=B := by
  classical
  apply h.1
  rw [map_sum]
  simp_rw [map_smul]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i:{i // i∈G},T.beta B i.val*T.beta (insideDual T G h i) j.val)=T.beta B j.val
  simp_rw [insideDual_coeff]
  simp [Pi.single_apply,mul_ite]

theorem insideDual_native (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h:Function.Bijective (betaRestrict T G))
    (i:{i // i∈G}) (C:Matrix P S K) (hC:C∈E) :
    C*insideDual T G h i=T.gamma C i.val • T.U i.val := by
  classical
  rw [←hT.mul_cycleCB]
  have he : (∑ j∈G,(T.beta (insideDual T G h i) j*T.gamma C j) • T.U j)=
      ∑ j,(T.beta (insideDual T G h i) j*T.gamma C j) • T.U j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hjG
    rw [hE C hC j hjG,mul_zero,zero_smul]
  rw [←he]
  have hf : (∑ j∈G,(T.beta (insideDual T G h i) j*T.gamma C j) • T.U j)=
      ∑ j:{j // j∈G},(T.beta (insideDual T G h i) j.val*T.gamma C j.val) • T.U j.val :=
    Finset.sum_subtype G (fun _=>Iff.rfl) (fun j:I=>(T.beta (insideDual T G h i) j*T.gamma C j) • T.U j)
  rw [hf]
  simp_rw [insideDual_coeff,Pi.single_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul]
  simp

noncomputable def insideColumn (T:MatrixTape K P Q S I) (G:Finset I)
    (h:Function.Bijective (betaRestrict T G)) (z:{i // i∈G}×Q) : S→K :=
  fun s=>insideDual T G h z.1 s z.2

theorem insideColumns_span_top [Nonempty Q]
    (T:MatrixTape K P Q S I) (G:Finset I) (h:Function.Bijective (betaRestrict T G)) :
    Submodule.span K (Set.range (insideColumn T G h))=⊤ := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro v
  let q:Q:=Classical.choice inferInstance
  let B:Matrix S Q K:=outerRightLin (Pi.single q 1) v
  have he := insideDual_expansion T G h B
  have hh : (∑ i:{i // i∈G},T.beta B i.val • insideColumn T G h (i,q))=v := by
    funext s
    have he' := congrFun (congrFun he s) q
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he'
    change (∑ i:{i // i∈G},T.beta B i.val*insideDual T G h i s q) =
      v s*(Pi.single q (1:K):Q→K) q at he'
    simpa [insideColumn,Pi.smul_apply,smul_eq_mul,Pi.single_apply] using he'
  rw [←hh]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,q),rfl⟩))

/-- Three basis directions of S are literal columns of the dual V basis.
For each chosen column, the evaluation of E has a single physical column
line. -/
theorem exists_evaluation_basis [Nonempty Q]
    (T:MatrixTape K P Q S I) (hT:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h:Function.Bijective (betaRestrict T G))
    (hs:Fintype.card S=3) (hrow:Module.finrank K (rowAggregate E)=3) :
    ∃ ts:Basis (Fin 3) K (S→K), ∃ axis:Fin 3→P→K, (∀ j,axis j≠0) ∧
      ∀ j C, C∈E→C.mulVec (ts j)∈K∙axis j := by
  classical
  let J0 := {i // i∈G}×Q
  let t0 : J0→S→K := insideColumn T G h
  obtain ⟨J,hJ,hli,hcard⟩ := finset_span_basis (K:=K) (Finset.univ:Finset J0) t0
  have hfull : Submodule.span K (Set.range fun i:{i // i∈(Finset.univ:Finset J0)}=>t0 i.val)=⊤ := by
    rw [←insideColumns_span_top T G h]
    congr 1
    ext v
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,rfl⟩
    · rintro ⟨z,rfl⟩; exact ⟨⟨z,Finset.mem_univ z⟩,rfl⟩
  rw [hfull,finrank_top,Module.finrank_fintype_fun_eq_card,hs] at hcard
  have hspan : Submodule.span K (Set.range fun j:{j // j∈J}=>t0 j.val)=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,hs,
      finrank_span_eq_card hli,Fintype.card_coe,hcard]
  let B0 := Basis.mk hli (by rw [hspan])
  have hjcard : Fintype.card {j // j∈J}=3 := by rw [Fintype.card_coe,hcard]
  let e : {j // j∈J}≃Fin 3 := Fintype.equivFinOfCardEq hjcard
  let ts := B0.reindex e
  let z : Fin 3→J0 := fun j=>(e.symm j).val
  have hts : ∀ j,ts j=t0 (z j) := by
    intro j
    simp [ts,B0,z]
  let axis : Fin 3→P→K := fun j p=>T.U (z j).1.val p (z j).2
  have hline (j:Fin 3) (C:Matrix P S K) (hC:C∈E) :
      C.mulVec (ts j)=T.gamma C (z j).1.val • axis j := by
    rw [hts]
    funext p
    have hh := congrFun (congrFun (insideDual_native T hT G E hE h (z j).1 C hC) p) (z j).2
    exact hh
  have hRtop:rowAggregate E=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,hs,hrow]
  have hA (j:Fin 3):axis j≠0 := by
    intro he
    have hall (C:Matrix P S K) (hC:C∈E):C.mulVec (ts j)=0 := by rw [hline j C hC,he,smul_zero]
    have hRle : rowAggregate E≤(dotLin (ts j)).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨C',⟨C,hC,rfl⟩,p,rfl⟩
      apply LinearMap.mem_ker.mpr
      change dotProduct (ts j) (fun s=>C p s)=0
      rw [dotProduct_comm]
      exact congrFun (hall C hC) p
    rw [hRtop] at hRle
    have heq: (dotLin (ts j)).ker=⊤ := top_le_iff.mp hRle
    exact dotLin_ne_zero_of_ne_zero _ (ts.ne_zero j) (LinearMap.ker_eq_top.mp heq)
  exact ⟨ts,axis,hA,fun j C hC=>Submodule.mem_span_singleton.mpr ⟨_,(hline j C hC).symm⟩⟩

#print axioms inside_beta_bijective
#print axioms insideDual_coeff
#print axioms insideDual_expansion
#print axioms insideDual_native
#print axioms insideColumns_span_top
#print axioms exists_evaluation_basis
end M3SharpPlane
