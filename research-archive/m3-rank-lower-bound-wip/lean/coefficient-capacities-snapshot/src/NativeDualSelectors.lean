import NativeFourMixed
/-! Literal dual test bases of nine independent held coefficients. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def alphaRestrict (T : MatrixTape K P Q S I) (G : Finset I) :
    Matrix Q P K →ₗ[K] (↥G→K) := betaRestrict T.rotate.rotate G

theorem alphaRestrict_apply (T : MatrixTape K P Q S I) (G : Finset I)
    (A : Matrix Q P K) (i : ↥G) : alphaRestrict T G A i=T.alpha A i := rfl

theorem alphaRestrict_finrank (T : MatrixTape K P Q S I) (G : Finset I) :
    Module.finrank K (alphaRestrict T G).range=Module.finrank K (activeU T G) := by
  exact betaRestrict_finrank T.rotate.rotate G

theorem alphaRestrict_bijective (T : MatrixTape K P Q S I) (G : Finset I)
    (hG : G.card=Fintype.card P*Fintype.card Q)
    (hU : Module.finrank K (activeU T G)=G.card) :
    Function.Bijective (alphaRestrict T G) := by
  have hr := alphaRestrict_finrank T G
  have ht : (alphaRestrict T G).range=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hr,hU]
  have hs := LinearMap.range_eq_top.mp ht
  refine ⟨?_,hs⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe,hG,mul_comm]

noncomputable def alphaDualBasis (T : MatrixTape K P Q S I) (G : Finset I)
    (hG : G.card=Fintype.card P*Fintype.card Q)
    (hU : Module.finrank K (activeU T G)=G.card) :
    Module.Basis (↥G) K (Matrix Q P K) :=
  (Pi.basisFun K (↥G)).map (LinearEquiv.ofBijective _ (alphaRestrict_bijective T G hG hU)).symm

theorem alphaDualBasis_eval [DecidableEq I] (T : MatrixTape K P Q S I) (G : Finset I)
    (hG : G.card=Fintype.card P*Fintype.card Q)
    (hU : Module.finrank K (activeU T G)=G.card)
    (i j : ↥G) : T.alpha (alphaDualBasis T G hG hU i) j=if j=i then 1 else 0 := by
  classical
  rw [← alphaRestrict_apply T G]
  change (alphaRestrict T G) ((LinearEquiv.ofBijective _
    (alphaRestrict_bijective T G hG hU)).symm ((Pi.basisFun K (↥G)) i)) j=_
  let L := LinearEquiv.ofBijective (alphaRestrict T G) (alphaRestrict_bijective T G hG hU)
  have he := L.apply_symm_apply ((Pi.basisFun K (↥G)) i)
  change (alphaRestrict T G) (L.symm ((Pi.basisFun K (↥G)) i))=_ at he
  rw [he]
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem alphaDualBasis_slice
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (G : Finset I)
    (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (hG : G.card=Fintype.card P*Fintype.card Q)
    (hU : Module.finrank K (activeU T G)=G.card)
    (C : Matrix P S K) (hC : C∈E) (i : ↥G) :
    (alphaDualBasis T G hG hU i)*C=T.gamma C i • T.V i := by
  classical
  rw [← h.mul_cycleAC]
  simp_rw [mul_comm (T.gamma C _)]
  have hsum : (∑ j,(T.alpha (alphaDualBasis T G hG hU i) j*T.gamma C j) • T.V j)=
      ∑ j∈G,(T.alpha (alphaDualBasis T G hG hU i) j*T.gamma C j) • T.V j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hnot
    simp [hE C hC j hnot]
  have hsub : (∑ j∈G,(T.alpha (alphaDualBasis T G hG hU i) j*T.gamma C j) • T.V j) =
      ∑ j : ↥G,(T.alpha (alphaDualBasis T G hG hU i) j*T.gamma C j) • T.V j :=
    Finset.sum_subtype G (fun _=>Iff.rfl) (fun j:I=>
      (T.alpha (alphaDualBasis T G hG hU i) j*T.gamma C j) • T.V j)
  rw [hsum,hsub]
  simp_rw [alphaDualBasis_eval T G hG hU]
  simp [ite_mul,ite_smul]

section PhysicalRows
variable {J : Type*}

/-- Every basis of the full physical first-test matrix space separates all
nonzero physical vectors. -/
theorem matrix_basis_separates [Nonempty Q]
    (A : Module.Basis J K (Matrix Q P K)) (v : P→K) (hv : v≠0) :
    ∃ j,(A j).mulVec v≠0 := by
  classical
  by_contra! hz
  have hle : Submodule.span K (Set.range A)≤(rightApply (S:=Q) v).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (hz j)
  rw [A.span_eq] at hle
  have he := top_unique hle
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hv
  let B : Matrix Q P K := Matrix.vecMulVec (fun _=>1) (Pi.single p 1)
  have hB : B∈(rightApply (S:=Q) v).ker := by rw [he]; exact Submodule.mem_top
  have hh := LinearMap.mem_ker.mp hB
  change B.mulVec v=0 at hh
  have hz' := congrFun hh (Classical.choice ‹Nonempty Q›)
  simp [B,Matrix.vecMulVec_mulVec,single_dotProduct,hp] at hz'

/-- A separating family of rank-one physical tests contains three independent
actual row factors, so no arbitrary nonliteral basis is introduced. -/
theorem rankOne_selector_physical_rows
    (hp : Fintype.card P=3) (A : J→Matrix Q P K)
    (q : J→Q→K) (p : J→P→K)
    (hA : ∀ j,A j=Matrix.vecMulVec (q j) (p j))
    (hSep : ∀ v:P→K,v≠0→∃ j,(A j).mulVec v≠0) :
    ∃ j : Fin 3→J,LinearIndependent K (fun k=>p (j k)) ∧
      Submodule.span K (Set.range fun k=>p (j k))=⊤ := by
  classical
  let H := Submodule.span K (Set.range p)
  have htop : H=⊤ := by
    by_contra hn
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show H≤⊤ from le_top) hn)
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,hp] at hlt
    have hd := laneAnnihilator_finrank H
    rw [hp] at hd
    have hne : laneAnnihilator H≠⊥ := by intro he; rw [he,finrank_bot] at hd; omega
    obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨j,hj⟩ := hSep v hv0
    have hdot : dotProduct v (p j)=0 :=
      (Submodule.mem_dualAnnihilator (dotLin v)).mp hv _ (Submodule.subset_span ⟨j,rfl⟩)
    apply hj
    rw [hA,Matrix.vecMulVec_mulVec,dotProduct_comm (p j),hdot]
    simp
  have hd : Module.finrank K (Submodule.span K (Set.range p))=3 := by
    change Module.finrank K H=3
    rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,hp]
  obtain ⟨v,hv,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range p)
  let e : Fin 3 ≃ Fin (Module.finrank K (Submodule.span K (Set.range p))) := finCongr hd.symm
  have hv' (k : Fin 3) : v (e k)∈Set.range p := hv (e k)
  choose j hj using hv'
  have heq : (fun k=>p (j k))=v ∘ e := funext hj
  refine ⟨j,?_,?_⟩
  · rw [heq]
    exact hli.comp _ e.injective
  · rw [heq,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
    exact hspan.trans htop

end PhysicalRows

#print axioms alphaRestrict_bijective
#print axioms alphaDualBasis_eval
#print axioms alphaDualBasis_slice
#print axioms matrix_basis_separates
#print axioms rankOne_selector_physical_rows
end M3Native
