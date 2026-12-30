import RestrictedCodeBudget
/-! Remove normal ambiguity by a family of rank-one dual complements. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I J : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype J] [DecidableEq J]

structure NormalComplement (N : Submodule K (Matrix Q S K)) where
  basis : Module.Basis J K N
  a : J→S→K
  s : J→Q→K
  dual : ∀ j k,tracePairLin (Matrix.vecMulVec (a j) (s j)) (basis k).val =
    if j=k then 1 else 0

def NormalComplement.test {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N) (j : J) :
    Matrix S Q K := Matrix.vecMulVec (D.a j) (D.s j)

noncomputable def NormalComplement.project {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N) :
    Matrix Q S K→ₗ[K] Matrix Q S K where
  toFun V := V-∑ j,tracePairLin (D.test j) V • (D.basis j).val
  map_add' V W := by
    simp_rw [map_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c V := by
    simp_rw [map_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum,smul_sub,RingHom.id_apply]

theorem NormalComplement.coeff_eq_repr {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N)
    (V : N) (j : J) : tracePairLin (D.test j) V.val = D.basis.repr V j := by
  have he := congrArg (fun x:N=>tracePairLin (D.test j) x.val) (D.basis.sum_repr V)
  change tracePairLin (D.test j) ((∑ k,D.basis.repr V k • D.basis k : N).val) =
    tracePairLin (D.test j) V.val at he
  have hv : ((∑ k,D.basis.repr V k • D.basis k : N).val) =
      ∑ k,D.basis.repr V k • (D.basis k).val := by
    exact map_sum N.subtype _ _
  rw [hv,map_sum] at he
  simp_rw [map_smul,smul_eq_mul,show ∀ k,tracePairLin (D.test j) (D.basis k).val =
    (if j=k then 1 else 0) from D.dual j] at he
  simpa [mul_ite,eq_comm] using he.symm

theorem NormalComplement.project_zero {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N)
    (V : Matrix Q S K) (hV : V∈N) : D.project V=0 := by
  change V-(∑ j,tracePairLin (D.test j) V • (D.basis j).val)=0
  simp_rw [D.coeff_eq_repr ⟨V,hV⟩]
  have he := congrArg (fun x:N=>x.val) (D.basis.sum_repr ⟨V,hV⟩)
  change ((∑ k,D.basis.repr ⟨V,hV⟩ k • D.basis k : N).val)=V at he
  have hv : ((∑ k,D.basis.repr ⟨V,hV⟩ k • D.basis k : N).val) =
      ∑ k,D.basis.repr ⟨V,hV⟩ k • (D.basis k).val := by
    exact map_sum N.subtype _ _
  rw [hv] at he
  exact sub_eq_zero.mpr he.symm

theorem NormalComplement.trace_project {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=J) N)
    (B : Matrix S Q K) (hB : B∈normalTests N) (V : Matrix Q S K) :
    tracePairLin B (D.project V)=tracePairLin B V := by
  change tracePairLin B (V-∑ j,tracePairLin (D.test j) V • (D.basis j).val)=_
  rw [map_sub,map_sum]
  have hz : ∀ j,tracePairLin B (D.basis j).val=0 :=
    fun j=>(mem_normalTests N B).mp hB _ (D.basis j).property
  simp [map_smul,hz]

noncomputable def MatrixTape.liftNormal {N : Submodule K (Matrix Q S K)}
    (T : MatrixTape K P Q S I) (D : NormalComplement (J:=J) N) : MatrixTape K P Q S I :=
  ⟨T.U,fun i=>D.project (T.V i),T.W⟩

theorem MatrixTape.liftNormal_alpha {N : Submodule K (Matrix Q S K)} (T : MatrixTape K P Q S I)
    (D : NormalComplement (J:=J) N) (A : Matrix Q P K) : (T.liftNormal D).alpha A=T.alpha A := rfl
theorem MatrixTape.liftNormal_gamma {N : Submodule K (Matrix Q S K)} (T : MatrixTape K P Q S I)
    (D : NormalComplement (J:=J) N) (C : Matrix P S K) : (T.liftNormal D).gamma C=T.gamma C := rfl
theorem MatrixTape.liftNormal_beta {N : Submodule K (Matrix Q S K)} (T : MatrixTape K P Q S I)
    (D : NormalComplement (J:=J) N) (B : Matrix S Q K) (hB : B∈normalTests N) :
    (T.liftNormal D).beta B=T.beta B := by
  funext i
  exact D.trace_project B hB (T.V i)

theorem MatrixTape.RestrictedExact.liftNormal {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (D : NormalComplement (J:=J) N) : (T.liftNormal D).RestrictedExact (normalTests N) := by
  constructor
  · intro A B hB
    rw [MatrixTape.liftNormal_alpha,MatrixTape.liftNormal_beta _ _ _ hB]
    exact h.1 A B hB
  · intro C B hB
    rw [MatrixTape.liftNormal_gamma,MatrixTape.liftNormal_beta _ _ _ hB]
    exact h.2 C B hB

theorem MatrixTape.RestrictedExact.liftNormal_cycleAC
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (D : NormalComplement (J:=J) N)
    (A : Matrix Q P K) (C : Matrix P S K) :
    (∑ i,((T.liftNormal D).gamma C i*(T.liftNormal D).alpha A i) • (T.liftNormal D).V i)=
      D.project (A*C) := by
  have he := D.project_zero _ (h.cycle_defect A C)
  rw [map_sub,map_sum] at he
  simp_rw [map_smul] at he
  exact (sub_eq_zero.mp he).symm

theorem NormalComplement.trace_outer {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=J) N) (j:J) (theta:Q→K) (r:S→K) :
    tracePairLin (D.test j) (Matrix.vecMulVec theta r)=
      dotProduct (D.s j) theta*dotProduct r (D.a j) := by
  change traceLinearMap (D.test j) (Matrix.vecMulVec theta r)=_
  rw [trace_outer_normal]
  change dotProduct r ((Matrix.vecMulVec (D.a j) (D.s j)).mulVec theta)=_
  rw [Matrix.vecMulVec_mulVec]
  simp [dotProduct_smul,mul_comm]

#print axioms NormalComplement.project_zero
#print axioms MatrixTape.RestrictedExact.liftNormal_cycleAC
#print axioms NormalComplement.trace_outer
end M3Foundation
