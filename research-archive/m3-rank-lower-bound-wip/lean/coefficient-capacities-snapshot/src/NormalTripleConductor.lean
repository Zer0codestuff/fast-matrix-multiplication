import NormalTriplePhysical
import NormalDoubleComplement
/-! Quotient conductor dimensions and the five-symmetrizer exclusion
for codimension-three nonrectangular normals. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

theorem MatrixTape.normal_mask_dim_of_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hi:Function.Injective T.alphaLin) (eta:Fin 3→K) (heta:eta≠0) :
    Module.finrank K (T.maskSpace eta)=3 := by
  obtain ⟨q,hq⟩:=exists_nonzero_coord heta
  have hI:Function.Injective (T.maskLin eta):=by
    intro u v he
    have hh:=hi he
    funext p
    have hp:eta q*u p=eta q*v p:=congrFun (congrFun hh q) p
    exact mul_left_cancel₀ hq hp
  have he:Module.finrank K (T.maskSpace eta)=Module.finrank K (Fin 3→K):=
    (LinearEquiv.ofInjective _ hI).finrank_eq.symm
  simpa [Module.finrank_fintype_fun_eq_card] using he

theorem MatrixTape.normal_test_dim_of_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hi:Function.Injective T.gammaLin) :
    Module.finrank K T.testCode=9 := by
  change Module.finrank K T.gammaLin.range=9
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq]
  simp [Module.finrank_matrix]

theorem MatrixTape.RestrictedExact.normal_zeroBeta_dim_disjoint
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) :
    Module.finrank K (T.normalZeroBetaCode N eta)+Module.finrank K N+3=9 := by
  have hh:=(h.normalZeroBetaEquiv eta).finrank_eq
  have he:=normalTests_zero_finrank_of_disjoint N eta heta0 heta
  omega

theorem MatrixTape.RestrictedExact.conductor_symmetrizer_disjoint
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (d z:I→K) (C:(Fin 3→K)→Matrix (Fin 3) (Fin 3) K) (B:(Fin 3→K)→Matrix (Fin 3) (Fin 3) K)
    (hC:∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i)
    (hBN:∀ u,B u∈normalTests N)
    (hB:∀ u i,T.beta (B u) i=T.maskLin eta u i*z i) (u v w:Fin 3→K) :
    Matrix.vecMul u (C w*B v)=Matrix.vecMul v (C w*B u) := by
  rw [← Matrix.vecMul_vecMul,h.conductor_reciprocity_disjoint eta heta0 heta d C hC w u,
    Matrix.vecMul_vecMul,h.conductor_compatibility eta d z C B hC hBN hB u v,
    ← Matrix.vecMul_vecMul,h.conductor_reciprocity_disjoint eta heta0 heta d C hC v w,
    Matrix.vecMul_vecMul]

theorem MatrixTape.RestrictedExact.normal_physicalE_joint_le_disjoint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (hi:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) :
    (T.physicalE eta).map matrixRowFamilyLin ≤ MMRank.jointSymmetrizer (h.normalBfamily eta) := by
  let L:= (MMRank.jointSymmetrizer (h.normalBfamily eta)).comap
    (matrixRowFamilyLin (K:=K) (S:=Fin 3) (Q:=Fin 3))
  have hle:T.conductorE eta≤L.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    obtain ⟨v,rfl⟩:=hm
    obtain ⟨C,hC⟩:=T.exists_conductor_rep eta d hd
    have hc:C v∈L := by
      intro z u w
      change h.normalBfamily eta z u (matrixRowFamilyLin (C v) w)=
        h.normalBfamily eta z w (matrixRowFamilyLin (C v) u)
      rw [matrixRowFamilyLin_apply,matrixRowFamilyLin_apply,h.normalBfamily_apply,h.normalBfamily_apply]
      change Matrix.vecMul (Matrix.vecMul w (C v)) (h.normalBmat eta z u)=
        Matrix.vecMul (Matrix.vecMul u (C v)) (h.normalBmat eta z w)
      rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul]
      exact h.conductor_symmetrizer_disjoint eta heta0 heta d z.val C (h.normalBmat eta z)
        hC (fun u=>(h.normalBmat_mem eta z u).1)
        (fun u i=>congrFun (h.normalBmat_beta eta z u) i) w u v
    exact ⟨C v,hc,funext (hC v)⟩
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨C',hC',he⟩:=hle hC
  exact hi he ▸ hC'

theorem MatrixTape.RestrictedExact.normal_physicalE_finrank_sym_disjoint
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : T.RestrictedExact (normalTests N)) (hi:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta)) :
    Module.finrank K (T.physicalE eta)≤Module.finrank K (MMRank.jointSymmetrizer (h.normalBfamily eta)) := by
  have he:Module.finrank K ((T.physicalE eta).map matrixRowFamilyLin)=Module.finrank K (T.physicalE eta) :=
    (Submodule.equivMapOfInjective _ matrixRowFamilyLin_injective _).finrank_eq.symm
  rw [← he]
  exact Submodule.finrank_mono (h.normal_physicalE_joint_le_disjoint hi eta heta0 heta)

theorem normal_triple_column_aggregate_ge_two [IsAlgClosed K]
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrect:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a) :
    2≤Module.finrank K (colAggregate N) := by
  classical
  by_contra! h
  let H:=colAggregate N
  change Module.finrank K H<2 at h
  have hle:N≤columnBank H:=fun C hC j=>Submodule.subset_span ⟨C,hC,j,rfl⟩
  have hh:=Submodule.finrank_mono hle
  rw [hN,columnBank_finrank,Fintype.card_fin] at hh
  have hH:Module.finrank K H=1:=by omega
  have hH0:H≠⊥:=by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨a,ha,ha0⟩:=H.ne_bot_iff.mp hH0
  have hline:H=K∙a:=by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    rw [finrank_span_singleton ha0,hH]
  have hle':N≤normalColumnBank a:=by
    intro C hC
    apply matrix_mem_normalColumnBank_of_columns a ha0 C
    intro j
    rw [← hline]
    exact hle hC j
  have he:N=normalColumnBank a:=by
    apply Submodule.eq_of_le_of_finrank_le hle'
    rw [hN,normalColumnBank_finrank a ha0,Fintype.card_fin]
  exact hrect a ha0 he

theorem normal_triple_common_left_kernel [IsAlgClosed K]
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrect:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a) :
    Module.finrank K (laneAnnihilator (colAggregate N))≤1 := by
  have hh:=normal_triple_column_aggregate_ge_two N hN hrect
  have hd:=laneAnnihilator_finrank (colAggregate N)
  rw [Fintype.card_fin] at hd
  omega

theorem normal_triple_left_kernel_guard [IsAlgClosed K]
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrect:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a) :
    ∃ H:Submodule K (Fin 3→K),H≠⊤∧
      ∀ eta:Fin 3→K,eta∉H→∀ s:Fin 3→K,(∀ C∈N,Matrix.vecMul s C=0)→dotProduct s eta=0→s=0 := by
  classical
  let L:=laneAnnihilator (colAggregate N)
  have hL:=normal_triple_common_left_kernel N hN hrect
  have hsL (s:Fin 3→K) (hs:∀ C∈N,Matrix.vecMul s C=0):s∈L:=by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    have hh:colAggregate N≤(dotLin s).ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨C,hC,j,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (hs C hC) j)
    exact LinearMap.mem_ker.mp (hh ha)
  by_cases hL0:L=⊥
  · refine ⟨⊥,bot_ne_top,?_⟩
    intro eta he s hs hdot
    have hh:=hsL s hs
    rwa [hL0,Submodule.mem_bot] at hh
  · obtain ⟨b,hb,hb0⟩:=L.ne_bot_iff.mp hL0
    have hline:L=K∙b:=by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
      rw [finrank_span_singleton hb0]
      exact hL
    refine ⟨(dotLin b).ker,?_,?_⟩
    · intro he
      exact hb0 (dotLin_injective (by simpa using LinearMap.ker_eq_top.mp he))
    · intro eta he s hs hdot
      have hh:=hsL s hs
      rw [hline] at hh
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hh
      rw [smul_dotProduct,smul_eq_mul] at hdot
      have hz:dotProduct b eta≠0:=fun he'=>he (LinearMap.mem_ker.mpr he')
      rw [(mul_eq_zero.mp hdot).resolve_right hz,zero_smul]

#print axioms normal_triple_common_left_kernel
#print axioms normal_triple_left_kernel_guard
#print axioms MatrixTape.RestrictedExact.normal_physicalE_finrank_sym_disjoint
end M3Foundation
