import QuadraticNormalGuard

/-! Native Frobenius duality, including the transposed response guard.
The row-fibre argument uses only rank-nullity and finite-dimensional
separation, not projective scheme geometry. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def frobToDual : MatThree K→ₗ[K] Module.Dual K (MatThree K) :=
  traceLinearMap.comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap

theorem frobToDual_apply (T C:MatThree K) :
    frobToDual T C=∑ i:Fin 3,∑ j:Fin 3,T i j*C i j := by
  change (∑ i:Fin 3,∑ j:Fin 3,T j i*C j i)=_
  rw [Finset.sum_comm]

theorem frobToDual_surjective : Function.Surjective (frobToDual (K:=K)) :=
  traceLinearMap_surjective.comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).surjective

theorem frobToDual_symm (T C:MatThree K) : frobToDual T C=frobToDual C T := by
  rw [frobToDual_apply,frobToDual_apply]
  simp [mul_comm]

theorem mem_frobNormalBank_iff (E:Submodule K (MatThree K)) (T:MatThree K) :
    T∈frobNormalBank E ↔ ∀ C∈E,frobToDual T C=0 := by
  change (∀ C∈E, (∑ i:Fin 3,∑ j:Fin 3,T i j*C i j)=0)↔_
  simp only [frobToDual_apply]

theorem frobNormalBank_double (E:Submodule K (MatThree K)) :
    frobNormalBank (frobNormalBank E)=E := by
  apply le_antisymm
  · intro C hC
    by_contra hn
    obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hn
    obtain ⟨T,hT⟩:=frobToDual_surjective f
    have hmem:T∈frobNormalBank E := by
      apply (mem_frobNormalBank_iff E T).mpr
      intro D hD
      rw [hT]
      exact LinearMap.mem_ker.mp (hker hD)
    have he: frobToDual C T=0:=(mem_frobNormalBank_iff _ _).mp hC T hmem
    rw [frobToDual_symm,hT] at he
    exact hf he
  · intro C hC
    apply (mem_frobNormalBank_iff _ _).mpr
    intro T hT
    rw [frobToDual_symm]
    exact (mem_frobNormalBank_iff _ _).mp hT C hC

def transposeE (E:Submodule K (MatThree K)) : Submodule K (MatThree K) :=
  E.map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap

theorem transpose_normal_mem (E:Submodule K (MatThree K)) (T:MatThree K)
    (hT:T∈frobNormalBank (transposeE E)) : T.transpose∈frobNormalBank E := by
  apply (mem_frobNormalBank_iff _ _).mpr
  intro C hC
  have hCt:C.transpose∈transposeE E:=⟨C,hC,rfl⟩
  have he: frobToDual T C.transpose=0:=(mem_frobNormalBank_iff _ _).mp hT _ hCt
  rw [frobToDual_apply] at he ⊢
  simp only [Matrix.transpose_apply] at he ⊢
  rw [Finset.sum_comm] at he
  exact he

theorem transpose_normalDetGuard (E:Submodule K (MatThree K))
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F) :
    normalDetGuard (frobNormalBank (transposeE E))
      (F.comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap) := by
  intro u v hu hv hmem
  have he:(Matrix.vecMulVec u v).transpose=Matrix.vecMulVec v u := by
    ext i j
    simp [Matrix.vecMulVec_apply,mul_comm]
  have hN:=transpose_normal_mem E _ hmem
  rw [he] at hN
  change (F (Matrix.vecMulVec u v).transpose).det≠0
  rw [he]
  exact hF v u hv hu hN

theorem normalGuard_rightKernel_le_three
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (x:Fin 3→K) (hx:x≠0) :
    Module.finrank K ↥(E⊓(rightApply x).ker)≤3 := by
  let f: E→ₗ[K] (Fin 3→K):=(rightApply x).domRestrict E
  have hr:f.range=E.map (rightApply x) := LinearMap.range_domRestrict _ _
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw [hr,he] at h
  have h2:=normalDetGuard_eval_rank_ge_two E F hF x hx
  have hker:Module.finrank K f.ker=Module.finrank K ↥(E⊓(rightApply x).ker) := by
    let g: f.ker→ₗ[K] MatThree K:= E.subtype.comp (Submodule.subtype f.ker)
    have hi:Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
    have hgr:g.range=E⊓(rightApply x).ker := by
      ext C
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z.val.property,z.property⟩
      · intro hC
        let z:E:=⟨C,hC.1⟩
        exact ⟨⟨z,hC.2⟩,rfl⟩
    rw [← hgr,←(LinearEquiv.ofInjective g hi).finrank_eq]
  omega

#print axioms frobNormalBank_double
#print axioms transpose_normalDetGuard
#print axioms normalGuard_rightKernel_le_three
end M3Integration
