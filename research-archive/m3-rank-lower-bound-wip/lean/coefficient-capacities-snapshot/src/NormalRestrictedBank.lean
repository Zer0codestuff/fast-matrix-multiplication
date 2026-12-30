import RestrictedConductor
import NativePointbankMass
/-! Native projected second bank on a restricted tape. The normal
space is added explicitly before taking any literal capacity bound. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

theorem MatrixTape.RestrictedExact.normal_outer_rowbank_le
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (G:Finset I) (C:Matrix (Fin 3) (Fin 3) K)
    (hC:∀ i∉G,T.gamma C i=0) (p:Fin 3) (a:Fin 3→K) :
    Matrix.vecMulVec a (fun s=>C p s)∈N⊔activeV T G := by
  classical
  let r:Fin 3→K:=fun s=>C p s
  let D:Matrix (Fin 3) (Fin 3) K:=
    ∑ i,(T.gamma C i*dotProduct (fun q=>T.U i p q) a) • T.V i
  have hD:D∈activeV T G:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:i∈G
    · exact (activeV T G).smul_mem _ (Submodule.subset_span ⟨⟨i,hI⟩,rfl⟩)
    · simp [hC i hI]
  have hN':Matrix.vecMulVec a r-D∈N:=by
    apply normalTests_detect N
    intro B hB
    rw [map_sub]
    apply sub_eq_zero.mpr
    rw [trace_outer_normal,Matrix.dotProduct_mulVec]
    let F:Matrix (Fin 3) (Fin 3) K→ₗ[K]K:={
      toFun M:=dotProduct (fun q=>M p q) a
      map_add' X Y:=by change dotProduct ((fun q=>X p q)+(fun q=>Y p q)) a=_; rw [add_dotProduct]
      map_smul' c X:=by change dotProduct (c • (fun q=>X p q)) a=_; rw [smul_dotProduct]; rfl }
    have hh:=congrArg F (h.2 C B hB)
    rw [map_sum] at hh
    simp only [map_smul,smul_eq_mul] at hh
    change (∑ i,T.gamma C i*T.beta B i*dotProduct (fun q=>T.U i p q) a)=
      dotProduct (Matrix.vecMul r B) a at hh
    rw [← hh]
    change _=traceLinearMap B D
    rw [show D=∑ i,(T.gamma C i*dotProduct (fun q=>T.U i p q) a) • T.V i from rfl,map_sum]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change _=T.gamma C i*dotProduct (fun q=>T.U i p q) a*T.beta B i
    ring
  exact Submodule.mem_sup.mpr ⟨_,hN',D,hD,sub_add_cancel _ _⟩

theorem MatrixTape.RestrictedExact.normal_full_rowbank_le
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E) :
    rowOnlyBank (P:=Fin 3) (rowAggregate E)≤N⊔activeV T G := by
  classical
  have houter (a:Fin 3→K) : ∀ r∈rowAggregate E,Matrix.vecMulVec a r∈N⊔activeV T G := by
    let F: (Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:=outerColumnLin (P:=Fin 3) a
    have hh:rowAggregate E≤(N⊔activeV T G).comap F:=by
      apply Submodule.span_le.mpr
      rintro r ⟨C',hC',p,rfl⟩
      obtain ⟨C,hC,rfl⟩:=hC'
      exact h.normal_outer_rowbank_le G C (hE C hC) p a
    exact fun r hr=>hh hr
  intro V hV
  have hsum:V=∑ p:Fin 3,Matrix.vecMulVec (Pi.single p 1) (fun s=>V p s):=by
    ext p q
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul]
  rw [hsum]
  apply Submodule.sum_mem
  intro p hp
  exact houter _ _ (hV p)

#print axioms MatrixTape.RestrictedExact.normal_full_rowbank_le
end M3Foundation
