import RegularI5ProjectedResponseExact
/-! Contract a projected dyad bank by a binary physical covector
and one selected word. The two native row-direction copies lie in
its kernel if that covector annihilates the corresponding response.
A nonzero station evaluation in the kernel supplies one further
independent coordinate. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

def projectedContract (q t:Fin 2→K):Matrix (Fin 2×Fin 3) (Fin 2) K→ₗ[K](Fin 3→K) where
  toFun B:=fun j=>∑ p:Fin 2,∑ r:Fin 2,q p*t r*B (p,j) r
  map_add' B C:=by funext j;simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' z B:=by funext j;simp [Matrix.smul_apply,smul_eq_mul,Pi.smul_apply,←Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

def projectedPairScalar (q t:Fin 2→K):Matrix (Fin 2) (Fin 2) K→ₗ[K]K where
  toFun B:=∑ p:Fin 2,∑ r:Fin 2,q p*t r*B p r
  map_add' B C:=by simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z B:=by simp [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem projectedContract_outer (q t:Fin 2→K) (v:Fin 3→K) (B:Matrix (Fin 2) (Fin 2) K):
    projectedContract q t (projectedOuterPair v B)=projectedPairScalar q t B•v:=by
  funext j
  change (∑ p:Fin 2,∑ r:Fin 2,q p*t r*(v j*B p r))=(∑ p:Fin 2,∑ r:Fin 2,q p*t r*B p r)*v j
  simp only [Fin.sum_univ_two]
  ring

theorem projected_contract_rank_budget
    (L:Submodule K (Matrix (Fin 2×Fin 3) (Fin 2) K))
    (R1 R2:Submodule K (Matrix (Fin 2) (Fin 2) K))
    (a k v:Fin 3→K) (hk:k≠0) (hvk:v∉K∙k)
    (hka:dotProduct k a=0) (hva:dotProduct v a=0)
    (q t:Fin 2→K)
    (hK:∀ r∈R1,projectedOuterPair k r∈L)
    (hT:∀ r∈R2,projectedOuterPair v r∈L)
    (hKer1:R1≤(projectedPairScalar q t).ker) (hKer2:R2≤(projectedPairScalar q t).ker)
    (B:Matrix (Fin 2×Fin 3) (Fin 2) K) (hB:B∈L)
    (hB0:projectedContract q t B=0) (hBa:projectedPairEval a B≠0):
    Module.finrank K (L.map (projectedContract q t))+Module.finrank K R1+Module.finrank K R2+1≤
      Module.finrank K L:=by
  let F:=projectedContract q t
  let K0:=L⊓F.ker
  have hK0:∀ r∈R1,projectedOuterPair k r∈K0:=by
    intro r hr
    refine ⟨hK r hr,?_⟩
    change projectedContract q t (projectedOuterPair k r)=0
    rw [projectedContract_outer,show projectedPairScalar q t r=0 from hKer1 hr,zero_smul]
  have hT0:∀ r∈R2,projectedOuterPair v r∈K0:=by
    intro r hr
    refine ⟨hT r hr,?_⟩
    change projectedContract q t (projectedOuterPair v r)=0
    rw [projectedContract_outer,show projectedPairScalar q t r=0 from hKer2 hr,zero_smul]
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=dual_probes_of_nonprop k v hk hvk
  have hdim:=projected_outer_rank_budget K0 R1 R2 a k v x y hka hva
    (by rw [dotProduct_comm];exact hx0) (by rw [dotProduct_comm];exact hy0)
    (by rw [dotProduct_comm];exact hx1) (by rw [dotProduct_comm];exact hy1) hK0 hT0
  have hBmem:B∈K0:=⟨hB,LinearMap.mem_ker.mpr hB0⟩
  have hEval:1≤Module.finrank K (K0.map (projectedPairEval a)):=by
    have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show projectedPairEval a B∈K0.map (projectedPairEval a) from ⟨B,hBmem,rfl⟩))
    rwa [finrank_span_singleton hBa] at hh
  have hKer:Module.finrank K (F.domRestrict L).ker=Module.finrank K K0:=by
    let π:=((F.domRestrict L).ker).subtype
    let A:=L.subtype.comp π
    have hA:Function.Injective A:=L.subtype_injective.comp ((F.domRestrict L).ker).subtype_injective
    have hEq:A.range=K0:=by
      ext M
      constructor
      · rintro ⟨m,rfl⟩
        exact ⟨m.val.property,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp m.property)⟩
      · intro hm
        exact ⟨⟨⟨M,hm.1⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hm.2)⟩,rfl⟩
    rw [←hEq,LinearMap.finrank_range_of_inj hA]
  have hf:=(F.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,hKer] at hf
  change Module.finrank K (L.map (projectedContract q t))+Module.finrank K K0=Module.finrank K L at hf
  omega

#print axioms projected_contract_rank_budget
end M3Atoms
