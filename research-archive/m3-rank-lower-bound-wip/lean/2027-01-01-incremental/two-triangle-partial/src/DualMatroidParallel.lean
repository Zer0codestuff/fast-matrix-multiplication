import DualMatroidRestriction

/-! Projective parallelism of coordinate evaluations on a relation
space. The no-coloop premise is checked as an actual nonzero
functional, not merely a genericity assumption. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def coeffEval (u:I→X) (i:I):coeffRelation (K:=K) u→ₗ[K]K where
  toFun x:=x.val i
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem pair_eval_parallel_of_rank (u:I→X) (i j:I) (hij:i≠j)
    (hr:Module.finrank K (kerRestrict (K:=K) u {i,j}).range≤1)
    (hi:coeffEval (K:=K) u i≠0) (hj:coeffEval (K:=K) u j≠0):∃c:K,c≠0∧coeffEval (K:=K) u i=c • coeffEval (K:=K) u j:=by
  classical
  obtain ⟨x,hx⟩:=nonzeroForm_surjective (coeffEval (K:=K) u j) hj 1
  let r:=kerRestrict (K:=K) u {i,j}
  let z:=r x
  let jj:{k // k∈({i,j}:Finset I)}:=⟨j,by simp⟩
  let ii:{k // k∈({i,j}:Finset I)}:=⟨i,by simp⟩
  have hzj:z jj=1:=hx
  have hz:z≠0:=by
    intro he;rw [he] at hzj;exact zero_ne_one hzj
  have hspan:K∙z=r.range:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply (Submodule.span_singleton_le_iff_mem z _).mpr
      exact ⟨x,rfl⟩
    · rw [finrank_span_singleton hz]
      exact hr
  have he:coeffEval (K:=K) u i=z ii • coeffEval (K:=K) u j:=by
    ext y
    have hm:r y∈K∙z:=by rw [hspan];exact ⟨y,rfl⟩
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have hj':c=coeffEval (K:=K) u j y:=by
      have hh:=congrFun hc jj
      change c*z jj=coeffEval (K:=K) u j y at hh
      simpa [hzj] using hh
    have hi':c*z ii=coeffEval (K:=K) u i y:=congrFun hc ii
    rw [hj',mul_comm] at hi'
    exact hi'.symm
  refine ⟨z ii,?_,he⟩
  intro hn;apply hi;rw [he,hn,zero_smul]

theorem pair_eval_parallel_of_primal_drop (u:I→X) (i j:I) (hij:i≠j)
    (hdrop:Module.finrank K (complementSpan (K:=K) u {i,j})<Module.finrank K (Submodule.span K (Set.range u)))
    (hi:coeffEval (K:=K) u i≠0) (hj:coeffEval (K:=K) u j≠0):∃c:K,c≠0∧coeffEval (K:=K) u i=c • coeffEval (K:=K) u j:=by
  have h:=kerRestrict_rank_formula (K:=K) u {i,j}
  have hc:({i,j}:Finset I).card=2:=by simp [hij]
  rw [hc] at h
  exact pair_eval_parallel_of_rank (K:=K) u i j hij (by omega) hi hj

theorem all_eval_parallel_restrict_rank (u:I→X) (G:Finset I) (j:I)
    (h:∀i∈G,∃c:K,coeffEval (K:=K) u i=c • coeffEval (K:=K) u j):
    Module.finrank K (kerRestrict (K:=K) u G).range≤1:=by
  classical
  let c:{i // i∈G}→K:=fun i=>Classical.choose (h i i.property)
  have he:∀i:{i // i∈G},coeffEval (K:=K) u i=c i • coeffEval (K:=K) u j:=fun i=>Classical.choose_spec (h i i.property)
  have hle:(kerRestrict (K:=K) u G).range≤K∙c:=by
    rintro w ⟨x,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨coeffEval (K:=K) u j x,?_⟩
    funext i
    have hh:=congrArg (fun f:coeffRelation (K:=K) u→ₗ[K]K=>f x) (he i)
    change coeffEval (K:=K) u i x=c i*coeffEval (K:=K) u j x at hh
    change coeffEval (K:=K) u j x*c i=coeffEval (K:=K) u i x
    rw [hh,mul_comm]
  have hr:=Submodule.finrank_mono hle
  by_cases hc:c=0
  · rw [hc,Submodule.span_zero_singleton,finrank_bot] at hr
    omega
  · rw [finrank_span_singleton hc] at hr
    exact hr

#print axioms pair_eval_parallel_of_rank
#print axioms pair_eval_parallel_of_primal_drop
#print axioms all_eval_parallel_restrict_rank
end M3TwoTriangle
