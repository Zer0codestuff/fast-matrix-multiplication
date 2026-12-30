import NormalRestrictedBank
/-! A stationary physical column line carrying two independent test
rows forces three literal second factors into a normal-containing
physical row plane. The original length-21 capacity then excludes it. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem stationary_test_dim_le_rowAggregate
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (a:Fin 3→K) (ha:a≠0)
    (hE:∀ C∈E,∃ r:Fin 3→K,C=Matrix.vecMulVec a r) :
    Module.finrank K E≤Module.finrank K (rowAggregate E) := by
  obtain ⟨p,hp⟩:=exists_nonzero_coord ha
  let F:E→ₗ[K]rowAggregate E:={
    toFun C:=⟨fun s=>C.val p s,Submodule.subset_span ⟨C.val.transpose,⟨C.val,C.property,rfl⟩,p,rfl⟩⟩
    map_add' C D:=rfl
    map_smul' c C:=rfl }
  have hi:Function.Injective F:=by
    intro C D he
    obtain ⟨r,hr⟩:=hE C.val C.property
    obtain ⟨s,hs⟩:=hE D.val D.property
    have hh:=congrArg Subtype.val he
    change (fun q=>C.val p q)=(fun q=>D.val p q) at hh
    rw [hr,hs] at hh
    have hrow:r=s:=by
      funext q
      have heq:=congrFun hh q
      change a p*r q=a p*s q at heq
      exact mul_left_cancel₀ hp heq
    apply Subtype.ext
    rw [hr,hs,hrow]
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem stationary_group_dim_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (G:Finset I) (hG:G.card≤3)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E)
    (a:Fin 3→K) (ha:a≠0)
    (hline:∀ C∈E,∃ r:Fin 3→K,C=Matrix.vecMulVec a r)
    (hplane:∀ R:Submodule K (Fin 3→K),Module.finrank K R≤2→N≤rowOnlyBank (P:=Fin 3) R→
      (∀ i∈G,T.V i∈rowOnlyBank (P:=Fin 3) R)→G.card≤2) :
    Module.finrank K E≤1 := by
  classical
  by_contra! hbig
  let R:=rowAggregate E
  let S:=rowOnlyBank (P:=Fin 3) R
  let V:=activeV T G
  have he:=stationary_test_dim_le_rowAggregate E a ha hline
  change Module.finrank K E≤Module.finrank K R at he
  have hS:Module.finrank K S=3*Module.finrank K R:=by
    rw [rowOnlyBank_finrank,Fintype.card_fin]
  have hle:S≤N⊔V:=h.normal_full_rowbank_le G E hE
  have hV:Module.finrank K V≤G.card:=by
    have hh := finrank_range_le_card (R:=K) (fun i:↥G=>T.V i.val)
    change Module.finrank K V≤Fintype.card ↥G at hh
    simpa using hh
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq N V
  have hs:=Submodule.finrank_mono hle
  have hr:Module.finrank K R=2:=by omega
  have hg:G.card=3:=by omega
  have hEq:S=N⊔V:=by
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  have hnS:N≤S:=by rw [hEq]; exact le_sup_left
  have hVS:V≤S:=by rw [hEq]; exact le_sup_right
  have hh:=hplane R (by omega) hnS (fun i hi=>hVS (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  omega

#print axioms stationary_group_dim_one
end M3Foundation
