import DualMatroidClassTerminal

/-! Zero surplus after deleting any primal quotient basis. Every
nonzero exterior label must belong to every basis and is therefore
a coloop. The relation restriction vanishes on all those labels;
if their number is at least the primal rank, all remaining columns
are literally zero. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem coloop_eval_zero (u:I→X) (i:I)
    (hdrop:Module.finrank K (complementSpan (K:=K) u {i})<Module.finrank K (Submodule.span K (Set.range u))):
    ∀x:coeffRelation (K:=K) u,x.val i=0:=by
  have h:=kerRestrict_rank_formula (K:=K) u {i}
  have hc:({i}:Finset I).card=1:=by simp
  rw [hc] at h
  have h0:Module.finrank K (kerRestrict (K:=K) u {i}).range=0:=by omega
  have hr:(kerRestrict (K:=K) u {i}).range=⊥:=Submodule.finrank_eq_zero.mp h0
  intro x
  have hx:kerRestrict (K:=K) u {i} x∈(kerRestrict (K:=K) u {i}).range:=⟨x,rfl⟩
  rw [hr] at hx
  have he:kerRestrict (K:=K) u {i} x=0:=by simpa using hx
  exact congrFun he ⟨i,by simp⟩

theorem coloop_class_zero_complement (u:I→X) (O:Finset I)
    (hO:Module.finrank K (Submodule.span K (Set.range u))≤O.card)
    (hdrop:∀i∈O,Module.finrank K (complementSpan (K:=K) u {i})<Module.finrank K (Submodule.span K (Set.range u))):
    O.card=Module.finrank K (Submodule.span K (Set.range u))∧∀i∉O,u i=0:=by
  have he:kerRestrict (K:=K) u O=0:=by
    ext x i
    exact coloop_eval_zero u i (hdrop i i.property) x
  have h:=kerRestrict_rank_formula (K:=K) u O
  rw [he,LinearMap.range_zero,finrank_bot,zero_add] at h
  have h0:Module.finrank K (complementSpan (K:=K) u O)=0:=by omega
  have hbot:complementSpan (K:=K) u O=⊥:=Submodule.finrank_eq_zero.mp h0
  refine ⟨by omega,?_⟩
  intro i hi
  have hm:u i∈complementSpan (K:=K) u O:=Submodule.subset_span ⟨⟨i,by simp [hi]⟩,rfl⟩
  rw [hbot] at hm
  simpa using hm

#print axioms coloop_eval_zero
#print axioms coloop_class_zero_complement
end M3TwoTriangle
