import SecondExactResponseFibres
import WeakPointCap
/-! A five-dimensional response space on a two-dimensional conductor
has a nonzero row-pair annihilator in any chosen conductor basis. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native Module
variable {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

noncomputable def dualPairEval (z0 z1:Z) :
    (Z→ₗ[K](Fin 3→K))→ₗ[K] ((Fin 3→K)×(Fin 3→K)) where
  toFun f:=(f z0,f z1)
  map_add' f g:=rfl
  map_smul' c f:=rfl

theorem dualPairEval_injective (z0 z1:Z) (hZ:∀ z:Z,∃ a b:K,z=a•z0+b•z1) :
    Function.Injective (dualPairEval (K:=K) z0 z1) := by
  intro f g he
  have h0:f z0=g z0:=congrArg Prod.fst he
  have h1:f z1=g z1:=congrArg Prod.snd he
  apply LinearMap.ext
  intro z
  obtain ⟨a,b,rfl⟩:=hZ z
  simp [map_add,map_smul,h0,h1]

theorem five_response_row_pair_annihilator
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (hR:Module.finrank K R=5)
    (z0 z1:Z) (hZ:∀ z:Z,∃ a b:K,z=a•z0+b•z1) :
    ∃ c0 c1:Fin 3→K,(c0≠0∨c1≠0) ∧ ∀ f∈R,
      dotProduct c0 (f z0)+dotProduct c1 (f z1)=0 := by
  let E:=R.map (dualPairEval z0 z1)
  have he:Module.finrank K E=5 :=
    ((Submodule.equivMapOfInjective _ (dualPairEval_injective z0 z1 hZ) R).finrank_eq.symm).trans hR
  have hd:=Subspace.finrank_add_finrank_dualAnnihilator_eq E
  rw [he] at hd
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hnon:E.dualAnnihilator≠⊥ := by intro hz; rw [hz,finrank_bot] at hd;omega
  obtain ⟨F,hF,hF0⟩:=(Submodule.ne_bot_iff _).mp hnon
  obtain ⟨c0,hc0⟩:=dotLin_surjective (F.comp (LinearMap.inl K (Fin 3→K) (Fin 3→K)))
  obtain ⟨c1,hc1⟩:=dotLin_surjective (F.comp (LinearMap.inr K (Fin 3→K) (Fin 3→K)))
  have hFpair (x y:Fin 3→K) : F (x,y)=dotProduct c0 x+dotProduct c1 y := by
    have h0:=LinearMap.congr_fun hc0 x
    have h1:=LinearMap.congr_fun hc1 y
    change dotProduct c0 x=F (x,0) at h0
    change dotProduct c1 y=F (0,y) at h1
    rw [h0,h1,← map_add]
    congr 1 <;> ext <;> simp
  refine ⟨c0,c1,?_,fun f hf=>?_⟩
  · by_contra! hz
    apply hF0
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [hFpair,hz.1,hz.2];simp
  · rw [← hFpair]
    exact (Submodule.mem_dualAnnihilator F).mp hF _ ⟨f,hf,rfl⟩

#print axioms five_response_row_pair_annihilator
end M3Foundation
