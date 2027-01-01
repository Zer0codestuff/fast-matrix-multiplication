import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact rank saturation of a sum of linear maps representing the
identity implies mutually orthogonal projections. Direct component
map proof, adapted from E's SumIdentityRankEquality draft. -/
open scoped BigOperators
namespace M3Integration
variable {K V I:Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Module.Finite K V] [Fintype I]

theorem exact_rank_sum_projections
    (f:I→V→ₗ[K]V)
    (hsum:∑ i,f i=LinearMap.id)
    (hr:∑ i,Module.finrank K (f i).range≤Module.finrank K V) :
    (∀ i,(f i).comp (f i)=f i) ∧
      (∀ i j,i≠j→(f i).comp (f j)=0) := by
  classical
  let F : V →ₗ[K] (∀ i, (f i).range) := {
    toFun x i := ⟨f i x,⟨x,rfl⟩⟩
    map_add' a b := by
      funext i
      exact Subtype.ext ((f i).map_add a b)
    map_smul' a b := by
      funext i
      exact Subtype.ext ((f i).map_smul a b) }
  have hf : Function.Injective F := by
    intro a b hab
    have he : ∀ i, f i a = f i b := fun i => congrArg Subtype.val (congrFun hab i)
    have hsum' : (∑ i, f i a) = ∑ i, f i b := Finset.sum_congr rfl (fun i _ => he i)
    simpa only [← LinearMap.sum_apply,hsum,LinearMap.id_apply] using hsum'
  have hdim : Module.finrank K V = Module.finrank K (∀ i, (f i).range) := by
    have hl:=LinearMap.finrank_le_finrank_of_injective hf
    apply le_antisymm hl
    rw [Module.finrank_pi_fintype]
    exact hr
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) hdim).mp hf
  have hpair (i j:I) (x:V):f j (f i x)=if j=i then f i x else 0 := by
    let a : ∀ k, (f k).range := Pi.single i ⟨f i x,⟨x,rfl⟩⟩
    obtain ⟨y,hy⟩ := hsurj a
    have hye (k : I) : f k y = if k = i then f i x else 0 := by
      have hv := congrArg Subtype.val (congrFun hy k)
      change f k y = (a k : V) at hv
      by_cases hk : k = i
      · subst k
        simpa [a] using hv
      · simpa [a,Pi.single_apply,hk] using hv
    have hsum' : y = f i x := by
      have hz := congrArg (fun z : V →ₗ[K] V => z y) hsum
      simp only [LinearMap.sum_apply, LinearMap.id_apply] at hz
      rw [← hz]
      simp [hye]
    calc
      f j (f i x) = f j y := congrArg (f j) hsum'.symm
      _ = _ := hye j
  constructor
  · intro i
    apply LinearMap.ext
    intro x
    simpa using hpair i i x
  · intro i j hij
    apply LinearMap.ext
    intro x
    simpa [hij] using hpair j i x

#print axioms exact_rank_sum_projections
end M3Integration
