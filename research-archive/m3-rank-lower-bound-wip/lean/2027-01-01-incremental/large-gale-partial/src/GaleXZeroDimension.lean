import GaleXZeroAlgebra

/-! X-zero local dimension cuts. Equality of normalized dyads gives
one or two genuinely vanishing physical corner coordinates, not only
projective assertions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem Xzero_corner_vanish (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J) (c d:J→K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hY:∀x:X,(∑ i:J,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K))
    (hK:∀x:X,(∑ i:J,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K))
    (hzero:∀x:X,F x 0=0):
    ((∀i,A i 0≠0) → (∀i,B i 0≠0) → (∀x:X,F x 1=0) ∧ (∀x:X,F x 2=0)) ∧
    (((∀i,A i 0≠0) ∨ (∀i,B i 0≠0)) → (∀x:X,F x 1=0) ∨ (∀x:X,F x 2=0)):=by
  classical
  have he:∀i,normDyad lam A B i=normDyad lam A B base:=
    fun i=>normDyad_eq_of_Xzero α F lam A B hpair hX hzero i base
  by_cases hb:normDyad lam A B base=0
  · have hYzero:(∀i,B i 0≠0)→∀x:X,F x 1=0:=by
      intro hB x
      exact vector_corner_zero_of_zero_vectors (α x) c A
        (fun i=>normDyad_zero_left lam A B i (hlam i) (hB i) ((he i).trans hb)) _ (hY x)
    have hKzero:(∀i,A i 0≠0)→∀x:X,F x 2=0:=by
      intro hA x
      exact vector_corner_zero_of_zero_vectors (α x) d B
        (fun i=>normDyad_zero_right lam A B i (hlam i) (hA i) ((he i).trans hb)) _ (hK x)
    exact ⟨fun hA hB=>⟨hYzero hB,hKzero hA⟩,
      fun h=>h.elim (fun hA=>Or.inr (hKzero hA)) (fun hB=>Or.inl (hYzero hB))⟩
  · have hYzero:(∀i,A i 0≠0)→∀x:X,F x 1=0:=by
      intro hA x
      exact vector_corner_zero_of_const_ratio (α x) c A hA (A base 2/A base 0) _
        (fun i=>equal_normDyad_left_ratio lam A B i base (hlam i) (hlam base) (hA i) (hA base) hb (he i)) (hY x)
    have hKzero:(∀i,B i 0≠0)→∀x:X,F x 2=0:=by
      intro hB x
      exact vector_corner_zero_of_const_ratio (α x) d B hB (B base 2/B base 0) _
        (fun i=>equal_normDyad_right_ratio lam A B i base (hlam i) (hlam base) (hB i) (hB base) hb (he i)) (hK x)
    exact ⟨fun hA hB=>⟨hYzero hA,hKzero hB⟩,
      fun h=>h.elim (fun hA=>Or.inl (hYzero hA)) (fun hB=>Or.inr (hKzero hB))⟩

def keepThird:(Fin 3→K)→ₗ[K]K where
  toFun x:=x 2
  map_add' x y:=rfl
  map_smul' c x:=rfl

def keepLastTwo:(Fin 3→K)→ₗ[K](Fin 2→K) where
  toFun x:=![x 1,x 2]
  map_add' x y:=by funext i;fin_cases i <;>rfl
  map_smul' c x:=by funext i;fin_cases i <;>rfl

def keepMiddle:(Fin 3→K)→ₗ[K]K where
  toFun x:=x 1
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem Xzero_projected_rank (F:X→ₗ[K](Fin 3→K)) (hzero:∀x:X,F x 0=0):
    Module.finrank K F.range≤2 :=by
  let L:=keepLastTwo.comp F.range.subtype
  have hi:Function.Injective L:=by
    intro x y he
    apply Subtype.ext
    obtain ⟨u,hu⟩:=x.property
    obtain ⟨v,hv⟩:=y.property
    ext i;fin_cases i
    · rw [←hu,←hv]
      change F u 0=F v 0
      rw [hzero,hzero]
    · simpa [L,keepLastTwo] using congrFun he (0:Fin 2)
    · simpa [L,keepLastTwo] using congrFun he (1:Fin 2)
  have he:=LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_fintype_fun_eq_card] using he

theorem Xzero_one_more_rank (F:X→ₗ[K](Fin 3→K)) (hzero:∀x:X,F x 0=0)
    (hYZ:(∀x:X,F x 1=0)∨(∀x:X,F x 2=0)):
    Module.finrank K F.range≤1:=by
  rcases hYZ with hy|hk
  · let L:=keepThird.comp F.range.subtype
    have hi:Function.Injective L:=by
      intro x y he
      apply Subtype.ext
      obtain ⟨u,hu⟩:=x.property
      obtain ⟨v,hv⟩:=y.property
      ext i;fin_cases i
      · rw [←hu,←hv]
        change F u 0=F v 0
        rw [hzero,hzero]
      · rw [←hu,←hv]
        change F u 1=F v 1
        rw [hy,hy]
      · exact he
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  · let L:=keepMiddle.comp F.range.subtype
    have hi:Function.Injective L:=by
      intro x y he
      apply Subtype.ext
      obtain ⟨u,hu⟩:=x.property
      obtain ⟨v,hv⟩:=y.property
      ext i;fin_cases i
      · rw [←hu,←hv]
        change F u 0=F v 0
        rw [hzero,hzero]
      · exact he
      · rw [←hu,←hv]
        change F u 2=F v 2
        rw [hk,hk]
    simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem Xzero_three_coord_rank (F:X→ₗ[K](Fin 3→K)) (hx:∀x:X,F x 0=0)
    (hy:∀x:X,F x 1=0) (hk:∀x:X,F x 2=0):Module.finrank K F.range=0:=by
  have he:F=0:=by ext x i;fin_cases i <;>simp [hx,hy,hk]
  rw [he,LinearMap.range_zero,finrank_bot]

#print axioms Xzero_corner_vanish
#print axioms Xzero_projected_rank
#print axioms Xzero_one_more_rank
#print axioms Xzero_three_coord_rank
end M3TwoTriangle
