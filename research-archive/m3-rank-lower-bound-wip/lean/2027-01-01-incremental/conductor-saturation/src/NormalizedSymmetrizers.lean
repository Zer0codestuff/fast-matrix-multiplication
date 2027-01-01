import TrilinearCentroid
/-! Abstract normalization of a pencil of maps through an invertible
symmetrizer. Its conclusions use only pointwise reciprocal identities,
so instantiate directly with literal three-factor arrays in every char. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S]

def IsSymmetrizer (Q : V → V → S → K) (T : V →ₗ[K] S) : Prop :=
    ∀ u v w, Q u v (T w)=Q w v (T u)

def normalizeCubic (Q : V → V → S → K) (e : V ≃ₗ[K] S) : V → V → V → K :=
    fun u v w => Q u v (e w)

noncomputable def normalizeSymmetrizer (e : V ≃ₗ[K] S) (T : V →ₗ[K] S) : Module.End K V :=
    e.symm.toLinearMap.comp T

theorem normalizeCubic_swap13 (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (he : IsSymmetrizer Q e.toLinearMap) :
    ∀ u v w, normalizeCubic Q e u v w=normalizeCubic Q e w v u := he

theorem normalizeCubic_swap12 (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (hQ : ∀ u v s, Q u v s=Q v u s) :
    ∀ u v w, normalizeCubic Q e u v w=normalizeCubic Q e v u w :=
  fun u v w => hQ u v (e w)

theorem normalizeCubic_concise (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (hQ : ∀ u v, (∀ w s, Q u w s=Q v w s) → u=v) :
    ∀ u v, (∀ x y, normalizeCubic Q e u x y=normalizeCubic Q e v x y) → u=v := by
  intro u v huv
  apply hQ
  intro w s
  obtain ⟨x,rfl⟩ := e.surjective s
  exact huv w x

theorem normalizedSymmetrizer_centroid
    (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (hsym : ∀ u v s, Q u v s=Q v u s)
    (he : IsSymmetrizer Q e.toLinearMap)
    (T : V →ₗ[K] S) (hT : IsSymmetrizer Q T) :
    InCentroid (normalizeCubic Q e) (normalizeSymmetrizer e T) := by
  let F := normalizeCubic Q e
  let A := normalizeSymmetrizer e T
  have hA (u : V) : e (A u)=T u := e.apply_symm_apply (T u)
  have h13 (u v w : V) : F (A u) v w=F u v (A w) := by
    calc
      F (A u) v w = F w v (A u) := normalizeCubic_swap13 Q e he _ _ _
      _ = Q w v (T u) := by change Q w v (e (A u)) = _; rw [hA]
      _ = Q u v (T w) := hT w v u
      _ = F u v (A w) := by change _ = Q u v (e (A w)); rw [hA]
  constructor
  · intro u v w
    change F (A u) v w=F u (A v) w
    calc
      F (A u) v w = F u v (A w) := h13 u v w
      _ = F v u (A w) := normalizeCubic_swap12 Q e hsym _ _ _
      _ = F (A v) u w := (h13 v u w).symm
      _ = F u (A v) w := normalizeCubic_swap12 Q e hsym _ _ _
  · exact h13

theorem normalizedSymmetrizers_commute
    (Q : V → V → S → K) (e : V ≃ₗ[K] S)
    (hsym : ∀ u v s, Q u v s=Q v u s)
    (hQ : ∀ u v, (∀ w s, Q u w s=Q v w s) → u=v)
    (he : IsSymmetrizer Q e.toLinearMap)
    (T U : V →ₗ[K] S) (hT : IsSymmetrizer Q T) (hU : IsSymmetrizer Q U) :
    Commute (normalizeSymmetrizer e T) (normalizeSymmetrizer e U) :=
  centroid_commute _ (normalizeCubic_concise Q e hQ) _ _
    (normalizedSymmetrizer_centroid Q e hsym he T hT)
    (normalizedSymmetrizer_centroid Q e hsym he U hU)

#print axioms normalizedSymmetrizer_centroid
#print axioms normalizedSymmetrizers_commute
end M3Foundation
