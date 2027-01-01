import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! The centroid of a concise three-factor form is commutative. This
version uses only literal slot identities, valid in all characteristics. -/
namespace M3Foundation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def InCentroid (F : V → V → V → K) (A : Module.End K V) : Prop :=
    (∀ u v w, F (A u) v w = F u (A v) w) ∧
    (∀ u v w, F (A u) v w = F u v (A w))

theorem centroid_commute (F : V → V → V → K)
    (hF : ∀ u v, (∀ x y, F u x y = F v x y) → u=v)
    (A B : Module.End K V) (hA : InCentroid F A) (hB : InCentroid F B) :
    Commute A B := by
  apply LinearMap.ext
  intro u
  apply hF
  intro v w
  change F (A (B u)) v w = F (B (A u)) v w
  calc
    F (A (B u)) v w = F (B u) (A v) w := hA.1 _ _ _
    _ = F u (A v) (B w) := hB.2 _ _ _
    _ = F (A u) v (B w) := (hA.1 _ _ _).symm
    _ = F (B (A u)) v w := (hB.2 _ _ _).symm

theorem centroid_mul_mem (F : V → V → V → K)
    (hF : ∀ u v, (∀ x y, F u x y = F v x y) → u=v)
    (A B : Module.End K V) (hA : InCentroid F A) (hB : InCentroid F B) :
    InCentroid F (A*B) := by
  have hAB := centroid_commute F hF A B hA hB
  have hcomm (x : V) : B (A x) = A (B x) := LinearMap.congr_fun hAB.eq.symm x
  constructor
  · intro u v w
    change F (A (B u)) v w = F u (A (B v)) w
    rw [hA.1,hB.1,hcomm]
  · intro u v w
    change F (A (B u)) v w = F u v (A (B w))
    rw [hA.2,hB.2,hcomm]

#print axioms centroid_commute
#print axioms centroid_mul_mem
end M3Foundation
