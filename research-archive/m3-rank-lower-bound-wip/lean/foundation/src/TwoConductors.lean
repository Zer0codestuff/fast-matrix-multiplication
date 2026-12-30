import Foundation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
/-! Coordinate-product conductors and the two-conductor inequality.
The hypotheses are literal diagonal multiplication and orthogonality,
with no rank-21 or rectangular rank premise. -/
open scoped BigOperators
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

/-- Multiplication by a fixed coordinate word. -/
def diagMul (x : I → K) : (I → K) →ₗ[K] (I → K) where
  toFun := fun y => x * y
  map_add' a b := by ext i; simp [Pi.mul_apply,mul_add]
  map_smul' a b := by ext i; simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

/-- General conductor of coordinate spaces. -/
def conductor (N M : Submodule K (I → K)) : Submodule K (I → K) where
  carrier := { d | ∀ m ∈ M, m * d ∈ N }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy m hm
    exact mul_add m x y ▸ N.add_mem (hx m hm) (hy m hm)
  smul_mem' := by
    intro a x hx m hm
    have hh := N.smul_mem a (hx m hm)
    convert hh using 1
    ext i
    simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

/-- Conductor for the particular multiplier span of (1,x,y), represented
by intersection of the three inverse images. -/
def tripleCond (L : Submodule K (I → K)) (x y : I → K) :
    Submodule K (I → K) :=
  L ⊓ (L.comap (diagMul x) ⊓ L.comap (diagMul y))

/-- The difference map whose kernel is the triple conductor. -/
def phi (L : Submodule K (I → K)) (x y : I → K) :
    (L × L × L) →ₗ[K] ((I → K) × (I → K)) where
  toFun := fun t => ((t.2.1 : I → K) - x * (t.1 : I → K),
    (t.2.2 : I → K) - y * (t.1 : I → K))
  map_add' a b := by
    ext i <;> simp [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,mul_add] <;> ring
  map_smul' a b := by
    ext i <;> simp [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Explicit linear equivalence from a triple conductor to the kernel of
its difference map. -/
def condKerEquiv (L : Submodule K (I → K)) (x y : I → K) :
    tripleCond L x y ≃ₗ[K] (phi L x y).ker where
  toFun d := ⟨(⟨d, d.property.1⟩, ⟨x*d.val, d.property.2.1⟩,
    ⟨y*d.val, d.property.2.2⟩), by
      apply LinearMap.mem_ker.mpr
      simp [phi]⟩
  invFun t := ⟨(t.val.1 : I → K), by
    have hh := LinearMap.mem_ker.mp t.property
    change ((t.val.2.1 : I → K) - x * (t.val.1 : I → K),
      (t.val.2.2 : I → K) - y * (t.val.1 : I → K)) = (0,0) at hh
    have hx := sub_eq_zero.mp (congrArg Prod.fst hh)
    have hy := sub_eq_zero.mp (congrArg Prod.snd hh)
    refine ⟨t.val.1.property, ?_, ?_⟩
    · change x * (t.val.1 : I → K) ∈ L
      rw [← hx]
      exact t.val.2.1.property
    · change y * (t.val.1 : I → K) ∈ L
      rw [← hy]
      exact t.val.2.2.property⟩
  left_inv d := by apply Subtype.ext; rfl
  right_inv t := by
    apply Subtype.ext
    have hh := LinearMap.mem_ker.mp t.property
    change ((t.val.2.1 : I → K) - x * (t.val.1 : I → K),
      (t.val.2.2 : I → K) - y * (t.val.1 : I → K)) = (0,0) at hh
    have hx := sub_eq_zero.mp (congrArg Prod.fst hh)
    have hy := sub_eq_zero.mp (congrArg Prod.snd hh)
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext
      · apply Subtype.ext; exact hx.symm
      · apply Subtype.ext; exact hy.symm
  map_add' a b := by
    apply Subtype.ext
    ext <;> simp [mul_add]
  map_smul' a b := by
    apply Subtype.ext
    ext <;> simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

/-- Rank-nullity for the triple difference map. -/
theorem phi_rank_equation (L : Submodule K (I → K)) (x y : I → K) :
    Module.finrank K (phi L x y).range + Module.finrank K (tripleCond L x y) =
      3 * Module.finrank K L := by
  have h := LinearMap.finrank_range_add_finrank_ker (phi L x y)
  rw [← (condKerEquiv L x y).finrank_eq, Module.finrank_prod, Module.finrank_prod] at h
  omega

/-- Alternating pairing on two coordinate banks, valid also in char2. -/
def skewPair (a b : (I → K) × (I → K)) : K :=
  dotProduct a.1 b.2 - dotProduct a.2 b.1

def skewLin : ((I → K) × (I → K)) →ₗ[K]
    Module.Dual K ((I → K) × (I → K)) where
  toFun a :=
    { toFun := skewPair a
      map_add' b c := by simp [skewPair,dotProduct_add]; ring
      map_smul' t b := by simp [skewPair,dotProduct_smul,smul_eq_mul]; ring }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change skewPair (a+b) c = skewPair a c + skewPair b c
    simp [skewPair,add_dotProduct]
    ring
  map_smul' t a := by
    apply LinearMap.ext
    intro b
    change skewPair (t • a) b = t • skewPair a b
    simp [skewPair,smul_dotProduct,smul_eq_mul]
    ring

theorem skewLin_apply (a b : (I → K) × (I → K)) :
    skewLin a b = skewPair a b := rfl

/-- Nondegeneracy by testing a single coordinate on either side. -/
theorem skewLin_injective : Function.Injective
    (skewLin : ((I → K) × (I → K)) →ₗ[K] Module.Dual K ((I → K) × (I → K))) := by
  classical
  intro a b h
  apply Prod.ext
  · funext i
    have he := LinearMap.congr_fun h (0,Pi.single i (1 : K))
    simpa [skewLin_apply,skewPair,dotProduct_single] using he
  · funext i
    have he := LinearMap.congr_fun h (Pi.single i (1 : K),0)
    simpa [skewLin_apply,skewPair,dotProduct_single] using he

/-- Dimension inequality for mutually orthogonal subspaces under skewPair. -/
theorem skew_orth_dim (A B : Submodule K ((I → K) × (I → K)))
    (h : ∀ a ∈ A, ∀ b ∈ B, skewPair a b = 0) :
    Module.finrank K A + Module.finrank K B ≤ 2 * Fintype.card I := by
  have hle : A.map (skewLin : ((I → K) × (I → K)) →ₗ[K]
      Module.Dual K ((I → K) × (I → K))) ≤ B.dualAnnihilator := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hv
    apply (Submodule.mem_dualAnnihilator (skewLin a)).2
    exact fun b hb => h a ha b hb
  have hi := (Submodule.equivMapOfInjective _ skewLin_injective A).finrank_eq
  have hd := Submodule.finrank_mono hle
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at he
  omega

/-- Triple conductor agrees with the general conductor for the span of
the three specified multiplier words. -/
theorem tripleCond_eq_conductor_span (L : Submodule K (I → K)) (x y : I → K) :
    tripleCond L x y = conductor L (Submodule.span K ({1,x,y} : Set (I → K))) := by
  classical
  ext d
  constructor
  · intro hd
    change d ∈ L ∧ x*d ∈ L ∧ y*d ∈ L at hd
    change ∀ m ∈ Submodule.span K ({1,x,y} : Set (I → K)), m*d ∈ L
    intro m hm
    have hsub : ({1,x,y} : Set (I → K)) ⊆ L.comap (diagMul d) := by
      intro a ha
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      change d*a ∈ L
      rcases ha with rfl|rfl|rfl
      · simpa using hd.1
      · simpa [mul_comm] using hd.2.1
      · simpa [mul_comm] using hd.2.2
    have hm' := (Submodule.span_le.mpr hsub) hm
    change d*m ∈ L at hm'
    simpa [mul_comm] using hm'
  · intro hd
    change ∀ m ∈ Submodule.span K ({1,x,y} : Set (I → K)), m*d ∈ L at hd
    change d ∈ L ∧ x*d ∈ L ∧ y*d ∈ L
    refine ⟨?_,hd x (Submodule.subset_span (by simp)),
      hd y (Submodule.subset_span (by simp))⟩
    simpa using hd 1 (Submodule.subset_span (by simp))

private theorem dot_mul_move (x a b : I → K) :
    dotProduct (x*a) b = dotProduct a (x*b) := by
  simp only [dotProduct,Pi.mul_apply]
  congr 1
  funext i
  ring

private theorem dot_cross (x y a b : I → K) :
    dotProduct (x*a) (y*b) = dotProduct (y*a) (x*b) := by
  simp only [dotProduct,Pi.mul_apply]
  congr 1
  funext i
  ring

/-- The two difference-map ranges are orthogonal whenever coordinatewise
multiplication by 1,x,y is orthogonal between the original spaces. -/
theorem phi_skew_orth (N B : Submodule K (I → K)) (x y : I → K)
    (h : ∀ n ∈ N, ∀ b ∈ B,
      dotProduct n b = 0 ∧ dotProduct n (x*b) = 0 ∧ dotProduct n (y*b) = 0) :
    ∀ a ∈ (phi N x y).range, ∀ c ∈ (phi B x y).range, skewPair a c = 0 := by
  intro a ha c hc
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hc
  change dotProduct ((n.2.1 : I → K) - x*(n.1 : I → K))
      ((b.2.2 : I → K) - y*(b.1 : I → K)) -
    dotProduct ((n.2.2 : I → K) - y*(n.1 : I → K))
      ((b.2.1 : I → K) - x*(b.1 : I → K)) = 0
  simp only [sub_dotProduct,dotProduct_sub]
  rw [dot_mul_move x (n.1 : I → K) (b.2.2 : I → K),
    dot_mul_move y (n.1 : I → K) (b.2.1 : I → K),
    (h _ n.2.1.property _ b.2.2.property).1,
    (h _ n.2.1.property _ b.1.property).2.2,
    (h _ n.1.property _ b.2.2.property).2.1,
    (h _ n.2.2.property _ b.2.1.property).1,
    (h _ n.2.2.property _ b.1.property).2.1,
    (h _ n.1.property _ b.2.1.property).2.2,
    dot_cross x y]
  ring

/-- The exact two-conductor dimension inequality, for the three-word
multiplier span. This is the conductor counting lemma of Ivanov's proof. -/
theorem two_conductor_inequality (N B : Submodule K (I → K)) (x y : I → K)
    (h : ∀ n ∈ N, ∀ b ∈ B,
      dotProduct n b = 0 ∧ dotProduct n (x*b) = 0 ∧ dotProduct n (y*b) = 0) :
    3 * Module.finrank K N + 3 * Module.finrank K B ≤
      Module.finrank K (tripleCond N x y) +
        Module.finrank K (tripleCond B x y) + 2 * Fintype.card I := by
  have hn := phi_rank_equation N x y
  have hb := phi_rank_equation B x y
  have ho := skew_orth_dim (phi N x y).range (phi B x y).range
    (phi_skew_orth N B x y h)
  omega

#print axioms tripleCond_eq_conductor_span
#print axioms phi_skew_orth
#print axioms two_conductor_inequality
#print axioms condKerEquiv
#print axioms phi_rank_equation
#print axioms skewLin_injective
#print axioms skew_orth_dim
end M3Conductor
