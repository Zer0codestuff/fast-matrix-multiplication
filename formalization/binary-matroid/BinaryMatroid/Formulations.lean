module

public import BinaryMatroid.Factorization
public import BinaryMatroid.Slack
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Lifts Module Set

variable {E X Y : Type} {q u r : ℕ}

inductive Kind | lp | sdp

/-- Equations are free. LP size counts inequalities and SDP size counts matrix order. -/
def Region (kind : Kind) (q : ℕ) (P : Set (Word ℝ u)) : Prop :=
  ∃ L : AffineSubspace ℝ (Word ℝ u), match kind with
  | .lp => ∃ s : Fin q → (Word ℝ u →ᵃ[ℝ] ℝ), P = polyhedron L s
  | .sdp => ∃ G : Word ℝ u →ᵃ[ℝ] Matrix (Fin q) (Fin q) ℝ, P = spectrahedron L G

def rankMin (M : Matrix X Y ℝ) :=
  min ((nonnegRank M).toNat : ℝ) (((psdRank M).toNat : ℝ)^2)

theorem lp_factorization {M : Matrix X Y ℝ} {L : AffineSubspace ℝ (Word ℝ u)}
    {s : Fin q → (Word ℝ u →ᵃ[ℝ] ℝ)} {p : Y → Word ℝ u} {w : X → (Word ℝ u →ᵃ[ℝ] ℝ)}
    (hf : IsLPFormulation M L s p w) : nonnegRank M ≤ ↑(q+1) := by
  apply (Proof.nonnegRank_le_lpRank_add_one M).trans
  simpa using add_le_add_left hf.lpRank_le (1 : ℕ∞)

theorem sdp_factorization {M : Matrix X Y ℝ} {L : AffineSubspace ℝ (Word ℝ u)}
    {G : Word ℝ u →ᵃ[ℝ] Matrix (Fin q) (Fin q) ℝ} {p : Y → Word ℝ u}
    {w : X → (Word ℝ u →ᵃ[ℝ] ℝ)}
    (hf : IsSDPFormulation M L G p w) : psdRank M ≤ ↑(q+1) := by
  apply (Proof.psdRank_le_sdpRank_add_one M).trans
  simpa using add_le_add_left hf.sdpRank_le (1 : ℕ∞)

theorem region_rank {kind : Kind} (M : Matrix X Y ℝ)
    {P : Set (Word ℝ u)} (hr : Region kind q P) (p : Y → Word ℝ u)
    (w : X → (Word ℝ u →ᵃ[ℝ] ℝ)) (hp : ∀ y, p y ∈ P)
    (hw : ∀ x, ∀ z ∈ P, 0 ≤ w x z) (he : ∀ x y, w x (p y) = M x y) :
    rankMin M ≤ ((q : ℝ)+1)^2 := by
  obtain ⟨L,hL⟩ := hr
  cases kind with
  | lp =>
    obtain ⟨s,rfl⟩ := hL
    have e := lp_factorization (show IsLPFormulation M L s p w from ⟨hp,hw,he⟩)
    have h : ((nonnegRank M).toNat : ℝ) ≤ q+1 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast e
    exact (min_le_left _ _).trans (h.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) q]))
  | sdp =>
    obtain ⟨G,rfl⟩ := hL
    have e := sdp_factorization (show IsSDPFormulation M L G p w from ⟨hp,hw,he⟩)
    have h : ((psdRank M).toNat : ℝ) ≤ q+1 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast e
    exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) h _)

/-- One common lift, exact values on all solutions and a guarantee on every feasible point. -/
def Formulates (kind : Kind) (q : ℕ) (M : Representation E r) (bases : Bool)
    (o : Objective) : Prop :=
  ∃ (u : ℕ) (P : Set (Word ℝ u)), Region kind q P ∧
    ∃ (p : {S // feasible M bases S} → Word ℝ u) (w : Set E → (Word ℝ u →ᵃ[ℝ] ℝ)),
      (∀ S, p S ∈ P) ∧ (∀ X S, w X (p S) = o.value X S.val) ∧
      ∀ X opt, Optimal M bases o X opt → ∀ z ∈ P, w X z ≤ o.bound opt

theorem selected_rank {kind : Kind} {M : Representation E r} {bases : Bool} {o : Objective}
    (hf : Formulates kind q M bases o) (xs : X → Set E) (ys : Y → Set E)
    (hy : ∀ y, feasible M bases (ys y)) (opt scale : ℝ) (hs : 0 < scale)
    (ho : ∀ x, Optimal M bases o (xs x) opt) (N : Matrix X Y ℝ)
    (he : ∀ x y, (o.bound opt - o.value (xs x) (ys y))/scale = N x y) :
    rankMin N ≤ ((q : ℝ)+1)^2 := by
  obtain ⟨u,P,hr,p,w,hp,hw,hb⟩ := hf
  let f (x : X) := scale⁻¹ • (AffineMap.const ℝ (Word ℝ u) (o.bound opt) - w (xs x))
  refine region_rank N hr (fun y => p ⟨ys y,hy y⟩) f (fun y => hp _) ?_ ?_
  · intro x z hz
    exact mul_nonneg (inv_nonneg.mpr hs.le) (sub_nonneg.mpr (hb _ _ (ho x) z hz))
  · intro x y
    change scale⁻¹ * (o.bound opt - w (xs x) (p ⟨ys y,hy y⟩)) = _
    rw [hw,← div_eq_inv_mul]
    exact he x y

open scoped Classical in
def vertex (S : Set E) : E → ℝ := fun e => if e ∈ S then 1 else 0

def polytope (M : Representation E r) (bases : Bool) :=
  convexHull ℝ (Set.range fun S : {S // feasible M bases S} => vertex S.val)

def Extension (kind : Kind) (q : ℕ) (M : Representation E r) (bases : Bool) :=
  ∃ (u : ℕ) (P : Set (Word ℝ u)), Region kind q P ∧
    ∃ π : Word ℝ u →ᵃ[ℝ] (E → ℝ), π '' P = polytope M bases

variable [Finite E]

def weight (X : Set E) : (E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ X.toFinite.toFinset, LinearMap.proj e

theorem weight_vertex (X S : Set E) :
    weight X (vertex S) = (Objective.max 1).value X S := by
  classical
  simp only [weight, LinearMap.sum_apply, LinearMap.proj_apply, vertex, Finset.sum_boole,
    Objective.value]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [and_comm]

theorem extension_formulates {kind : Kind} {M : Representation E r} {bases : Bool}
    (he : Extension kind q M bases) : Formulates kind q M bases (.max 1) := by
  obtain ⟨u,P,hr,π,hπ⟩ := he
  have h : ∀ S : {S // feasible M bases S}, ∃ z ∈ P, π z = vertex S.val := by
    intro S
    change vertex S.val ∈ π '' P
    rw [hπ]
    exact subset_convexHull ℝ _ ⟨S,rfl⟩
  choose p hp ep using h
  refine ⟨u,P,hr,p,(fun X => (weight X).toAffineMap.comp π),hp,?_,?_⟩
  · intro X S
    change weight X (π (p S)) = _
    rw [ep,weight_vertex]
  · intro X opt ho z hz
    have hm : π z ∈ polytope M bases := hπ ▸ (show π z ∈ π '' P from ⟨z,hz,rfl⟩)
    change weight X (π z) ≤ 1 * opt
    rw [one_mul]
    refine convexHull_min ?_ (convex_halfSpace_le (weight X).isLinear opt) hm
    rintro _ ⟨S,rfl⟩
    change weight X (vertex S.val) ≤ opt
    rw [weight_vertex]
    exact ho.2 S.val S.property

end BinaryMatroid
