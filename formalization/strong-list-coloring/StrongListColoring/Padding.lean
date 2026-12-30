module
public import StrongListColoring.Clique

/-! Vertical parallel brackets use only the bottom layer of the filtration.
Each unused second-copy vertex starts with degree zero. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K] {p : ℕ} [Fact p.Prime]

def inc (u v : V) (d : V → ℕ) (k : ℕ) := fun i =>
  d i + if i = u ∨ i = v then k else 0

theorem inc_succ {u v : V} (huv : u ≠ v) (d : V → ℕ) (k : ℕ) :
    inc u v d (k+1) = raise u v (inc u v d k) := by
  ext i
  by_cases h : i = u
  · subst i; simp [inc,raise,bump,huv,add_assoc]
  by_cases g : i = v
  · subst i; simp [inc,raise,bump,huv.symm,add_assoc]
  simp [inc,raise,bump,h,g]

theorem Bounded.vertical {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Bounded d f) (k : ℕ) : Bounded (inc u v d k) (D K u v ^ k * f) := by
  induction k with
  | zero => simpa [show inc u v d 0 = d by ext; simp [inc]] using hf
  | succ k ih =>
    rw [inc_succ huv, pow_succ', mul_assoc]
    exact ih.timesD u v

theorem vertical_survives {u v : V} (huv : u ≠ v) {d : V → ℕ} (hv : d v = 0)
    {f : MvPolynomial V (ZMod p)} (hf : Bounded d f) (hn : ¬ Difference d f)
    (k : ℕ) (hk : d u + k + 1 < p) :
    ¬ Difference (inc u v d k) (D (ZMod p) u v ^ k * f) := by
  induction k with
  | zero => simpa [show inc u v d 0 = d by ext; simp [inc]] using hn
  | succ k ih =>
    intro h
    rw [inc_succ huv, pow_succ', mul_assoc] at h
    have hh := h.omega
    change Difference (inc u v d k) (T u v (inc u v d k u) (inc u v d k v)
      (D (ZMod p) u v ^ k * f)) at hh
    rw [show inc u v d k u = d u + k by simp [inc],
      show inc u v d k v = d v + k by simp [inc], filtration huv,
      omega_boundary hf (Or.inr hv), mul_zero, add_zero] at hh
    have hc : eigen (ZMod p) (d u) (d v) k ≠ 0 := by
      rw [eigen, Nat.cast_mul]
      exact mul_ne_zero (cast_pos_ne_zero (by omega) (by omega))
        (cast_pos_ne_zero (by omega) (by omega))
    have hg := hh.scale (eigen (ZMod p) (d u) (d v) k)⁻¹
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hg
    exact ih (by omega) hg

def paddedDegrees (d : V ⊕ V → ℕ) (m : ℕ) (s : Finset V) : V ⊕ V → ℕ :=
  Sum.elim (fun i => if i ∈ s then m else d (.inl i))
    (fun i => if i ∈ s then m - d (.inl i) else 0)

def verticals (K : Type*) [Field K] (d : V ⊕ V → ℕ) (m : ℕ) (s : Finset V) :
    MvPolynomial (V ⊕ V) K :=
  ∏ i ∈ s, D K (.inl i) (.inr i) ^ (m - d (.inl i))

theorem padPairs {d : V ⊕ V → ℕ} (hL : ∀ i, d (.inl i) ≤ p-2) (hR : ∀ i, d (.inr i) = 0)
    {f : MvPolynomial (V ⊕ V) (ZMod p)} (hf : Bounded d f) (hn : ¬ Difference d f)
    (s : Finset V) :
    Bounded (paddedDegrees d (p-2) s) (verticals (ZMod p) d (p-2) s * f) ∧
    ¬ Difference (paddedDegrees d (p-2) s) (verticals (ZMod p) d (p-2) s * f) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : paddedDegrees d (p-2) ∅ = d := by
      ext (i | i) <;> simp [paddedDegrees, hR]
    rw [he, verticals, prod_empty, one_mul]
    exact ⟨hf,hn⟩
  | @insert i s hi ih =>
    let k := p-2-d (.inl i)
    have he : paddedDegrees d (p-2) (insert i s) =
        inc (.inl i) (.inr i) (paddedDegrees d (p-2) s) k := by
      ext (j | j) <;> by_cases hj : j = i
      · subst j; simp [paddedDegrees, inc, hi, k, Nat.add_sub_of_le (hL i)]
      · simp [paddedDegrees, inc, hj]
      · subst j; simp [paddedDegrees, inc, hi, k]
      · simp [paddedDegrees, inc, hj]
    have hk : paddedDegrees d (p-2) s (.inl i) + k + 1 < p := by
      have hp := (Fact.out : p.Prime).two_le
      have := hL i
      simp only [paddedDegrees, Sum.elim_inl, ite_eq_right hi, k]
      omega
    rw [he, verticals, prod_insert hi, mul_assoc]
    exact ⟨ih.1.vertical Sum.inl_ne_inr k, vertical_survives Sum.inl_ne_inr
      (by simp [paddedDegrees, hi]) ih.1 ih.2 k hk⟩

theorem paddedCoefficient {B : Type*} [Fintype B] {n : ℕ} (hp : 2 < p) (hn : n+1 = p)
    {d : (B × Fin n) ⊕ (B × Fin n) → ℕ}
    (hL : ∀ i, d (.inl i) ≤ p-2) (hR : ∀ i, d (.inr i) = 0)
    {f : MvPolynomial ((B × Fin n) ⊕ (B × Fin n)) (ZMod p)} (hf : Bounded d f)
    (hi : shift 1 f = f) (h : ¬ Difference d f) :
    ∃ t, ((verticals (ZMod p) d (p-2) univ * f) *
      cliques (ZMod p) B (B × Fin n) n).coeff t ≠ 0 ∧ ∀ i, t (.inl i) = p-2 := by
  obtain ⟨hb, hg⟩ := padPairs hL hR hf h univ
  have hd : ∀ i, paddedDegrees d (p-2) univ i < p := by
    rintro (i | i) <;> simp [paddedDegrees] <;> omega
  obtain ⟨t,ht,ht',_⟩ := cliqueCoefficient hp hn hd (by simp [paddedDegrees])
    hb (by simp [verticals,hi]) hg
  exact ⟨t,ht,ht'⟩

end StrongListColoring
