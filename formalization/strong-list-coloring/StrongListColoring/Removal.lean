module
public import StrongListColoring.Inverse
public import StrongListColoring.Coloring

/-! A bracket product survives in the quotient by simultaneous cyclic differences. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open MvPolynomial Finset
open scoped Classical
variable {K V E : Type*} [Field K]

/-- A simultaneous translation difference with a degree-bounded primitive. -/
def Difference (d : V → ℕ) (f : MvPolynomial V K) : Prop :=
  ∃ q, Bounded d q ∧ shift 1 q - q = f

theorem Difference.add {d : V → ℕ} {f g : MvPolynomial V K}
    (hf : Difference d f) (hg : Difference d g) : Difference d (f+g) := by
  obtain ⟨q,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hg
  exact ⟨q+r, hq.add hr, by rw [map_add]; ring⟩

theorem Difference.sub {d : V → ℕ} {f g : MvPolynomial V K}
    (hf : Difference d f) (hg : Difference d g) : Difference d (f-g) := by
  obtain ⟨q,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hg
  exact ⟨q-r, hq.sub hr, by rw [map_sub]; ring⟩

theorem Difference.scale {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Difference d f) (c : K) : Difference d (C c * f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  exact ⟨C c * q, hq.const_mul _, by rw [map_mul, shift_C, mul_sub]⟩

theorem Difference.timesD {d : V → ℕ} {f : MvPolynomial V K}
    (hf : Difference d f) (u v : V) : Difference (raise u v d) (D K u v * f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  exact ⟨D K u v * q, hq.timesD u v, by rw [map_mul, shift_D, mul_sub]⟩

theorem Difference.omega {d : V → ℕ} {u v : V} {f : MvPolynomial V K}
    (hf : Difference (raise u v d) f) : Difference d (Ω u v (d u + 1) (d v + 1) f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  exact ⟨_, hq.omega, by rw [shift_omega, omega_sub]⟩

theorem Difference.polynomial {d : V → ℕ} {u v : V} {f : MvPolynomial V K}
    {B : MvPolynomial V K → MvPolynomial V K}
    (hf : Difference d f) (hB : PolynomialIn (T u v (d u) (d v)) B) : Difference d (B f) := by
  induction hB with
  | id => exact hf
  | sub _ _ hg hh => exact hg.sub hh
  | scale c _ hg => exact hg.scale c
  | step _ hg => exact (hg.timesD u v).omega

variable {p : ℕ} [Fact p.Prime]

theorem removeEdge {u v : V} (huv : u ≠ v) {d : V → ℕ} (hp : d u + d v + 2 < p)
    {f : MvPolynomial V (ZMod p)} (hf : Bounded d f) (h : Difference (raise u v d) (M u v f)) :
    Difference d f := by
  obtain ⟨B,hB,hleft⟩ := polynomialInverse huv d hp
  have ht : Difference d (T u v (d u) (d v) f) := h.omega
  exact (hleft f hf).1 ▸ ht.polynomial hB

theorem one_survives : ¬ Difference (0 : V → ℕ) (1 : MvPolynomial V K) := by
  rintro ⟨q,hq,h⟩
  have hc : q = C (q.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    have hn : m ∉ q.support := fun hmem => hm (Finsupp.ext fun i =>
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hmem).trans (hq i)))
    rw [notMem_support_iff.mp hn, coeff_C_of_ne_zero hm]
  rw [hc, shift_C, sub_self] at h
  exact zero_ne_one h

def degrees (s : Finset E) (F : E → V × V) (x : V) :=
  outDeg s F x + inDeg s F x

theorem degrees_insert (s : Finset E) (F : E → V × V) {e : E} (he : e ∉ s) :
    degrees (insert e s) F = raise (F e).1 (F e).2 (degrees s F) := by
  funext i
  simp [degrees, outDeg, inDeg, counts, sum_insert he, Finsupp.single_apply, raise, bump]
  omega

theorem graphProduct_survives (s : Finset E) (F : E → V × V)
    (hloop : ∀ e ∈ s, (F e).1 ≠ (F e).2)
    (hore : ∀ e ∈ s, degrees s F (F e).1 + degrees s F (F e).2 < p) :
    Bounded (degrees s F) (graphPoly (ZMod p) s F) ∧
    shift 1 (graphPoly (ZMod p) s F) = graphPoly (ZMod p) s F ∧
    ¬ Difference (degrees s F) (graphPoly (ZMod p) s F) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : degrees ∅ F = 0 := by ext; simp [degrees, outDeg, inDeg, counts]
    rw [h, graphPoly, prod_empty]
    exact ⟨fun i => by simp, map_one _, one_survives⟩
  | @insert e s he ih =>
    have hne := hloop e (mem_insert_self ..)
    rw [degrees_insert s F he] at hore ⊢
    obtain ⟨hb, hi, hn⟩ := ih (fun i h => hloop i (mem_insert_of_mem h))
      (fun i h => by
        have hle := hore i (mem_insert_of_mem h)
        simp only [raise, bump] at hle
        omega)
    have hp : degrees s F (F e).1 + degrees s F (F e).2 + 2 < p := by
      have hh := hore e (mem_insert_self ..)
      simp [raise, bump, hne, hne.symm] at hh
      omega
    have hg : graphPoly (ZMod p) (insert e s) F =
        D (ZMod p) (F e).1 (F e).2 * graphPoly (ZMod p) s F := prod_insert he
    rw [hg]
    exact ⟨hb.timesD _ _, by rw [map_mul, shift_D, hi], fun h => hn (removeEdge hne hp hb h)⟩

end StrongListColoring
