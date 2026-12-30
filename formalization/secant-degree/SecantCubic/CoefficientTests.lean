import SecantCubic.PureSector

/-!
# From finite coefficient tests to pointwise marginal identities
-/
noncomputable section
namespace SecantCubic.QuantumDeFinetti
open Finset Matrix Filter Topology MeasureTheory
open scoped Classical ComplexOrder ENNReal

variable {α : Type} {μ : Measure (SubStateSpace α)} [IsProbabilityMeasure μ]

theorem ae_zero_of_mean {f : ℕ → SubStateSpace α → ℝ}
    (hc : ∀ n, Continuous (f n)) (hn : ∀ n x, 0 ≤ f n x)
    (hz : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, Tendsto (fun n => f n x) atTop (𝓝 a) → a = 0 := by
  let g (n : ℕ) (x : SubStateSpace α) := ENNReal.ofReal (f n x)
  have hm (n : ℕ) : Measurable (g n) := (hc n).measurable.ennreal_ofReal
  have ht : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hz
    rw [ENNReal.ofReal_zero] at h
    exact h.congr (fun n => ofReal_integral_eq_lintegral_ofReal
      ((hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all μ (hn n)))
  have he := lintegral_liminf_le (μ := μ) (u := atTop) hm
  rw [ht.liminf_eq] at he
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hm)).mp (le_bot_iff.mp he)] with x hx
  intro a ha
  have h : ENNReal.ofReal a = 0 := (ENNReal.tendsto_ofReal ha).liminf_eq.symm.trans hx
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h)
    (ge_of_tendsto ha (Eventually.of_forall fun n => hn n x))

namespace Source
variable {M : ℕ → ℕ} (D : ∀ j, Source α (M j))

/-- `none` is the constant coordinate, used for centering. -/
abbrev Coord (α : Type) := Option (α × α)

def eval (x : SubStateSpace α) : Coord α → ℂ
  | none => 1
  | some (a,b) => x.val (a,b)

def joint (j : ℕ) : Coord α → Coord α → ℂ
  | none, none => 1
  | some (a,b), none => sample D j ![a] ![b]
  | none, some (c,d) => sample D j ![d] ![c]
  | some (a,b), some (c,d) => sample D j ![a,d] ![b,c]

variable {D} {φ : ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
theorem Law.single (H : Law D φ μ) (a b : α) :
    Tendsto (fun j => sample D (φ j) ![a] ![b]) atTop
      (𝓝 (∫ x : SubStateSpace α, x.val (a,b) ∂μ)) := by
  simpa using H 1 ![a] ![b]

theorem Law.joint_limit (H : Law D φ μ) (a z : Coord α) :
    Tendsto (fun j => joint D (φ j) a z) atTop
      (𝓝 (∫ x, eval x a * star (eval x z) ∂μ)) := by
  rcases a with _|⟨a,b⟩ <;> rcases z with _|⟨c,d⟩ <;> simp only
    [joint,eval,Kernel.herm,star_one,mul_one,one_mul]
  · simp
  · exact H.single d c
  · exact H.single a b
  · exact H.two a b d c

structure Probe (α I : Type) where
  coord : I → Coord α
  weight : I → ℂ

namespace Probe
variable {I : Type} [Fintype I] (P : Probe α I)

def value (x : SubStateSpace α) := ∑ i, P.weight i * eval x (P.coord i)

def noise (D : ∀ j, Source α (M j)) (j : ℕ) :=
  (∑ i, ∑ k, (P.weight i * star (P.weight k)) * joint D j (P.coord i) (P.coord k)).re

theorem continuous_eval (a : Coord α) : Continuous (fun x : SubStateSpace α => eval x a) := by
  rcases a with _|⟨a,b⟩
  · exact continuous_const
  · exact Kernel.cont a b

theorem continuous : Continuous P.value :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval (P.coord i))

theorem noise_limit (H : Law D φ μ) :
    Tendsto (fun j => P.noise D (φ j)) atTop (𝓝 (∫ x, ‖P.value x‖ ^ 2 ∂μ)) := by
  let t (i k : I) (x : SubStateSpace α) := (P.weight i * star (P.weight k)) *
    (eval x (P.coord i) * star (eval x (P.coord k)))
  have ht (i k) : Integrable (t i k) μ :=
    (Continuous.mul continuous_const ((continuous_eval _).mul
      (continuous_eval _).star)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : SubStateSpace α) : (∑ i, ∑ k, t i k x).re = ‖P.value x‖ ^ 2 := by
    have hh : (∑ i, ∑ k, t i k x) = P.value x * star (P.value x) := by
      simp only [value,star_sum,star_mul,Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by unfold t; ring
    rw [hh,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have hr : (∫ x, ‖P.value x‖ ^ 2 ∂μ) = (∑ i, ∑ k, ∫ x, t i k x ∂μ).re := by
    simp_rw [← he]
    have hi i : Integrable (fun x => ∑ k, t i k x) μ := integrable_finsetSum _ (fun k _ => ht i k)
    have h : Integrable (fun x => ∑ i, ∑ k, t i k x) μ :=
      integrable_finsetSum _ (fun i _ => hi i)
    refine (integral_re h).trans (congrArg Complex.re ?_)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => ht i k)
  rw [hr]
  apply (Complex.continuous_re.tendsto _).comp
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
  unfold t
  rw [integral_const_mul]
  exact (H.joint_limit _ _).const_mul _


/-- First take large systems with the cutoff fixed. Only then increase
the cutoff. There is no uniformity requirement in the system size. -/
def Small {I : ℕ → Type} [∀ L, Fintype (I L)] (T : ∀ L, Probe α (I L))
    (D : ∀ j, Source α (M j)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ᶠ j in atTop, (T L).noise D j ≤ ε

theorem force {J : ℕ → Type} [∀ L, Fintype (J L)] {T : ∀ L, Probe α (J L)}
    (H : Law D φ μ) (hφ : StrictMono φ) (h : Small T D) :
    ∀ᵐ x ∂μ, ∀ a : ℂ, Tendsto (fun L => (T L).value x) atTop (𝓝 a) → a = 0 := by
  have hz : Tendsto (fun L => ∫ x, ‖(T L).value x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun L =>
      hb.trans_le (integral_nonneg fun _ => sq_nonneg _),fun b hb => ?_⟩
    filter_upwards [h (b / 2) (half_pos hb)] with L hL
    exact (le_of_tendsto ((T L).noise_limit H) (hφ.tendsto_atTop.eventually hL)).trans_lt
      (half_lt_self hb)
  filter_upwards [ae_zero_of_mean (fun L => (T L).continuous.norm.pow 2)
    (fun _ _ => sq_nonneg _) hz] with x hx
  intro a ha
  simpa using hx _ (ha.norm.pow 2)

end Probe
end Source
end SecantCubic.QuantumDeFinetti
