import SecantCubic.QuantumDeFinetti

/-!
# A common subsequence for all truncations and all head lengths
-/
noncomputable section
namespace SecantCubic.QuantumDeFinetti
open Finset Matrix Filter Topology MeasureTheory
open scoped Classical ComplexOrder

theorem partial_trace_eq {I : Type} [Fintype I] {N b : ℕ} (hb : b ≤ N)
    (σ : Matrix (Fin N → I) (Fin N → I) ℂ) :
    (partialTrace hb σ).trace = σ.trace := by
  have he (n : ℕ) : kronMat (fun _ : Fin n => (1 : Matrix I I ℂ)) = 1 := by
    ext w v
    simp only [kronMat,Matrix.one_apply,prod_boole,mem_univ,forall_const,funext_iff]
  have ht := trace_partialTrace_mul_kron hb σ (fun _ => (1 : Matrix I I ℂ))
  simpa only [dite_eq_ite,ite_self,he,Matrix.mul_one] using ht

theorem entry_bound {I : Type} [Fintype I] (σ : Matrix I I ℂ)
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) (x y : I) : ‖σ x y‖ ≤ 1 := by
  have hm : (σ.submatrix (fun i : ↥(univ : Finset I) => i.val) Subtype.val).trace = 1 := by
    simp [Matrix.trace,Matrix.diag,← ht]
  let a := zeroPadSubState univ _ (hσ.submatrix Subtype.val) (by rw [hm]; simp)
  simpa [a,zeroPadSubState] using subState_norm_le_one a.2 x y

variable {α : Type} [Countable α] [DecidableEq α] {F : ℕ → Finset α} {N : ℕ → ℕ}

abbrev Word (F : ℕ → Finset α) (L b : ℕ) := Fin b → Option ↥(F L)

structure Nested (F : ℕ → Finset α) (N : ℕ → ℕ) where
  mono : Monotone F
  state : ∀ L j, Matrix (Word F L (N j)) (Word F L (N j)) ℂ
  psd : ∀ L j, (state L j).PosSemidef
  unit : ∀ L j, (state L j).trace = 1
  symmetric : ∀ L j (π : Equiv.Perm (Fin (N j))) w w',
    state L j (w ∘ π) (w' ∘ π) = state L j w w'
  consistent : ∀ {L L'} (h : L ≤ L') j b (hb : b ≤ N j) (w w' : Fin b → ↥(F L)),
    partialTrace hb (state L' j) (fun r => some ⟨(w r).1,mono h (w r).2⟩)
      (fun r => some ⟨(w' r).1,mono h (w' r).2⟩) =
    partialTrace hb (state L j) (fun r => some (w r)) (fun r => some (w' r))

namespace Nested
variable (S : Nested F N)

def entry (L b j : ℕ) (w w' : Word F L b) :=
  if hb : b ≤ N j then partialTrace hb (S.state L j) w w' else 0

omit [Countable α] [DecidableEq α] in
theorem bounded (L b j : ℕ) (w w' : Word F L b) : ‖S.entry L b j w w'‖ ≤ 1 := by
  unfold entry
  split
  · next hb =>
    exact entry_bound _ (partialTrace_posSemidef hb (S.psd L j))
      ((partial_trace_eq hb _).trans (S.unit L j)) w w'
  · simp

abbrev Coord (F : ℕ → Finset α) := (L : ℕ) × (b : ℕ) × Word F L b × Word F L b

theorem common (hp : Tendsto N atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (SubStateSpace α)), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      ∀ L b (w w' : Fin b → ↥(F L)), Tendsto
        (fun j => S.entry L b (φ j) (fun r => some (w r)) (fun r => some (w' r)))
        atTop (𝓝 (∫ A : SubStateSpace α, (∏ r, A.1 ((w r).1,(w' r).1)) ∂μ)) := by
  let x (j : ℕ) (a : Coord F) := S.entry a.1 a.2.1 j a.2.2.1 a.2.2.2
  have hc := isCompact_univ_pi (fun _ : Coord F => isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨y,_,φ,hφ,hy⟩ := hc.tendsto_subseq (x := x)
    (fun j a _ => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact S.bounded _ _ _ _ _))
  let ρ (L b : ℕ) : Matrix (Word F L b) (Word F L b) ℂ := fun w w' => y ⟨L,b,w,w'⟩
  have hl (L b) (w w' : Word F L b) :
      Tendsto (fun j => S.entry L b (φ j) w w') atTop (𝓝 (ρ L b w w')) :=
    tendsto_pi_nhds.mp hy ⟨L,b,w,w'⟩
  obtain ⟨μ,hμ,he⟩ := nested_quantum_de_finetti F S.mono (N ∘ φ) (hp.comp hφ.tendsto_atTop)
    (fun L j => S.state L (φ j)) (fun L j => S.psd L (φ j)) (fun L j => S.unit L (φ j))
    (fun L j => S.symmetric L (φ j)) ρ hl (by
      intro L L' h b w w'
      apply tendsto_nhds_unique (hl L' b _ _)
      refine (hl L b _ _).congr' ?_
      filter_upwards [(hp.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop b)] with j hj
      exact (show S.entry _ _ _ _ _ = _ by
        unfold entry
        rw [dite_eq_left (show b ≤ N (φ j) from hj),dite_eq_left (show b ≤ N (φ j) from hj),
          S.consistent h])
    )
  exact ⟨φ,μ,hφ,hμ,fun L b w w' => (he L b w w') ▸ hl L b _ _⟩


/-- One mixture controls every finite experiment. A test may combine
words of different lengths and use different finite alphabets. -/
def Represents (φ : ℕ → ℕ) (μ : Measure (SubStateSpace α)) : Prop :=
  ∀ L b (w w' : Fin b → ↥(F L)), Tendsto
    (fun j => S.entry L b (φ j) (fun r => some (w r)) (fun r => some (w' r)))
    atTop (𝓝 (∫ A : SubStateSpace α, (∏ r, A.1 ((w r).1,(w' r).1)) ∂μ))

structure Term (F : ℕ → Finset α) where
  level : ℕ
  size : ℕ
  left : Fin size → ↥(F level)
  right : Fin size → ↥(F level)
  coeff : ℂ

def Term.value (T : Term F) (x : SubStateSpace α) : ℝ :=
  (T.coeff * ∏ r, x.1 ((T.left r).1,(T.right r).1)).re

def observed (T : Term F) (j : ℕ) : ℝ :=
  (T.coeff * S.entry T.level T.size j (fun r => some (T.left r))
    (fun r => some (T.right r))).re

variable {φ : ℕ → ℕ} {μ : Measure (SubStateSpace α)} [IsProbabilityMeasure μ]
variable {S} {I : Type} [Fintype I]

omit [Countable α] [DecidableEq α] in
theorem Term.continuous_complex (T : Term F) :
    Continuous (fun x : SubStateSpace α => T.coeff * ∏ r, x.1 ((T.left r).1,(T.right r).1)) :=
  continuous_const.mul (continuous_finsetProd _ fun r _ =>
    (continuous_apply ((T.left r).1,(T.right r).1)).comp continuous_subtypeVal)

omit [Countable α] [DecidableEq α] in
theorem Term.continuous (T : Term F) : Continuous T.value :=
  Complex.continuous_re.comp T.continuous_complex

omit [Countable α] [DecidableEq α] in
theorem Represents.limit (H : S.Represents φ μ) (T : I → Term F) :
    Tendsto (fun j => ∑ i, S.observed (T i) (φ j)) atTop
      (𝓝 (∫ x, ∑ i, (T i).value x ∂μ)) := by
  rw [integral_finsetSum _ (fun i _ =>
    (T i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine tendsto_finsetSum _ fun i _ => ?_
  let V := T i
  have he := integral_re (μ := μ)
    (V.continuous_complex.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [integral_const_mul] at he
  have hh : (∫ x, (T i).value x ∂μ) =
      (V.coeff * ∫ x : SubStateSpace α, ∏ r, x.1 ((V.left r).1,(V.right r).1) ∂μ).re := he
  rw [hh]
  exact (Complex.continuous_re.tendsto _).comp ((H _ _ V.left V.right).const_mul V.coeff)

omit [Countable α] [DecidableEq α] in
theorem Represents.detect (H : S.Represents φ μ) (T : I → Term F)
    (hn : ∀ x, 0 ≤ ∑ i, (T i).value x) {x : SubStateSpace α} (hx : x ∈ topSupport μ)
    (hp : 0 < ∑ i, (T i).value x) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, η < ∑ i, S.observed (T i) (φ j) := by
  have he := integral_pos_of_support_point μ
    (continuous_finsetSum _ fun i _ => (T i).continuous) hn hx hp
  exact ⟨_,half_pos he,(H.limit T).eventually (lt_mem_nhds (half_lt_self he))⟩

omit [Countable α] [DecidableEq α] in
theorem Represents.vanish (H : S.Represents φ μ) (T : I → Term F)
    (hn : ∀ x, 0 ≤ ∑ i, (T i).value x)
    (hz : Tendsto (fun j => ∑ i, S.observed (T i) (φ j)) atTop (𝓝 0))
    {x : SubStateSpace α} (hx : x ∈ topSupport μ) :
    ∑ i, (T i).value x = 0 := by
  by_contra h
  obtain ⟨η,hη,he⟩ := H.detect T hn hx (lt_of_le_of_ne (hn x) (Ne.symm h))
  exact hη.not_ge (ge_of_tendsto hz (he.mono fun _ h' => h'.le))

end Nested
end SecantCubic.QuantumDeFinetti
