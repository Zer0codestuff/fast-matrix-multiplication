import E6Saturation
/-! A rank-one matrix cannot lie in the saturated conductor annihilator:
the generic mask nozero property alone is sufficient. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem exists_nonzero_orthogonal_vector (eta : Q → K) (heta : eta ≠ 0)
    (hQ : 1 < Fintype.card Q) :
    ∃ s : Q → K, s ≠ 0 ∧ dotProduct s eta = 0 := by
  classical
  obtain ⟨q,hq⟩ := M3Pointcap.exists_nonzero_coord heta
  letI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ
  obtain ⟨r,hr⟩ := exists_ne q
  let s : Q → K := Pi.single r (eta q) - Pi.single q (eta r)
  refine ⟨s, ?_, ?_⟩
  · intro hh
    have he := congrFun hh r
    exact hq (by simpa [s,Pi.single_apply,hr] using he)
  · change dotProduct (Pi.single r (eta q) - Pi.single q (eta r)) eta = 0
    rw [sub_dotProduct,single_dotProduct,single_dotProduct]
    ring

theorem MatrixTape.beta_outer_dot (T : MatrixTape K P Q S I)
    (b : S → K) (s : Q → K) (i : I) :
    T.beta (Matrix.vecMulVec b s) i = dotProduct s ((T.V i).mulVec b) := by
  change (∑ x, ∑ y, b x * s y * T.V i y x) = _
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem MatrixTape.BrentExact.saturated_annihilator_no_outer [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (s : Q → K) (hs : s ≠ 0)
    (horth : dotProduct s eta = 0)
    (hcard : Fintype.card I = Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.conductorE eta))
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (a : S → K) (ha : a ≠ 0) (u : P → K) (hu : u ≠ 0) :
    ¬ (∀ C ∈ T.physicalE eta, tracePairLin C (Matrix.vecMulVec a u) = 0) := by
  intro hann
  have hzero : ∀ i, T.maskLin eta u i * T.beta (Matrix.vecMulVec a s) i = 0 := by
    intro i
    obtain ⟨l, hl⟩ := h.physicalQ_saturated_annihilator eta heta hcard _ hann i
    rw [T.physicalQ_outer] at hl
    have he := congrArg (dotProduct s) hl
    have hsmul (c : K) (v : Q → K) : dotProduct s (c • v) = c * dotProduct s v := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    rw [hsmul,hsmul,horth,mul_zero] at he
    rw [T.beta_outer_dot]
    exact he
  have he := hnz u hu _ hzero
  obtain ⟨x,hx⟩ := M3Pointcap.exists_nonzero_coord ha
  obtain ⟨y,hy⟩ := M3Pointcap.exists_nonzero_coord hs
  have hz := congrArg (fun B : Matrix S Q K => B x y) he
  change a x * s y = 0 at hz
  exact (mul_ne_zero hx hy) hz

#print axioms exists_nonzero_orthogonal_vector
#print axioms MatrixTape.beta_outer_dot
#print axioms MatrixTape.BrentExact.saturated_annihilator_no_outer
end M3Foundation
