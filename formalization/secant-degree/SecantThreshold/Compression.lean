import SecantThreshold.Generic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace SecantThreshold
open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

/-- Orthogonal range projection constructed with a full-column-rank factor. -/
theorem range_projection (A : Matrix I J ℂ) :
    ∃ P : Matrix I I ℂ, Pᴴ = P ∧ P * P = P ∧ P.trace = A.rank ∧ P * A = A := by
  obtain ⟨K,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ A.col
  let := Fintype.ofInjective f hf
  let C := A.submatrix id f
  let G := Cᴴ * C
  have rg : G.rank = Fintype.card K := by
    rw [show G = Cᴴ * C from rfl, rank_conjTranspose_mul_self, ← finrank_span_range_col]
    exact finrank_span_eq_card hi
  have unit : IsUnit G.det :=
    (G.isUnit_iff_isUnit_det).mp (mulVec_surjective_iff_isUnit.mp
      (mulVec_surjective_iff_rank_eq_card.mpr rg))
  let P := C * G⁻¹ * Cᴴ
  have pc : P * C = C := by
    unfold P
    rw [ Matrix.mul_assoc, show Cᴴ * C = G from rfl,
      Matrix.mul_assoc, nonsing_inv_mul _ unit, Matrix.mul_one]
  refine ⟨P,?_,?_,?_,?_⟩
  · have gg : Gᴴ = G := by simp [G]
    simp [P,conjTranspose_nonsing_inv,gg, Matrix.mul_assoc]
  · change P * (C * G⁻¹ * Cᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,pc]
  · unfold P
    rw [trace_mul_cycle, show Cᴴ * C = G from rfl, mul_nonsing_inv _ unit, trace_one,
      ← A.finrank_span_range_col, ← hs, finrank_span_eq_card hi]
  · ext i j
    have mem : A.col j ∈ C.mulVecLin.range := by
      rw [range_mulVecLin]
      change _ ∈ Submodule.span ℂ (Set.range (A.col ∘ f))
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨v,hv⟩ := mem
    rw [mulVecLin_apply] at hv
    have eq : P *ᵥ A.col j = A.col j := by rw [← hv,mulVec_mulVec,pc]
    exact congrFun eq i

private theorem trace_cap [DecidableEq I] (D P : Matrix I I ℂ) {m : ℝ} (hd : D ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (hP : Pᴴ = P) (hPP : P * P = P) : (P * D).trace ≤ (m : ℂ) * P.trace := by
  have hi := ((Matrix.le_iff.mp hd).mul_mul_conjTranspose_same P).trace_nonneg
  rw [hP,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hPP,
    trace_sub,trace_smul,smul_eq_mul,trace_mul_cycle,hPP,sub_nonneg] at hi
  exact hi

private theorem frobenius_split [DecidableEq I] [DecidableEq J] (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hp : Pᴴ = P) (hp2 : P * P = P) (hq : Qᴴ = Q) (hq2 : Q * Q = Q)
    (B : Matrix I J ℂ) (h : (1 - P) * B * (1 - Q) = 0) :
    (B * Bᴴ).trace ≤ (P * (B * Bᴴ)).trace + (Q * (Bᴴ * B)).trace := by
  have hi := (posSemidef_conjTranspose_mul_self (P * B * Q)ᴴ).trace_nonneg
  rw [conjTranspose_conjTranspose] at hi
  rw [conjTranspose_mul,conjTranspose_mul,hp,hq,← Matrix.mul_assoc (P * B * Q) Q,
    Matrix.mul_assoc _ Q Q, hq2,← Matrix.mul_assoc _ Bᴴ, trace_mul_cycle,
    ← Matrix.mul_assoc P (P * B) Q, ← Matrix.mul_assoc P P B, hp2] at hi
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul] at h
  have he : B = P * B + B * Q - P * B * Q := by
    rw [sub_eq_zero] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have et := congrArg (fun T => (T * Bᴴ).trace) he
  rw [Matrix.sub_mul,Matrix.add_mul,trace_sub,trace_add,Matrix.mul_assoc P B Bᴴ,
    trace_mul_cycle B Q Bᴴ, trace_mul_comm (Bᴴ * B) Q] at et
  exact et.le.trans (sub_le_self _ hi)

set_option maxHeartbeats 600000 in
theorem compression_trace [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ) (T : E → Matrix I J ℂ) (m : ℝ)
    (hl : ∑ l, T l * (T l)ᴴ ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (hr : ∑ l, (T l)ᴴ * T l ≤ (m : ℂ) • (1 : Matrix J J ℂ))
    (hm : ∀ l, ∀ t : ℂ, (A + t • T l).rank ≤ A.rank) :
    (∑ l, T l * (T l)ᴴ).trace.re ≤ 2*m*A.rank := by
  obtain ⟨P,hp,hp2,pt,pa⟩ := range_projection A
  obtain ⟨Q,hq,hq2,qt,qa⟩ := range_projection Aᴴ
  have aq : A * Q = A := by simpa [hq] using congrArg Matrix.conjTranspose qa
  have hc (l) : (1 - P) * T l * (1 - Q) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let x := (1 - Q) *ᵥ Pi.single i (1 : ℂ)
    have hx : A *ᵥ x = 0 := by
      unfold x
      rw [mulVec_mulVec, Matrix.mul_sub,Matrix.mul_one,aq,sub_self,zero_mulVec]
    obtain ⟨y,hy⟩ := maximal_compression A (T l) (hm l) x hx
    rw [mulVecLin_apply] at hy
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec,
        Matrix.sub_mul,Matrix.one_mul,pa,sub_self, zero_mulVec,zero_mulVec]
  have hi := sum_le_sum (s := univ) (fun l _ =>
    frobenius_split P Q hp hp2 hq hq2 (T l) (hc l))
  rw [sum_add_distrib, ← trace_sum, ← trace_sum, ← trace_sum, ← Matrix.mul_sum,
    ← Matrix.mul_sum] at hi
  have le := hi.trans (add_le_add (trace_cap _ _ hl hp hp2) (trace_cap _ _ hr hq hq2))
  rw [pt, qt,rank_conjTranspose] at le
  have := (Complex.le_def.mp le).1
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,zero_mul,sub_zero] at this
  linarith only [this]

def density (S : E → Matrix I I ℂ) := ∑ e, S e * (S e)ᴴ

theorem skew_dual_cap [DecidableEq I] (S : E → Matrix I I ℂ) (m : ℝ)
    (hs : ∀ l, (S l)ᵀ = -S l)
    (h : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ)) :
    ∑ e, (S e)ᴴ * S e ≤ (m : ℂ) • (1 : Matrix I I ℂ) := by
  have eq (e) : (S e * (S e)ᴴ)ᵀ = (S e)ᴴ * S e := by
    rw [transpose_mul, Matrix.conjTranspose_transpose, ← Matrix.transpose_conjTranspose, hs,
      conjTranspose_neg, Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hi := (Matrix.le_iff.mp h).transpose
  rw [Matrix.le_iff]
  simpa only [density,transpose_sub,transpose_smul,transpose_one,transpose_sum,eq] using hi

private theorem restricted_left (S : E → Matrix I I ℂ) (s : Finset I) :
    ∑ l, restrictRows (S l) s * (restrictRows (S l) s)ᴴ =
      (density S).submatrix (fun i : s => i.val) (fun i : s => i.val) := by
  ext i j
  simp [density,restrictRows,Matrix.sum_apply,Matrix.mul_apply]

private theorem restricted_right (B : Matrix I I ℂ) (s : Finset I) :
    (restrictRows B s)ᴴ * restrictRows B s ≤ Bᴴ * B := by
  have eq : Bᴴ * B - (restrictRows B s)ᴴ * restrictRows B s =
      (restrictRows B sᶜ)ᴴ * restrictRows B sᶜ := by
    ext i j
    rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,sub_eq_iff_eq_add,
        add_comm,← sum_add_sum_compl s (fun k => Bᴴ i k * B k j)]
    simp only [restrictRows,conjTranspose_apply,submatrix_apply,id_eq]
    rw [← sum_attach s,← sum_attach sᶜ]
    rfl
  rw [Matrix.le_iff,eq]
  exact posSemidef_conjTranspose_mul_self _

/-- Equation (12) for every row subset at which the pencil is maximal. -/
theorem prefix_bound [DecidableEq I] (S : E → Matrix I I ℂ) (m : ℝ)
    (hs : ∀ l, (S l)ᵀ = -S l)
    (hd : density S ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (s : Finset I) (z : E → ℂ)
    (hz : ∀ y, (restrictRows (pencil S y) s).rank ≤ (restrictRows (pencil S z) s).rank) :
    ∑ i ∈ s, ((density S) i i).re ≤ 2*m*(restrictRows (pencil S z) s).rank := by
  let T (l : E) := restrictRows (S l) s
  have hl : ∑ l, T l * (T l)ᴴ ≤ (m : ℂ) • (1 : Matrix s s ℂ) := by
    unfold T
    rw [restricted_left,Matrix.le_iff]
    have h := (Matrix.le_iff.mp hd).submatrix (fun i : s => i.val)
    have one : ((m : ℂ) • (1 : Matrix I I ℂ)).submatrix (fun i : s => i.val)
        (fun i : s => i.val) = (m : ℂ) • (1 : Matrix s s ℂ) := by
      ext i j
      simp [Matrix.one_apply]
    rw [← one]
    exact h
  have hr := le_trans (sum_le_sum (s := univ) (fun l _ => restricted_right (S l) s))
    (skew_dual_cap S m hs hd)
  have he (l) (t : ℂ) :
      restrictRows (pencil S z) s + t • T l = restrictRows (pencil S (z + Pi.single l t)) s := by
    have e : pencil S (z + Pi.single l t) = pencil S z + t • S l := by
      simp [pencil, add_smul, sum_add_distrib, Pi.single_apply, ite_smul]
    rw [e]
    rfl
  have hi := compression_trace (restrictRows (pencil S z) s) T m hl hr
    (fun l t => by rw [he]; exact hz _)
  unfold T at hi
  rw [restricted_left,Matrix.trace,Complex.re_sum] at hi
  rw [← sum_attach s]
  exact hi

end SecantThreshold
