import Foundation
import TapeOperations
/-! Exact coordinate-lane graph correction and restriction. This is the
constructive point-to-rectangle reduction, before using any rank lower bound. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] {P Q S I : Type*} [Fintype I]

/-- Delete the distinguished physical column (and corresponding first
coefficient row), correcting the native output by a linear graph map. -/
def MatrixTape.cutFirstLane (T : MatrixTape K (Option P) Q S I)
    (g : (S → K) →ₗ[K] Matrix S P K) :
    MatrixTape K P Q S I :=
  ⟨fun i p q => T.U i (some p) q,
   T.V,
   fun i s p => T.W i s (some p) - g (fun s => T.W i s none) s p⟩

/-- Restricting to the other physical lane makes the removed column of
the target zero, so every graph correction of that column is legitimate. -/
theorem MatrixTape.BrentExact.cutFirstLane
    {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (g : (S → K) →ₗ[K] Matrix S P K) :
    (T.cutFirstLane g).BrentExact := by
  classical
  intro p q q' s s' p'
  let c : I → K := fun i => T.U i (some p) q * T.V i q' s
  have hz : (∑ i, c i • (fun t => T.W i t none)) = (0 : S → K) := by
    funext t
    simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      h (some p) q q' s t none
  have hg : (∑ i, c i • g (fun t => T.W i t none)) = 0 := by
    calc
      (∑ i, c i • g (fun t => T.W i t none)) =
          g (∑ i, c i • (fun t => T.W i t none)) := by
            simp only [map_sum, map_smul]
      _ = 0 := by rw [hz, map_zero]
  have hzero : (∑ i, c i * g (fun t => T.W i t none) s' p') = 0 := by
    have hh := congrArg (fun M : Matrix S P K => M s' p') hg
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hh
  change (∑ i, c i *
      (T.W i s' (some p') - g (fun t => T.W i t none) s' p')) = _
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hzero, sub_zero]
  simpa [c] using h (some p) q q' s s' (some p')

/-- If the first-bank projections vanish on I0 and the removed output
columns are independent on J, an exact shorter rectangle exists on the
retained complement. The second coefficient bank is literally unchanged. -/
theorem MatrixTape.BrentExact.exists_pivot_rectangle [DecidableEq I]
    {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (I0 J : Finset I)
    (hz : ∀ i ∈ I0, ∀ p q, T.U i (some p) q = 0)
    (hJ : LinearIndependent K (fun i : {i // i ∈ J} =>
      fun s => T.W i s none)) :
    ∃ T' : MatrixTape K P Q S ↥(Finset.univ \ (I0 ∪ J)),
      T'.BrentExact ∧
      (∀ i p q, T'.U i p q = T.U i (some p) q) ∧
      (∀ i, T'.V i = T.V i) := by
  classical
  obtain ⟨g,hg⟩ := linear_interpolate (Y := Matrix S P K) hJ
    (fun i : {i // i ∈ J} => ((fun s p => T.W i s (some p)) : Matrix S P K))
  let R := T.cutFirstLane g
  let G : Finset I := Finset.univ \ (I0 ∪ J)
  have hR : R.BrentExact := h.cutFirstLane g
  have hzero : ∀ i ∉ G, ∀ p q q' s s' p',
      R.U i p q * R.V i q' s * R.W i s' p' = 0 := by
    intro i hi p q q' s s' p'
    have hi' : i ∈ I0 ∪ J := by
      by_contra hn
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)
    rcases Finset.mem_union.mp hi' with hi0 | hj
    · simp [R, MatrixTape.cutFirstLane, hz i hi0 p q]
    · have he : R.W i = 0 := by
        ext t u
        change T.W i t (some u) - g (fun s => T.W i s none) t u = 0
        exact sub_eq_zero.mpr (congrArg (fun M : Matrix S P K => M t u) (hg ⟨i,hj⟩)).symm
      simp [he]
  exact ⟨R.onFinset G, hR.onFinset G hzero, fun _ _ _ => rfl, fun _ => rfl⟩

/-- Physical relabeling of the first matrix index. -/
def MatrixTape.reindexPhysicalP {P' : Type*} (T : MatrixTape K P Q S I)
    (e : P' ≃ P) : MatrixTape K P' Q S I :=
  ⟨fun i p q => T.U i (e p) q, T.V,
    fun i s p => T.W i s (e p)⟩

theorem MatrixTape.BrentExact.reindexPhysicalP {P' : Type*}
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (e : P' ≃ P) :
    (T.reindexPhysicalP e).BrentExact := by
  classical
  intro p q q' s s' p'
  simpa [MatrixTape.reindexPhysicalP, e.apply_eq_iff_eq] using
    h (e p) q q' s s' (e p')

/-- Change the physical P basis by inverse square matrices. -/
def MatrixTape.transformP [Fintype P] (T : MatrixTape K P Q S I)
    (L R : Matrix P P K) : MatrixTape K P Q S I :=
  ⟨fun i => L * T.U i, T.V, fun i => T.W i * R⟩

theorem MatrixTape.BrentExact.transformP [Fintype P] [DecidableEq P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (L R : Matrix P P K)
    (hLR : L * R = 1) : (T.transformP L R).BrentExact := by
  classical
  intro p q q' s s' p'
  calc
    (∑ i, (T.transformP L R).U i p q * (T.transformP L R).V i q' s *
        (T.transformP L R).W i s' p') =
        ∑ i, ∑ a, ∑ b, L p a *
          (T.U i a q * T.V i q' s * T.W i s' b) * R b p' := by
      simp only [MatrixTape.transformP, Matrix.mul_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      funext i
      congr 1
      funext a
      congr 1
      funext b
      ring
    _ = ∑ a, ∑ b, L p a *
          (∑ i, T.U i a q * T.V i q' s * T.W i s' b) * R b p' := by
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ b, L p a *
          (if a = b ∧ q = q' ∧ s = s' then (1 : K) else 0) * R b p' := by
      congr 1
      funext a
      congr 1
      funext b
      rw [h a q q' s s' b]
      by_cases hh : a = b ∧ q = q' ∧ s = s' <;> simp [hh]
    _ = _ := by
      by_cases hqs : q = q' ∧ s = s'
      · obtain ⟨hq,hs⟩ := hqs
        subst q'
        subst s'
        simp only [true_and, and_true]
        simp_rw [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hh := congrArg (fun M : Matrix P P K => M p p') hLR
        simpa [Matrix.mul_apply, Matrix.one_apply] using hh
      · have hfalse (a b : P) : ¬(a = b ∧ q = q' ∧ s = s') :=
          fun hh => hqs hh.2
        simp [hfalse, hqs]

#print axioms MatrixTape.BrentExact.reindexPhysicalP
#print axioms MatrixTape.BrentExact.transformP
#print axioms MatrixTape.BrentExact.cutFirstLane
#print axioms MatrixTape.BrentExact.exists_pivot_rectangle
end M3Foundation
