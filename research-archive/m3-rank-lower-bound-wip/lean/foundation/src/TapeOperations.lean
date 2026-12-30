import Tape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! Tape restriction, explicit minimality, and one-slot held-pair exchange.
The subsequent point-capacity theorem is not asserted in this module. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] {P Q S I J : Type*} [Fintype I]

def MatrixTape.reindex (T : MatrixTape K P Q S I) (e : J ≃ I) :
    MatrixTape K P Q S J :=
  ⟨T.U ∘ e, T.V ∘ e, T.W ∘ e⟩

theorem MatrixTape.BrentExact.reindex [Fintype J]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (e : J ≃ I) :
    (T.reindex e).BrentExact := by
  classical
  intro p q q' s s' p'
  simp only [MatrixTape.reindex, Function.comp_apply]
  calc
    (∑ i : J, T.U (e i) p q * T.V (e i) q' s * T.W (e i) s' p') =
        ∑ i : I, T.U i p q * T.V i q' s * T.W i s' p' :=
      e.sum_comp (fun i : I => T.U i p q * T.V i q' s * T.W i s' p')
    _ = _ := h p q q' s s' p' 

def MatrixTape.onFinset (T : MatrixTape K P Q S I) (G : Finset I) :
    MatrixTape K P Q S {i // i ∈ G} :=
  ⟨fun i => T.U i, fun i => T.V i, fun i => T.W i⟩

/-- Restriction to any retained finite set preserves Brent exactness if all
discarded simple products are zero. -/
theorem MatrixTape.BrentExact.onFinset
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (G : Finset I)
    (hz : ∀ i ∉ G, ∀ p q q' s s' p',
      T.U i p q * T.V i q' s * T.W i s' p' = 0) :
    (T.onFinset G).BrentExact := by
  classical
  intro p q q' s s' p'
  calc
    (∑ i : {i // i ∈ G}, (T.onFinset G).U i p q *
        (T.onFinset G).V i q' s * (T.onFinset G).W i s' p') =
        ∑ i ∈ G, T.U i p q * T.V i q' s * T.W i s' p' := by
      exact (Finset.sum_subtype G (fun _ => Iff.rfl)
        (fun i : I => T.U i p q * T.V i q' s * T.W i s' p')).symm
    _ = ∑ i, T.U i p q * T.V i q' s * T.W i s' p' := by
      apply Finset.sum_subset (Finset.subset_univ G)
      intro i _ hi
      exact hz i hi p q q' s s' p'
    _ = _ := h p q q' s s' p'

/-- A minimal-tape premise is explicit: exactness and no shorter exact tape
of the same physical format over the same field. -/
def MatrixTape.IsMinimal (T : MatrixTape K P Q S I) : Prop :=
  T.BrentExact ∧
  ∀ n : ℕ, n < Fintype.card I →
    ∀ T' : MatrixTape K P Q S (Fin n), ¬ T'.BrentExact

/-- Minimality forbids an identically zero simple term. -/
theorem MatrixTape.IsMinimal.no_zero_product
    {T : MatrixTape K P Q S I} (h : T.IsMinimal) (j : I) :
    ¬ (∀ p q q' s s' p', T.U j p q * T.V j q' s * T.W j s' p' = 0) := by
  classical
  intro hz
  let G := Finset.univ.erase j
  have hG : (T.onFinset G).BrentExact := h.1.onFinset G (by
    intro i hi
    have hij : i = j := by
      simpa [G] using hi
    subst i
    exact hz)
  let e := Fintype.equivFin {i // i ∈ G}
  have hc : Fintype.card {i // i ∈ G} < Fintype.card I := by
    rw [Fintype.card_coe, show G.card = Fintype.card I - 1 by
      simp [G, Finset.card_erase_of_mem]]
    have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
    omega
  exact h.2 _ hc ((T.onFinset G).reindex e.symm) (hG.reindex e.symm)

/-- Replacing one held simple pair and updating the third factor preserves
the exact tensor when the replacement belongs to the original held span. -/
noncomputable def MatrixTape.exchange [DecidableEq I]
    (T : MatrixTape K P Q S I) (j : I) (c : I → K)
    (X : Matrix P Q K) (Y : Matrix Q S K) : MatrixTape K P Q S I :=
  ⟨fun i => if i = j then X else T.U i,
   fun i => if i = j then Y else T.V i,
   fun i => if i = j then (c j)⁻¹ • T.W j
     else T.W i - (c i / c j) • T.W j⟩

private theorem exchange_scalar_sum [DecidableEq I]
    (j : I) (c F w : I → K) (x : K)
    (hc : c j ≠ 0) (hx : (∑ i, c i * F i) = x) :
    (∑ i, (if i = j then x else F i) *
      (if i = j then w j / c j else w i - (c i / c j) * w j)) =
    ∑ i, F i * w i := by
  classical
  have he (i : I) :
      (if i = j then x else F i) *
        (if i = j then w j / c j else w i - (c i / c j) * w j) =
      F i * w i - (c i * F i) * (w j / c j) +
        (if i = j then x * (w j / c j) else 0) := by
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      field_simp [hc]
      ring
    · simp [hij]
      ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hx]
  simp

theorem MatrixTape.BrentExact.exchange [DecidableEq I]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (j : I) (c : I → K) (X : Matrix P Q K) (Y : Matrix Q S K)
    (hc : c j ≠ 0)
    (hpair : ∀ p q q' s,
      ∑ i, c i * (T.U i p q * T.V i q' s) = X p q * Y q' s) :
    (T.exchange j c X Y).BrentExact := by
  classical
  intro p q q' s s' p'
  have hs := exchange_scalar_sum j c
    (fun i => T.U i p q * T.V i q' s) (fun i => T.W i s' p')
    (X p q * Y q' s) hc (hpair p q q' s)
  have he (i : I) :
      (T.exchange j c X Y).U i p q *
        (T.exchange j c X Y).V i q' s * (T.exchange j c X Y).W i s' p' =
      (if i = j then X p q * Y q' s else T.U i p q * T.V i q' s) *
      (if i = j then T.W j s' p' / c j else T.W i s' p' -
        (c i / c j) * T.W j s' p') := by
    by_cases hij : i = j <;>
      simp [MatrixTape.exchange, hij, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
        mul_comm, mul_assoc]
  simp_rw [he]
  rw [hs]
  exact h p q q' s s' p'

/-- Every equivalent exact tape of the same index type inherits the
minimality premise. -/
theorem MatrixTape.IsMinimal.of_exact_same_length
    {T T' : MatrixTape K P Q S I} (h : T.IsMinimal)
    (h' : T'.BrentExact) : T'.IsMinimal :=
  ⟨h', h.2⟩

/-- Every scalar relation among the held U/V simple matrix pairs of a
minimal tape is trivial: otherwise exchanging a zero pair removes a term. -/
theorem MatrixTape.IsMinimal.held_pair_no_relation
    {T : MatrixTape K P Q S I} (h : T.IsMinimal) (c : I → K)
    (hr : ∀ p q q' s, ∑ i, c i * (T.U i p q * T.V i q' s) = 0) :
    ∀ j, c j = 0 := by
  classical
  intro j
  by_contra hc
  let T' := T.exchange j c 0 0
  have he : T'.BrentExact := h.1.exchange j c 0 0 hc (by
    intro p q q' s
    simpa using hr p q q' s)
  have hm : T'.IsMinimal := h.of_exact_same_length he
  apply hm.no_zero_product j
  intro p q q' s s' p'
  simp [T', MatrixTape.exchange]

/-- Common-V regrouping in held-pair form: if all nonzero c-supported
V factors are proportional to Y, the replacement is simple. This is the
precise exchange used by the local small relation proof. -/
theorem MatrixTape.commonV_pair
    (T : MatrixTape K P Q S I) (c d : I → K) (Y : Matrix Q S K)
    (h : ∀ i, c i ≠ 0 → T.V i = d i • Y) :
    ∀ p q q' s,
    (∑ i, c i * (T.U i p q * T.V i q' s)) =
      (∑ i, (c i * d i) • T.U i) p q * Y q' s := by
  classical
  intro p q q' s
  rw [Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · rw [h i hc]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- The first-bank labels in the kernel of a prescribed physical
projection. The projection may be an arbitrary map for this counting fact. -/
noncomputable def MatrixTape.kernelLabels {Z : Type*} [Zero Z]
    (T : MatrixTape K P Q S I) (π : Matrix P Q K → Z) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => π (T.U i) = 0)

@[simp] theorem MatrixTape.mem_kernelLabels {Z : Type*} [Zero Z]
    (T : MatrixTape K P Q S I) (π : Matrix P Q K → Z) (i : I) :
    i ∈ T.kernelLabels π ↔ π (T.U i) = 0 := by
  classical
  unfold MatrixTape.kernelLabels
  exact (Finset.mem_filter).trans (and_iff_right (Finset.mem_univ i))

theorem MatrixTape.exchange_kernel_card [DecidableEq I]
    {Z : Type*} [Zero Z] (T : MatrixTape K P Q S I)
    (π : Matrix P Q K → Z) (j : I) (c : I → K)
    (X : Matrix P Q K) (Y : Matrix Q S K)
    (hj : π (T.U j) ≠ 0) (hX : π X = 0) :
    ((T.exchange j c X Y).kernelLabels π).card =
      (T.kernelLabels π).card + 1 := by
  classical
  have hset : (T.exchange j c X Y).kernelLabels π =
      insert j (T.kernelLabels π) := by
    ext i
    simp only [MatrixTape.mem_kernelLabels, Finset.mem_insert, MatrixTape.exchange]
    by_cases hij : i = j
    · subst i
      simp [hX]
    · simp [hij]
  rw [hset, Finset.card_insert_of_notMem]
  simpa only [MatrixTape.mem_kernelLabels] using hj

/-- A common-V projected relation at a saturated first-bank kernel
contradicts a universal kernel capacity. This is the one-slot exchange
branch in the local line lemma; the capacity is explicit, not assumed
to be the desired strong point-capacity theorem. -/
theorem MatrixTape.IsMinimal.commonV_kernel_contradiction [DecidableEq I]
    {Z : Type*} [Zero Z] {T : MatrixTape K P Q S I} (h : T.IsMinimal)
    (π : Matrix P Q K → Z) (m : ℕ)
    (hcap : ∀ T' : MatrixTape K P Q S I, T'.IsMinimal →
      (T'.kernelLabels π).card ≤ m)
    (hsat : (T.kernelLabels π).card = m)
    (j : I) (c d : I → K) (Y : Matrix Q S K)
    (hc : c j ≠ 0) (hj : π (T.U j) ≠ 0)
    (hV : ∀ i, c i ≠ 0 → T.V i = d i • Y)
    (hk : π (∑ i, (c i * d i) • T.U i) = 0) : False := by
  classical
  let X := ∑ i, (c i * d i) • T.U i
  let T' := T.exchange j c X Y
  have he : T'.BrentExact := h.1.exchange j c X Y hc (T.commonV_pair c d Y hV)
  have hm := h.of_exact_same_length he
  have hn := hcap T' hm
  rw [show (T'.kernelLabels π).card = (T.kernelLabels π).card + 1 from
    T.exchange_kernel_card π j c X Y hj hk, hsat] at hn
  omega

#print axioms MatrixTape.exchange_kernel_card
#print axioms MatrixTape.IsMinimal.commonV_kernel_contradiction

#print axioms MatrixTape.IsMinimal.of_exact_same_length
#print axioms MatrixTape.IsMinimal.held_pair_no_relation
#print axioms MatrixTape.commonV_pair

#print axioms MatrixTape.BrentExact.reindex
#print axioms MatrixTape.BrentExact.onFinset
#print axioms MatrixTape.IsMinimal.no_zero_product
#print axioms MatrixTape.BrentExact.exchange
end M3Foundation
