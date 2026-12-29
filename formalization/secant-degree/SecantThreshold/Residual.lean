import SecantDegree.Energy
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace SecantThreshold
open Finset Equiv
section Stars
variable {T R : Type} [LinearOrder T] [Ring R] (π : Perm T →* R)

def starSum (s : Finset T) (t : T) : R := ∑ x ∈ s.erase t, π (swap t x)

def jm (s : Finset T) (t : T) : R := ∑ x ∈ s with x < t, π (swap t x)

private theorem cross (s : Finset T) (k t : T) (hk : k ∉ s) (ht : t ∈ s) :
    π (swap k t) * starSum π s t =
      (starSum π s k - π (swap k t)) * π (swap k t) ∧
    starSum π s t * π (swap k t) =
      π (swap k t) * (starSum π s k - π (swap k t)) := by
  unfold starSum
  rw [erase_eq_of_notMem hk, ← sum_erase_eq_sub ht, mul_sum, sum_mul, sum_mul, mul_sum]
  constructor
  · refine sum_congr rfl fun x hx => ?_
    have h := mem_erase.mp hx
    rw [← map_mul, mul_swap_eq_swap_mul, swap_apply_right,
      swap_apply_of_ne_of_ne (show x ≠ k by rintro rfl; exact hk h.2) h.1, map_mul]
  · refine sum_congr rfl fun x hx => ?_
    have h := mem_erase.mp hx
    rw [← map_mul, swap_mul_eq_mul_swap, swap_inv, swap_apply_right,
      swap_apply_of_ne_of_ne (show x ≠ k by rintro rfl; exact hk h.2) h.1, map_mul]

/-- The finite star-square identity (7) in any representation, including the group ring. -/
theorem star_square (s : Finset T) :
    ∑ t ∈ s, (starSum π s t)^2 =
      3 * ∑ t ∈ s, (jm π s t)^2 - ↑(s.card.choose 2) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hs ih =>
    have hk : k ∉ s := fun h => (hs _ h).false
    have top : jm π (insert k s) k = starSum π s k := by
      simp [jm, starSum, hk, filter_insert, filter_eq_self.mpr hs]
    have old (t) (ht : t ∈ s) : jm π (insert k s) t = jm π s t := by
      simp [jm, filter_insert, (hs t ht).not_gt]
    have sq (t) (ht : t ∈ s) : (starSum π (insert k s) t)^2 =
        (starSum π s t)^2 + (starSum π s k * π (swap k t) +
          π (swap k t) * starSum π s k) - 1 := by
      have e : starSum π (insert k s) t = π (swap k t) + starSum π s t := by
        rw [starSum, erase_insert_of_ne (hs t ht).ne', sum_insert (by simp [hk]),swap_comm t k]
        rfl
      have he : π (swap k t) * π (swap k t) = 1 := by rw [← map_mul, swap_mul_self, map_one]
      obtain ⟨hl,hr⟩ := cross π s k t hk ht
      rw [e, pow_two, add_mul, mul_add, mul_add, hl, hr, sub_mul, mul_sub, he, pow_two]
      abel
    rw [sum_insert hk, sum_insert hk, top, show starSum π (insert k s) k = starSum π s k by
      simp [starSum,hk], sum_congr rfl sq, sum_congr rfl (fun t ht => congrArg (· ^ 2) (old t ht)),
      sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
      show (∑ t ∈ s, π (swap k t)) = starSum π s k by simp [starSum,hk],
      sum_const, nsmul_eq_mul, mul_one, ih, card_insert_of_notMem hk, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.cast_add]
    noncomm_ring
end Stars

theorem sector_unique {l l' : Fin 3 → ℕ} {k k' e : ℕ}
    (ho : 2*k' + ∑ i, l' i = 2*k + ∑ i, l i) (he : k' ≤ k)
    (hs : k' + (∑ i, l' i) + e = k + ∑ i, l i)
    (hD : ∀ a, ∑ i ∈ univ.erase a, l' i = ∑ i ∈ univ.erase a, l i) :
    k' = k ∧ e = 0 ∧ l' = l := by
  refine ⟨by omega, by omega, ?_⟩
  funext a
  have := sum_erase_add univ l (mem_univ a)
  have h := sum_erase_add univ l' (mem_univ a)
  rw [hD] at h
  omega

abbrev PairPerm (l : Fin 3 → ℕ) := (a : Fin 3) → Perm (Fin (l a))
abbrev MarkPerm (l : Fin 3 → ℕ) :=
  (a : Fin 3) → Perm (Σ c : ↥((univ : Finset (Fin 3)).erase a), Fin (l c))

def movePairs {l : Fin 3 → ℕ} (p : PairPerm l) : MarkPerm l :=
  fun _ => Equiv.sigmaCongrRight fun c => p c.val

theorem movePairs_injective (l : Fin 3 → ℕ) : Function.Injective (movePairs (l := l)) := by
  intro p q h
  funext a
  apply Equiv.ext
  intro i
  obtain ⟨b,hb⟩ := exists_ne a
  let c : ↥((univ : Finset (Fin 3)).erase b) := ⟨a, by simp [Ne.symm hb]⟩
  have e := DFunLike.congr_fun (congrFun h b) ⟨c,i⟩
  change (Sigma.mk c (p a i) : Σ j : ↥(univ.erase b), Fin (l j.val)) = ⟨c,q a i⟩ at e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Count actual images of whole-pair permutations inside the residual permutation space. -/
theorem whole_pair_count (l : Fin 3 → ℕ) :
    Nat.card (Set.range (movePairs (l := l))) = ∏ a, (l a).factorial ∧
    Nat.card (MarkPerm l) = ∏ a, (∑ c ∈ univ.erase a, l c).factorial := by
  constructor
  · rw [Nat.card_congr (Equiv.ofInjective _ (movePairs_injective l)).symm]
    simp [PairPerm, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm]
  · simp [MarkPerm, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_sigma, sum_attach]

section Split
variable {T : Type} [DecidableEq T]
def cycle3 (a k j : T) : Perm T := swap k j * swap a j

theorem cycle_conjugate (p : Perm T) (a k j : T) :
    p * cycle3 a k j * p⁻¹ = cycle3 (p a) (p k) (p j) := by
  unfold cycle3
  rw [← mul_assoc p, mul_swap_eq_swap_mul p, mul_assoc (swap _ _) p, mul_swap_eq_swap_mul p,
    ← mul_assoc, mul_inv_cancel_right]

/-- Input routing uses inverse head permutations. The second bank may also be
swapped or may be untouched. Neither case requires the output t to avoid a or b. -/
theorem split_conjugation (u v : Perm T) (t a b j k r : T) (second : Prop) [Decidable second]
    (ha : u t = a) (hb : v t = b) (hab : a ≠ b)
    (uj : u j = j) (uk : u k = k) (vj : v j = j) (vk : v k = k)
    (ja : j ≠ a) (jr : j ≠ r) (ka : k ≠ a) (kr : k ≠ r) (br : b ≠ r) :
    let s := swap a r
    let s' : Perm T := if second then s else 1
    s * (u * cycle3 t k j * u⁻¹) * s⁻¹ = swap k j * swap r j ∧
    s' * (v * cycle3 t k j * v⁻¹) * s'⁻¹ = cycle3 b k j := by
  dsimp only
  rw [cycle_conjugate, cycle_conjugate v, ha, hb, uj, uk, vj, vk, cycle_conjugate,
      swap_apply_left, swap_apply_of_ne_of_ne ja jr, swap_apply_of_ne_of_ne ka kr]
  refine ⟨rfl, ?_⟩
  split
  · rw [cycle_conjugate, swap_apply_of_ne_of_ne hab.symm br,
      swap_apply_of_ne_of_ne ja jr, swap_apply_of_ne_of_ne ka kr]
  · simp
end Split
end SecantThreshold
