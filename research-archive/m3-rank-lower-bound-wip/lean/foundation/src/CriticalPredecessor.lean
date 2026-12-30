import Foundation
/-! Critical growth predecessor lemmas. The invariant-free premise is
explicit; it is obtained classwise in the point-capacity argument. -/
namespace M3Pointcap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

def predecessor (T : V ≃ₗ[K] V) (D : Submodule K V) : Submodule K V :=
  D ⊓ D.comap T.toLinearMap

theorem predecessor_le (T : V ≃ₗ[K] V) (D : Submodule K V) :
    predecessor T D ≤ D := inf_le_left

theorem predecessor_map_le (T : V ≃ₗ[K] V) (D : Submodule K V) :
    (predecessor T D).map T.toLinearMap ≤ D := by
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact hv.2

theorem predecessor_map (T : V ≃ₗ[K] V) (D : Submodule K V) :
    (predecessor T D).map T.toLinearMap = D.map T.toLinearMap ⊓ D := by
  have hr : T.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr T.surjective
  unfold predecessor
  rw [Submodule.map_inf T.toLinearMap T.injective,
    Submodule.map_comap_eq_self (by rw [hr]; exact le_top)]

/-- Exact rank equation for a predecessor under a linear automorphism. -/
theorem predecessor_finrank_equation (T : V ≃ₗ[K] V) (D : Submodule K V) :
    Module.finrank K (predecessor T D) +
      Module.finrank K (D ⊔ D.map T.toLinearMap : Submodule K V) =
      2 * Module.finrank K D := by
  have hm := (T.submoduleMap D).finrank_eq
  have hp := (T.submoduleMap (predecessor T D)).finrank_eq
  change Module.finrank K D = Module.finrank K (D.map T.toLinearMap) at hm
  change Module.finrank K (predecessor T D) =
    Module.finrank K ((predecessor T D).map T.toLinearMap) at hp
  rw [predecessor_map, inf_comm] at hp
  have hs := Submodule.finrank_sup_add_finrank_inf_eq D (D.map T.toLinearMap)
  omega

/-- If D and TD lie in a one-dimension extension and TD is not contained
in D, its predecessor loses exactly one dimension. -/
theorem predecessor_drop_of_container (T : V ≃ₗ[K] V) (D E : Submodule K V)
    (hDE : D ≤ E) (hmap : D.map T.toLinearMap ≤ E)
    (hcodim : Module.finrank K E = Module.finrank K D + 1)
    (hn : ¬D.map T.toLinearMap ≤ D) :
    Module.finrank K (predecessor T D) + 1 = Module.finrank K D := by
  have hstrict : D < D ⊔ D.map T.toLinearMap :=
    lt_of_le_of_ne le_sup_left (fun he => hn (le_trans le_sup_right (le_of_eq he.symm)))
  have hl := Submodule.finrank_lt_finrank_of_lt hstrict
  have hu := Submodule.finrank_mono (sup_le hDE hmap)
  have he := predecessor_finrank_equation T D
  omega

/-- Iterated critical predecessor. -/
def iterPred (T : V ≃ₗ[K] V) (D : Submodule K V) : ℕ → Submodule K V
  | 0 => D
  | n+1 => predecessor T (iterPred T D n)

theorem iterPred_succ_le (T : V ≃ₗ[K] V) (D : Submodule K V) (n : ℕ) :
    iterPred T D (n+1) ≤ iterPred T D n :=
  predecessor_le T (iterPred T D n)

theorem iterPred_succ_map_le (T : V ≃ₗ[K] V) (D : Submodule K V) (n : ℕ) :
    (iterPred T D (n+1)).map T.toLinearMap ≤ iterPred T D n :=
  predecessor_map_le T (iterPred T D n)

theorem iterPred_le_base (T : V ≃ₗ[K] V) (D : Submodule K V) (n : ℕ) :
    iterPred T D n ≤ D := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (iterPred_succ_le T D n) ih

/-- The critical predecessor chain drops by one at every step until zero,
assuming the base contains no nonzero invariant subspace. -/
theorem iterPred_finrank (T : V ≃ₗ[K] V) (D : Submodule K V)
    (hgrowth :
      Module.finrank K (D ⊔ D.map T.toLinearMap : Submodule K V) =
        Module.finrank K D + 1)
    (hinv : ∀ L : Submodule K V, L ≤ D → L.map T.toLinearMap ≤ L → L = ⊥) :
    ∀ n ≤ Module.finrank K D,
      Module.finrank K (iterPred T D n) = Module.finrank K D - n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => simp [iterPred] <;> rfl
    | succ k =>
      have hk : k ≤ Module.finrank K D := by omega
      have hr := ih k (by omega) hk
      have hne : ¬(iterPred T D k).map T.toLinearMap ≤ iterPred T D k := by
        intro hmap
        have hb := hinv _ (iterPred_le_base T D k) hmap
        have hz : Module.finrank K (iterPred T D k) = 0 :=
          Submodule.finrank_eq_zero.mpr hb
        omega
      cases k with
      | zero =>
        have he := predecessor_finrank_equation T D
        change Module.finrank K (predecessor T D) = Module.finrank K D - 1
        omega
      | succ j =>
        have hprev := ih j (by omega) (by omega)
        have hcodim : Module.finrank K (iterPred T D j) =
            Module.finrank K (iterPred T D (j+1)) + 1 := by omega
        have hdrop := predecessor_drop_of_container T
          (iterPred T D (j+1)) (iterPred T D j)
          (iterPred_succ_le T D j) (iterPred_succ_map_le T D j)
          hcodim hne
        change Module.finrank K (predecessor T (iterPred T D (j+1))) =
          Module.finrank K D - (j+1+1)
        omega

/-- A vector in the k-th predecessor stays in the original subspace under
every iterate up to k. -/
theorem iterPred_iterate_mem (T : V ≃ₗ[K] V) (D : Submodule K V)
    (k j : ℕ) (hj : j ≤ k) (v : V) (hv : v ∈ iterPred T D k) :
    (T^[j]) v ∈ D := by
  induction k generalizing j v with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact hv
  | succ k ih =>
    cases j with
    | zero => exact iterPred_le_base T D (k+1) hv
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih j (by omega) (T v) hv.2

/-- Span of the first n iterates (written recursively, to make the
finite-dimensional growth argument direct). -/
def orbitSpan (T : V ≃ₗ[K] V) (v : V) : ℕ → Submodule K V
  | 0 => ⊥
  | n+1 => orbitSpan T v n ⊔ K ∙ (T^[n]) v

theorem orbitSpan_le_succ (T : V ≃ₗ[K] V) (v : V) (n : ℕ) :
    orbitSpan T v n ≤ orbitSpan T v (n+1) := le_sup_left

theorem orbitSpan_map_le_succ (T : V ≃ₗ[K] V) (v : V) (n : ℕ) :
    (orbitSpan T v n).map T.toLinearMap ≤ orbitSpan T v (n+1) := by
  induction n with
  | zero => simp [orbitSpan]
  | succ n ih =>
    change (orbitSpan T v n ⊔ K ∙ (T^[n]) v).map T.toLinearMap ≤
      orbitSpan T v (n+1+1)
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    apply sup_le
    · exact le_trans ih (orbitSpan_le_succ T v (n+1))
    · change K ∙ T ((T^[n]) v) ≤ orbitSpan T v (n+1+1)
      rw [← Function.iterate_succ_apply' (T : V → V) n v]
      exact le_sup_right

theorem orbitSpan_v_mem (T : V ≃ₗ[K] V) (v : V) (n : ℕ) (hn : 0 < n) :
    v ∈ orbitSpan T v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      change v ∈ (⊥ : Submodule K V) ⊔ K ∙ v
      exact (le_sup_right : K ∙ v ≤ (⊥ : Submodule K V) ⊔ K ∙ v)
        (Submodule.subset_span (Set.mem_singleton v))
    · exact orbitSpan_le_succ T v n (ih (Nat.pos_of_ne_zero hz))

theorem orbitSpan_le_of_iterates (T : V ≃ₗ[K] V) (v : V)
    (D : Submodule K V) (n : ℕ) (hv : ∀ j < n, (T^[j]) v ∈ D) :
    orbitSpan T v n ≤ D := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    apply sup_le
    · exact ih (fun j hj => hv j (by omega))
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hv n (by omega))

/-- In an invariant-free subspace, a nonzero orbit contained for n steps
has span dimension at least n. -/
theorem orbitSpan_finrank_ge (T : V ≃ₗ[K] V) (D : Submodule K V)
    (hinv : ∀ L : Submodule K V, L ≤ D → L.map T.toLinearMap ≤ L → L = ⊥)
    (v : V) (hv0 : v ≠ 0) (n : ℕ) (hv : ∀ j < n, (T^[j]) v ∈ D) :
    n ≤ Module.finrank K (orbitSpan T v n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn := ih (fun j hj => hv j (by omega))
    have hlt : orbitSpan T v n < orbitSpan T v (n+1) := by
      apply lt_of_le_of_ne (orbitSpan_le_succ T v n)
      intro he
      have hmap := le_trans (orbitSpan_map_le_succ T v n) (le_of_eq he.symm)
      have hb := hinv _ (orbitSpan_le_of_iterates T v D n
        (fun j hj => hv j (by omega))) hmap
      have hmem := orbitSpan_v_mem T v (n+1) (by omega)
      rw [← he, hb] at hmem
      exact hv0 (by simpa using hmem)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- Complete linear-algebra predecessor-chain existence, before specializing
to the diagonal-node argument. No connectedness theorem is used. -/
theorem critical_chain_exists (T : V ≃ₗ[K] V) (D : Submodule K V)
    (hpos : 0 < Module.finrank K D)
    (hgrowth :
      Module.finrank K (D ⊔ D.map T.toLinearMap : Submodule K V) =
        Module.finrank K D + 1)
    (hinv : ∀ L : Submodule K V, L ≤ D → L.map T.toLinearMap ≤ L → L = ⊥) :
    ∃ v : V, v ≠ 0 ∧ orbitSpan T v (Module.finrank K D) = D := by
  let k := Module.finrank K D - 1
  have hk : k ≤ Module.finrank K D := by dsimp [k]; omega
  have hr := iterPred_finrank T D hgrowth hinv k hk
  have h1 : Module.finrank K (iterPred T D k) = 1 := by
    rw [hr]
    dsimp [k]
    omega
  have hne : iterPred T D k ≠ ⊥ := by
    intro h
    have hz : Module.finrank K (iterPred T D k) = 0 :=
      Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨v,hv0,?_⟩
  have hit (j : ℕ) (hj : j < Module.finrank K D) : (T^[j]) v ∈ D :=
    iterPred_iterate_mem T D k j (by dsimp [k]; omega) v hv
  exact Submodule.eq_of_le_of_finrank_eq
    (orbitSpan_le_of_iterates T v D _ hit)
    (le_antisymm (Submodule.finrank_mono (orbitSpan_le_of_iterates T v D _ hit))
      (orbitSpan_finrank_ge T D hinv v hv0 _ hit))

#print axioms orbitSpan_finrank_ge
#print axioms critical_chain_exists
#print axioms predecessor_map
#print axioms predecessor_finrank_equation
#print axioms predecessor_drop_of_container
#print axioms iterPred_finrank
#print axioms iterPred_iterate_mem
end M3Pointcap
