import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Basic definitions for the Log-Free Asymptotic Reed Conjecture proof

Partial proper `k`-colorings, maximum partial colorings `C`, conditioned families `C(W, I)`,
donors, transfers, greedy completion, and distance-2 / distance-3 neighborhood bounds.
-/

namespace ReedLogFree

section GraphBasics

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A partial `k`-coloring `φ : V → Option (Fin k)` is proper if adjacent vertices never receive
the same color. -/
def IsProperPartial {k : ℕ} (φ : V → Option (Fin k)) : Prop :=
  ∀ u v, G.Adj u v → ∀ c, φ u = some c → φ v ≠ some c

instance instDecidableIsProperPartial {k : ℕ} (φ : V → Option (Fin k)) :
    Decidable (IsProperPartial G φ) := by
  unfold IsProperPartial
  infer_instance

/-- The set of colored vertices in a partial coloring. -/
def coloredSet {k : ℕ} (φ : V → Option (Fin k)) : Finset V :=
  Finset.univ.filter fun v => (φ v).isSome

/-- The set of uncolored (blank) vertices in a partial coloring. -/
def blankSet {k : ℕ} (φ : V → Option (Fin k)) : Finset V :=
  Finset.univ.filter fun v => φ v = none

/-- The color class of color `c` in `φ`. -/
def colorClass {k : ℕ} (φ : V → Option (Fin k)) (c : Fin k) : Finset V :=
  Finset.univ.filter fun v => φ v = some c

/-- The set of free blank vertices (blank vertices outside `W`). -/
def freeSet {k : ℕ} (φ : V → Option (Fin k)) (W : Finset V) : Finset V :=
  blankSet φ \ W

/-- `H_z(φ, W) = |N(z) ∩ F(φ, W)|`, the number of free blank neighbors of `z`. -/
def H {k : ℕ} (φ : V → Option (Fin k)) (W : Finset V) (z : V) : ℕ :=
  (G.neighborFinset z ∩ freeSet φ W).card

omit [DecidableEq V] in
@[simp] lemma mem_coloredSet {k : ℕ} {φ : V → Option (Fin k)} {v : V} :
    v ∈ coloredSet φ ↔ (φ v).isSome := by
  simp [coloredSet]

omit [DecidableEq V] in
@[simp] lemma mem_blankSet {k : ℕ} {φ : V → Option (Fin k)} {v : V} :
    v ∈ blankSet φ ↔ φ v = none := by
  simp [blankSet]

omit [DecidableEq V] in
@[simp] lemma mem_colorClass {k : ℕ} {φ : V → Option (Fin k)} {c : Fin k} {v : V} :
    v ∈ colorClass φ c ↔ φ v = some c := by
  simp [colorClass]

@[simp] lemma mem_freeSet {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {v : V} :
    v ∈ freeSet φ W ↔ φ v = none ∧ v ∉ W := by
  simp [freeSet, blankSet]

lemma freeSet_subset_blankSet {k : ℕ} (φ : V → Option (Fin k)) (W : Finset V) :
    freeSet φ W ⊆ blankSet φ :=
  Finset.sdiff_subset

lemma disjoint_coloredSet_blankSet {k : ℕ} (φ : V → Option (Fin k)) :
    Disjoint (coloredSet φ) (blankSet φ) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [mem_coloredSet, mem_blankSet] at hv1 hv2
  simp [hv2] at hv1

lemma coloredSet_union_blankSet {k : ℕ} (φ : V → Option (Fin k)) :
    coloredSet φ ∪ blankSet φ = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_coloredSet, mem_blankSet, Finset.mem_univ, iff_true]
  cases φ v <;> simp

lemma colorClass_disjoint {k : ℕ} (φ : V → Option (Fin k)) {c₁ c₂ : Fin k} (h : c₁ ≠ c₂) :
    Disjoint (colorClass φ c₁) (colorClass φ c₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [mem_colorClass] at h1 h2
  rw [h1] at h2
  exact h (Option.some.inj h2)

lemma colorClass_disjoint_blankSet {k : ℕ} (φ : V → Option (Fin k)) (c : Fin k) :
    Disjoint (colorClass φ c) (blankSet φ) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [mem_colorClass, mem_blankSet] at h1 h2
  rw [h1] at h2
  cases h2

/-- The finset of all proper partial `k`-colorings of `G`. -/
def allProperPartial (k : ℕ) : Finset (V → Option (Fin k)) :=
  Finset.univ.filter (IsProperPartial G)

lemma empty_mem_allProperPartial (k : ℕ) :
    (fun _ : V => (none : Option (Fin k))) ∈ allProperPartial G k := by
  simp [allProperPartial, IsProperPartial]

lemma allProperPartial_nonempty (k : ℕ) : (allProperPartial G k).Nonempty :=
  ⟨fun _ => none, empty_mem_allProperPartial G k⟩

/-- The maximum number of colored vertices in any proper partial `k`-coloring of `G`. -/
def maxColoredSize (k : ℕ) : ℕ :=
  ((allProperPartial G k).image fun φ => (coloredSet φ).card).max'
    ((allProperPartial_nonempty G k).image _)

lemma card_coloredSet_le_maxColoredSize {k : ℕ} {φ : V → Option (Fin k)}
    (hφ : IsProperPartial G φ) : (coloredSet φ).card ≤ maxColoredSize G k := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨φ, by simp [allProperPartial, hφ], rfl⟩

/-- `φ` is a maximum proper partial `k`-coloring of `G`. -/
def IsMaxPartial (k : ℕ) (φ : V → Option (Fin k)) : Prop :=
  IsProperPartial G φ ∧ (coloredSet φ).card = maxColoredSize G k

instance instDecidableIsMaxPartial (k : ℕ) (φ : V → Option (Fin k)) :
    Decidable (IsMaxPartial G k φ) := by
  unfold IsMaxPartial
  infer_instance

/-- The family `C` of all maximum proper partial `k`-colorings of `G`. -/
def maxColorings (k : ℕ) : Finset (V → Option (Fin k)) :=
  Finset.univ.filter (IsMaxPartial G k)

@[simp] lemma mem_maxColorings {k : ℕ} {φ : V → Option (Fin k)} :
    φ ∈ maxColorings G k ↔ IsMaxPartial G k φ := by
  simp [maxColorings]

lemma maxColorings_nonempty (k : ℕ) : (maxColorings G k).Nonempty := by
  have hmem := Finset.max'_mem ((allProperPartial G k).image fun φ => (coloredSet φ).card)
    ((allProperPartial_nonempty G k).image _)
  rcases Finset.mem_image.mp hmem with ⟨φ, hφ, hcard⟩
  refine ⟨φ, ?_⟩
  rw [mem_maxColorings]
  exact ⟨(Finset.mem_filter.mp hφ).2, hcard⟩

/-- The conditioned family `C(W, I)` of maximum partial `k`-colorings leaving `W` blank
and satisfying `H_b < t` for all `b ∈ I`. -/
def condColorings (k t : ℕ) (W I : Finset V) : Finset (V → Option (Fin k)) :=
  (maxColorings G k).filter fun φ => W ⊆ blankSet φ ∧ ∀ b ∈ I, H G φ W b < t

@[simp] lemma mem_condColorings {k t : ℕ} {W I : Finset V} {φ : V → Option (Fin k)} :
    φ ∈ condColorings G k t W I ↔
      IsMaxPartial G k φ ∧ W ⊆ blankSet φ ∧ ∀ b ∈ I, H G φ W b < t := by
  simp [condColorings]

lemma condColorings_empty (k t : ℕ) :
    condColorings G k t ∅ ∅ = maxColorings G k := by
  ext φ
  simp [condColorings]

/-- If `φ` is a proper partial `k`-coloring and `h` is blank with no neighbor of color `c`,
then coloring `h` with `c` gives a proper partial `k`-coloring with one more colored vertex. -/
lemma proper_update_of_disjoint {k : ℕ} {φ : V → Option (Fin k)}
    (hφ : IsProperPartial G φ) {h : V} (hh : φ h = none) {c : Fin k}
    (hc : G.neighborFinset h ∩ colorClass φ c = ∅) :
    IsProperPartial G (Function.update φ h (some c)) ∧
      (coloredSet (Function.update φ h (some c))).card = (coloredSet φ).card + 1 := by
  constructor
  · intro u v huv c' hu hv
    by_cases huh : u = h
    · subst huh
      simp only [Function.update_self, Option.some.injEq] at hu
      subst hu
      have hvh : v ≠ u := huv.ne'
      simp only [Function.update_of_ne hvh] at hv
      have hmem : v ∈ G.neighborFinset u ∩ colorClass φ c := by
        simp [SimpleGraph.mem_neighborFinset, huv, hv]
      rw [hc] at hmem
      exact Finset.notMem_empty v hmem
    · simp only [Function.update_of_ne huh] at hu
      by_cases hvh : v = h
      · subst hvh
        simp only [Function.update_self, Option.some.injEq] at hv
        subst hv
        have hmem : u ∈ G.neighborFinset v ∩ colorClass φ c := by
          simp [SimpleGraph.mem_neighborFinset, huv.symm, hu]
        rw [hc] at hmem
        exact Finset.notMem_empty u hmem
      · simp only [Function.update_of_ne hvh] at hv
        exact hφ u v huv c' hu hv
  · have hset : coloredSet (Function.update φ h (some c)) = insert h (coloredSet φ) := by
      ext v
      by_cases hvh : v = h
      · subst hvh; simp [coloredSet]
      · simp [coloredSet, hvh]
    rw [hset, Finset.card_insert_of_notMem]
    simp [coloredSet, hh]

/-- In a maximum partial `k`-coloring, every blank vertex sees all `k` colors. -/
lemma blank_sees_all_colors {k : ℕ} {φ : V → Option (Fin k)}
    (hφ : IsMaxPartial G k φ) {h : V} (hh : φ h = none) (c : Fin k) :
    (G.neighborFinset h ∩ colorClass φ c).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨hprop, hcard⟩ := proper_update_of_disjoint G hφ.1 hh hemp
  have hle := card_coloredSet_le_maxColoredSize G hprop
  rw [hcard, hφ.2] at hle
  omega

/-- Greedy coloring on a vertex subset `S` whose induced maximum degree is `< t`. -/
lemma exists_greedy_on_subset (S : Finset V) (t : ℕ)
    (hdeg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card < t) :
    ∃ f : V → Option (Fin t),
      (∀ v ∈ S, (f v).isSome) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ c, f u = some c → f v ≠ some c) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => none, by simp, by simp⟩
  | @insert v S hv ih =>
    have hdegS : ∀ u ∈ S, (G.neighborFinset u ∩ S).card < t := by
      intro u hu
      calc (G.neighborFinset u ∩ S).card
          ≤ (G.neighborFinset u ∩ insert v S).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert v S))
        _ < t := hdeg u (Finset.mem_insert_of_mem hu)
    obtain ⟨f, hf_some, hf_prop⟩ := ih hdegS
    let used : Finset (Fin t) :=
      (G.neighborFinset v ∩ S).biUnion fun u => (f u).toFinset
    have hused_card : used.card < (Finset.univ : Finset (Fin t)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc used.card
          ≤ ∑ u ∈ G.neighborFinset v ∩ S, ((f u).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ G.neighborFinset v ∩ S, 1 := by
            apply Finset.sum_le_sum
            intro u _
            cases f u <;> simp
        _ = (G.neighborFinset v ∩ S).card := by simp
        _ ≤ (G.neighborFinset v ∩ insert v S).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert v S))
        _ < t := hdeg v (Finset.mem_insert_self v S)
    have hex : ∃ c : Fin t, c ∉ used := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin t)) ⊆ used := fun c _ => hall c
      have := Finset.card_le_card hsub
      omega
    obtain ⟨c, hc⟩ := hex
    refine ⟨Function.update f v (some c), ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · simp
      · have hne : u ≠ v := fun h => hv (h ▸ huS)
        rw [Function.update_of_ne hne]
        exact hf_some u huS
    · intro u hu w hw huw c' hcu hcw
      rcases Finset.mem_insert.mp hu with rfl | huS
      · simp only [Function.update_self, Option.some.injEq] at hcu
        subst hcu
        have hne : w ≠ u := huw.ne'
        have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hne
        rw [Function.update_of_ne hne] at hcw
        apply hc
        rw [Finset.mem_biUnion]
        refine ⟨w, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr huw, hwS⟩, ?_⟩
        simp [hcw]
      · have hne_u : u ≠ v := fun h => hv (h ▸ huS)
        rw [Function.update_of_ne hne_u] at hcu
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · simp only [Function.update_self, Option.some.injEq] at hcw
          subst hcw
          apply hc
          rw [Finset.mem_biUnion]
          refine ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr huw.symm, huS⟩, ?_⟩
          simp [hcu]
        · have hne_w : w ≠ v := fun h => hv (h ▸ hwS)
          rw [Function.update_of_ne hne_w] at hcw
          exact hf_prop u huS w hwS huw c' hcu hcw

/-- Greedy coloring: any graph of maximum degree at most `D` is `(D + 1)`-colorable. -/
theorem colorable_of_deg_le {D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) :
    G.Colorable (D + 1) := by
  have hdeg : ∀ v ∈ (Finset.univ : Finset V), (G.neighborFinset v ∩ Finset.univ).card < D + 1 := by
    intro v _
    rw [Finset.inter_univ]
    exact Nat.lt_succ_of_le (hD v)
  obtain ⟨f, hf_some, hf_prop⟩ := exists_greedy_on_subset G Finset.univ (D + 1) hdeg
  refine ⟨SimpleGraph.Coloring.mk (fun v => (f v).get (hf_some v (Finset.mem_univ v))) ?_⟩
  intro u v huv heq
  have hu : f u = some ((f u).get (hf_some u (Finset.mem_univ u))) := (Option.some_get _).symm
  have hv : f v = some ((f v).get (hf_some v (Finset.mem_univ v))) := (Option.some_get _).symm
  rw [← heq] at hv
  exact hf_prop u (Finset.mem_univ u) v (Finset.mem_univ v) huv _ hu hv

omit [Fintype V] [DecidableRel G.Adj] in
/-- A graph with no 2-clique (no edges) is 1-colorable. -/
theorem colorable_one_of_cliqueFree_two (hcf : G.CliqueFree 2) : G.Colorable 1 := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, Nat.zero_lt_one⟩) ?_⟩
  intro u v huv _
  have hcl : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, Finset.card_pair huv.ne⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hab rfl).elim
  exact hcf {u, v} hcl

/-- If a proper partial `k`-coloring has `H_z < t` for all vertices `z` (with `W = ∅`),
then `G` is `(k + t)`-colorable. -/
theorem colorable_of_partial_low_blank_deg {k t : ℕ} {φ : V → Option (Fin k)}
    (hφ : IsProperPartial G φ) (hH : ∀ z : V, H G φ ∅ z < t) :
    G.Colorable (k + t) := by
  have hdeg : ∀ v ∈ blankSet φ, (G.neighborFinset v ∩ blankSet φ).card < t := by
    intro v _
    have hEq : freeSet φ ∅ = blankSet φ := by simp [freeSet]
    have := hH v
    simpa [H, hEq] using this
  obtain ⟨f, hf_some, hf_prop⟩ := exists_greedy_on_subset G (blankSet φ) t hdeg
  let col : V → Fin (k + t) := fun v =>
    match hfv : φ v with
    | some c => Fin.castAdd t c
    | none => Fin.natAdd k ((f v).get (hf_some v (mem_blankSet.mpr hfv)))
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv heq
  dsimp [col] at heq
  split at heq <;> rename_i hu
  · rename_i cu
    split at heq <;> rename_i hv
    · rename_i cv
      have hceq : cu = cv := Fin.castAdd_injective k t heq
      subst hceq
      exact hφ u v huv cu hu hv
    · have hlt : (Fin.castAdd t cu : ℕ) < k := by simp
      have hge : k ≤ (Fin.natAdd k ((f v).get (hf_some v (mem_blankSet.mpr hv))) : ℕ) := by simp
      rw [heq] at hlt
      omega
  · split at heq <;> rename_i hv
    · rename_i cv
      have hlt : (Fin.castAdd t cv : ℕ) < k := by simp
      have hge : k ≤ (Fin.natAdd k ((f u).get (hf_some u (mem_blankSet.mpr hu))) : ℕ) := by simp
      rw [← heq] at hlt
      omega
    · have hceq := Fin.natAdd_injective t k heq
      have hfu : f u = some ((f u).get (hf_some u (mem_blankSet.mpr hu))) := (Option.some_get _).symm
      have hfv : f v = some ((f v).get (hf_some v (mem_blankSet.mpr hv))) := (Option.some_get _).symm
      rw [← hceq] at hfv
      exact hf_prop u (mem_blankSet.mpr hu) v (mem_blankSet.mpr hv) huv _ hfu hfv

/-! ### Donors and Transfers -/

/-- `y` is a donor of blank vertex `h` in `φ` if `h` is blank and `y` is the unique neighbor
of `h` having its color. -/
def IsDonor {k : ℕ} (φ : V → Option (Fin k)) (h y : V) : Prop :=
  φ h = none ∧ ∃ c : Fin k, G.neighborFinset h ∩ colorClass φ c = {y}

instance instDecidableIsDonor {k : ℕ} (φ : V → Option (Fin k)) (h y : V) :
    Decidable (IsDonor G φ h y) := by
  unfold IsDonor
  infer_instance

lemma IsDonor.adj {k : ℕ} {φ : V → Option (Fin k)} {h y : V} (hd : IsDonor G φ h y) :
    G.Adj h y := by
  rcases hd.2 with ⟨c, hc⟩
  have hy : y ∈ G.neighborFinset h ∩ colorClass φ c := by rw [hc]; simp
  exact (SimpleGraph.mem_neighborFinset G h y).mp (Finset.mem_inter.mp hy).1

lemma IsDonor.ne {k : ℕ} {φ : V → Option (Fin k)} {h y : V} (hd : IsDonor G φ h y) :
    h ≠ y := hd.adj.ne

lemma IsDonor.color_eq {k : ℕ} {φ : V → Option (Fin k)} {h y : V} (hd : IsDonor G φ h y) :
    ∃ c : Fin k, φ y = some c ∧ G.neighborFinset h ∩ colorClass φ c = {y} := by
  rcases hd.2 with ⟨c, hc⟩
  have hy : y ∈ G.neighborFinset h ∩ colorClass φ c := by rw [hc]; simp
  exact ⟨c, mem_colorClass.mp (Finset.mem_inter.mp hy).2, hc⟩

lemma IsDonor.unique_color {k : ℕ} {φ : V → Option (Fin k)} {h y : V} {c : Fin k}
    (hd : IsDonor G φ h y) (hyc : φ y = some c) :
    G.neighborFinset h ∩ colorClass φ c = {y} := by
  rcases hd.color_eq with ⟨c', hc', hset⟩
  rw [hyc] at hc'
  have := Option.some.inj hc'
  subst this
  exact hset

/-- Colors occurring exactly once around `h`. -/
def donorColors {k : ℕ} (φ : V → Option (Fin k)) (h : V) : Finset (Fin k) :=
  Finset.univ.filter fun c => (G.neighborFinset h ∩ colorClass φ c).card = 1

/-- Set of donors of `h` in `φ`. -/
def donorSet {k : ℕ} (φ : V → Option (Fin k)) (h : V) : Finset V :=
  Finset.univ.filter fun y => IsDonor G φ h y

/-- Set of donors of `h` whose color is outside `J`. -/
def donorSetOutside {k : ℕ} (φ : V → Option (Fin k)) (J : Finset (Fin k)) (h : V) : Finset V :=
  (donorSet G φ h).filter fun y => ∀ c ∈ J, φ y ≠ some c

lemma card_donorSetOutside_eq {k : ℕ} {φ : V → Option (Fin k)} {J : Finset (Fin k)} {h : V}
    (hh : φ h = none) :
    (donorSetOutside G φ J h).card = (donorColors G φ h \ J).card := by
  have hy_some : ∀ y ∈ donorSetOutside G φ J h, (φ y).isSome := by
    intro y hy
    rw [donorSetOutside, Finset.mem_filter, donorSet, Finset.mem_filter] at hy
    rcases hy.1.2.color_eq with ⟨c, hc, _⟩
    simp [hc]
  refine Finset.card_bij (fun y hy => (φ y).get (hy_some y hy)) ?_ ?_ ?_
  · intro y hy
    have hy' := hy
    rw [donorSetOutside, Finset.mem_filter, donorSet, Finset.mem_filter] at hy'
    rcases hy'.1.2.color_eq with ⟨c, hc, hset⟩
    have hget : (φ y).get (hy_some y hy) = c := Option.some.inj (by rw [Option.some_get, hc])
    rw [hget, Finset.mem_sdiff, donorColors, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ c, by rw [hset]; simp⟩, ?_⟩
    intro hcJ
    exact hy'.2 c hcJ hc
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' := hy₁; have hy₂' := hy₂
    rw [donorSetOutside, Finset.mem_filter, donorSet, Finset.mem_filter] at hy₁' hy₂'
    rcases hy₁'.1.2.color_eq with ⟨c₁, hc₁, hset₁⟩
    rcases hy₂'.1.2.color_eq with ⟨c₂, hc₂, hset₂⟩
    have hget₁ : (φ y₁).get (hy_some y₁ hy₁) = c₁ := Option.some.inj (by rw [Option.some_get, hc₁])
    have hget₂ : (φ y₂).get (hy_some y₂ hy₂) = c₂ := Option.some.inj (by rw [Option.some_get, hc₂])
    rw [hget₁, hget₂] at heq
    subst heq
    rw [hset₁] at hset₂
    exact Finset.singleton_injective hset₂
  · intro c hc
    rw [Finset.mem_sdiff, donorColors, Finset.mem_filter] at hc
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc.1.2
    have hy_mem : y ∈ G.neighborFinset h ∩ colorClass φ c := by rw [hy_eq]; simp
    have hyc : φ y = some c := mem_colorClass.mp (Finset.mem_inter.mp hy_mem).2
    have hy_in : y ∈ donorSetOutside G φ J h := by
      rw [donorSetOutside, Finset.mem_filter, donorSet, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ y, hh, c, hy_eq⟩, ?_⟩
      intro c' hc' hEq
      rw [hyc] at hEq
      exact hc.2 (Option.some.inj hEq ▸ hc')
    exact ⟨y, hy_in, Option.some.inj (by rw [Option.some_get, hyc])⟩

/-- Donor count bound (2): in a maximum partial `k`-coloring, a blank vertex `h` has at least
`2k - D + r` donors (where `r` is the number of blank neighbors of `h`). -/
lemma donor_count_bound {k D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    {φ : V → Option (Fin k)} (hφ : IsMaxPartial G k φ) {h : V} (hh : φ h = none) :
    2 * k + (G.neighborFinset h ∩ blankSet φ).card ≤ D + (donorColors G φ h).card := by
  let S_col : Finset (Fin k) := Finset.univ
  have hpart :
      ∑ c ∈ S_col, (G.neighborFinset h ∩ colorClass φ c).card +
        (G.neighborFinset h ∩ blankSet φ).card = (G.neighborFinset h).card := by
    have hdisj_colors : (S_col : Set (Fin k)).PairwiseDisjoint
        (fun c => G.neighborFinset h ∩ colorClass φ c) := by
      intro c₁ _ c₂ _ hne
      exact (colorClass_disjoint φ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hdisj_blank :
        Disjoint (S_col.biUnion fun c => G.neighborFinset h ∩ colorClass φ c)
          (G.neighborFinset h ∩ blankSet φ) := by
      rw [Finset.disjoint_biUnion_left]
      intro c _
      exact (colorClass_disjoint_blankSet φ c).mono
        Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisj_colors, ← Finset.card_union_of_disjoint hdisj_blank]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, mem_colorClass,
      mem_blankSet, S_col, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨c, hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      cases hfv : φ v with
      | none => exact Or.inr ⟨hv, rfl⟩
      | some c => exact Or.inl ⟨c, hv, rfl⟩
  have hsum_lb : 2 * k - (donorColors G φ h).card ≤
      ∑ c ∈ S_col, (G.neighborFinset h ∩ colorClass φ c).card := by
    have hsplit : ∑ c ∈ S_col, (G.neighborFinset h ∩ colorClass φ c).card =
        ∑ c ∈ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card +
        ∑ c ∈ S_col \ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext c
      simp [S_col]
    have h1 : ∑ c ∈ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card =
        (donorColors G φ h).card := by
      calc ∑ c ∈ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card
          = ∑ _c ∈ donorColors G φ h, 1 := by
              apply Finset.sum_congr rfl
              intro c hc
              exact (Finset.mem_filter.mp hc).2
        _ = (donorColors G φ h).card := by simp
    have h2 : 2 * (S_col \ donorColors G φ h).card ≤
        ∑ c ∈ S_col \ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card := by
      calc 2 * (S_col \ donorColors G φ h).card
          = ∑ _c ∈ S_col \ donorColors G φ h, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S_col \ donorColors G φ h, (G.neighborFinset h ∩ colorClass φ c).card := by
            apply Finset.sum_le_sum
            intro c hc
            have hne1 : (G.neighborFinset h ∩ colorClass φ c).card ≠ 1 := by
              intro h1c
              have hc' : c ∈ donorColors G φ h :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1c⟩
              exact (Finset.mem_sdiff.mp hc).2 hc'
            have hpos : 0 < (G.neighborFinset h ∩ colorClass φ c).card :=
              Finset.card_pos.mpr (blank_sees_all_colors G hφ hh c)
            omega
    have hcard_sdiff : (S_col \ donorColors G φ h).card = k - (donorColors G φ h).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      · simp [S_col]
    have hq_le : (donorColors G φ h).card ≤ k := by
      calc (donorColors G φ h).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k := by simp
    omega
  have hdeg := hD h
  have hq_le : (donorColors G φ h).card ≤ k := by
    calc (donorColors G φ h).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  omega

lemma donor_outside_count_bound {k D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    {φ : V → Option (Fin k)} (hφ : IsMaxPartial G k φ) {J : Finset (Fin k)} {h : V}
    (hh : φ h = none) :
    ((2 * k : ℝ) - D + (G.neighborFinset h ∩ blankSet φ).card - J.card) ≤
      ((donorSetOutside G φ J h).card : ℝ) := by
  have h1 := donor_count_bound G hD hφ hh
  rw [card_donorSetOutside_eq G hh]
  have h2 : (donorColors G φ h).card ≤ (donorColors G φ h \ J).card + J.card := by
    calc (donorColors G φ h).card
        ≤ ((donorColors G φ h \ J) ∪ J).card :=
          Finset.card_le_card (fun c hc => by
            by_cases hcJ : c ∈ J
            · exact Finset.mem_union_right _ hcJ
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hcJ⟩))
      _ ≤ (donorColors G φ h \ J).card + J.card := Finset.card_union_le _ _
  have h1' : (2 * k : ℝ) + (G.neighborFinset h ∩ blankSet φ).card ≤
      D + (donorColors G φ h).card := by exact_mod_cast h1
  have h2' : ((donorColors G φ h).card : ℝ) ≤ (donorColors G φ h \ J).card + J.card := by
    exact_mod_cast h2
  linarith

lemma card_donorSet_le_k {k : ℕ} {φ : V → Option (Fin k)} {h : V} (hh : φ h = none) :
    (donorSet G φ h).card ≤ k := by
  have hEq : donorSetOutside G φ ∅ h = donorSet G φ h := by
    ext y; simp [donorSetOutside]
  rw [← hEq, card_donorSetOutside_eq G hh]
  calc (donorColors G φ h \ ∅).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

/-- Transfer the color of donor `y` to blank vertex `h`, leaving `y` blank. -/
def transfer {k : ℕ} (φ : V → Option (Fin k)) (h y : V) : V → Option (Fin k) :=
  Function.update (Function.update φ y none) h (φ y)

omit [Fintype V] in
lemma transfer_apply_h {k : ℕ} (φ : V → Option (Fin k)) (h y : V) :
    transfer φ h y h = φ y := by
  simp [transfer]

omit [Fintype V] in
lemma transfer_apply_y {k : ℕ} (φ : V → Option (Fin k)) {h y : V} (hne : h ≠ y) :
    transfer φ h y y = none := by
  simp [transfer, Function.update_of_ne hne.symm]

omit [Fintype V] in
lemma transfer_apply_other {k : ℕ} (φ : V → Option (Fin k)) {h y v : V}
    (hvh : v ≠ h) (hvy : v ≠ y) :
    transfer φ h y v = φ v := by
  simp [transfer, Function.update_of_ne hvh, Function.update_of_ne hvy]

lemma transfer_proper {k : ℕ} {φ : V → Option (Fin k)} (hφ : IsProperPartial G φ)
    {h y : V} (hd : IsDonor G φ h y) :
    IsProperPartial G (transfer φ h y) := by
  rcases hd.color_eq with ⟨c, hyc, hset⟩
  have hne : h ≠ y := hd.ne
  intro u v huv c' hu hv
  by_cases huy : u = y
  · subst huy; rw [transfer_apply_y φ hne] at hu; cases hu
  by_cases hvy : v = y
  · subst hvy; rw [transfer_apply_y φ hne] at hv; cases hv
  by_cases huh : u = h
  · subst huh
    rw [transfer_apply_h, hyc] at hu
    have hcc : c = c' := Option.some.inj hu
    subst hcc
    have hvh : v ≠ u := huv.ne'
    rw [transfer_apply_other φ hvh hvy] at hv
    have hvmem : v ∈ G.neighborFinset u ∩ colorClass φ c := by
      simp [SimpleGraph.mem_neighborFinset, huv, hv]
    rw [hset] at hvmem
    exact hvy (Finset.mem_singleton.mp hvmem)
  · rw [transfer_apply_other φ huh huy] at hu
    by_cases hvh : v = h
    · subst hvh
      rw [transfer_apply_h, hyc] at hv
      have hcc : c = c' := Option.some.inj hv
      subst hcc
      have humem : u ∈ G.neighborFinset v ∩ colorClass φ c := by
        simp [SimpleGraph.mem_neighborFinset, huv.symm, hu]
      rw [hset] at humem
      exact huy (Finset.mem_singleton.mp humem)
    · rw [transfer_apply_other φ hvh hvy] at hv
      exact hφ u v huv c' hu hv

lemma coloredSet_transfer {k : ℕ} {φ : V → Option (Fin k)} {h y : V}
    (hd : IsDonor G φ h y) :
    coloredSet (transfer φ h y) = insert h ((coloredSet φ).erase y) := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  have hne : h ≠ y := hd.ne
  ext v
  by_cases hvh : v = h
  · subst hvh; simp [coloredSet, transfer_apply_h, hyc]
  · by_cases hvy : v = y
    · subst hvy; simp [coloredSet, transfer_apply_y φ hne, hne.symm]
    · simp [coloredSet, transfer_apply_other φ hvh hvy, hvh, hvy]

lemma card_coloredSet_transfer {k : ℕ} {φ : V → Option (Fin k)} {h y : V}
    (hd : IsDonor G φ h y) :
    (coloredSet (transfer φ h y)).card = (coloredSet φ).card := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  rw [coloredSet_transfer G hd]
  have hy_mem : y ∈ coloredSet φ := by simp [coloredSet, hyc]
  have hh_not : h ∉ (coloredSet φ).erase y := by
    intro hm
    have hh' := (Finset.mem_erase.mp hm).2
    simp [coloredSet, hd.1] at hh'
  rw [Finset.card_insert_of_notMem hh_not, Finset.card_erase_of_mem hy_mem]
  have hpos : 1 ≤ (coloredSet φ).card := Finset.one_le_card.mpr ⟨y, hy_mem⟩
  omega

lemma transfer_isMaxPartial {k : ℕ} {φ : V → Option (Fin k)} (hφ : IsMaxPartial G k φ)
    {h y : V} (hd : IsDonor G φ h y) :
    IsMaxPartial G k (transfer φ h y) :=
  ⟨transfer_proper G hφ.1 hd, by rw [card_coloredSet_transfer G hd, hφ.2]⟩

lemma blankSet_transfer {k : ℕ} {φ : V → Option (Fin k)} {h y : V} (hd : IsDonor G φ h y) :
    blankSet (transfer φ h y) = insert y ((blankSet φ).erase h) := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  have hne : h ≠ y := hd.ne
  ext v
  by_cases hvy : v = y
  · subst hvy; simp [blankSet, transfer_apply_y φ hne]
  · by_cases hvh : v = h
    · subst hvh; simp [blankSet, transfer_apply_h, hyc, hne]
    · simp [blankSet, transfer_apply_other φ hvh hvy, hvh, hvy]

lemma subset_blankSet_transfer {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {h y : V}
    (hW : W ⊆ blankSet φ) (hhW : h ∉ W) (hd : IsDonor G φ h y) :
    W ⊆ blankSet (transfer φ h y) := by
  rw [blankSet_transfer G hd]
  intro v hv
  have hvh : v ≠ h := fun heq => hhW (heq ▸ hv)
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvh, hW hv⟩)

lemma freeSet_transfer {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {h y : V}
    (hW : W ⊆ blankSet φ) (_hhW : h ∉ W) (hd : IsDonor G φ h y) :
    freeSet (transfer φ h y) W = insert y ((freeSet φ W).erase h) := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  have hyW : y ∉ W := by
    intro hm
    have := mem_blankSet.mp (hW hm)
    rw [hyc] at this; cases this
  ext v
  simp only [freeSet, blankSet_transfer G hd, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨rfl | ⟨hvh, hv⟩, hvW⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hvh, hv, hvW⟩
  · rintro (rfl | ⟨hvh, hv, hvW⟩)
    · exact ⟨Or.inl rfl, hyW⟩
    · exact ⟨Or.inr ⟨hvh, hv⟩, hvW⟩

lemma freeSet_transfer_erase {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {h y : V}
    (hW : W ⊆ blankSet φ) (hhW : h ∉ W) (hd : IsDonor G φ h y) :
    (freeSet (transfer φ h y) W).erase y = (freeSet φ W).erase h := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  rw [freeSet_transfer G hW hhW hd]
  rw [Finset.erase_insert]
  intro hm
  have hyb := (mem_freeSet.mp (Finset.mem_erase.mp hm).2).1
  rw [hyc] at hyb; cases hyb

lemma colorClass_transfer_ne {k : ℕ} {φ : V → Option (Fin k)} {h y : V}
    (hd : IsDonor G φ h y) {c' : Fin k} (hc' : φ y ≠ some c') :
    colorClass (transfer φ h y) c' = colorClass φ c' := by
  have hne : h ≠ y := hd.ne
  ext v
  by_cases hvh : v = h
  · subst hvh; simp [colorClass, transfer_apply_h, hc', hd.1]
  · by_cases hvy : v = y
    · subst hvy; simp [colorClass, transfer_apply_y φ hne, hc']
    · simp [colorClass, transfer_apply_other φ hvh hvy]

lemma colorClass_transfer_eq {k : ℕ} {φ : V → Option (Fin k)} {h y : V}
    (hd : IsDonor G φ h y) {c : Fin k} (hyc : φ y = some c) :
    colorClass (transfer φ h y) c = insert h ((colorClass φ c).erase y) := by
  have hne : h ≠ y := hd.ne
  ext v
  by_cases hvh : v = h
  · subst hvh; simp [colorClass, transfer_apply_h, hyc]
  · by_cases hvy : v = y
    · subst hvy; simp [colorClass, transfer_apply_y φ hne, hne.symm]
    · simp [colorClass, transfer_apply_other φ hvh hvy, hvh, hvy]

/-- Reverse transfer property: `h` is a donor of `y` in `transfer φ h y`. -/
lemma isDonor_transfer_rev {k : ℕ} {φ : V → Option (Fin k)} (hφ : IsProperPartial G φ)
    {h y : V} (hd : IsDonor G φ h y) :
    IsDonor G (transfer φ h y) y h := by
  rcases hd.color_eq with ⟨c, hyc, _⟩
  have hne : h ≠ y := hd.ne
  refine ⟨transfer_apply_y φ hne, c, ?_⟩
  ext u
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_colorClass,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hyu, huc⟩
    by_contra huh
    have huy : u ≠ y := hyu.ne'
    rw [transfer_apply_other φ huh huy] at huc
    exact hφ y u hyu c hyc huc
  · rintro rfl
    exact ⟨hd.adj.symm, by rw [transfer_apply_h, hyc]⟩

/-- Transferring back recovers the original coloring `φ`. -/
lemma transfer_involutive {k : ℕ} {φ : V → Option (Fin k)} {h y : V} (hd : IsDonor G φ h y) :
    transfer (transfer φ h y) y h = φ := by
  have hne : h ≠ y := hd.ne
  funext v
  by_cases hvy : v = y
  · subst hvy
    rw [transfer_apply_h, transfer_apply_h]
  · by_cases hvh : v = h
    · subst hvh
      rw [transfer_apply_y _ hne.symm, hd.1]
    · rw [transfer_apply_other _ hvy hvh, transfer_apply_other _ hvh hvy]

/-! ### Distance-2 and Distance-3 Balls -/

/-- Vertices within distance 2 of `h`. -/
def ball2 (h : V) : Finset V :=
  insert h (G.neighborFinset h ∪ (G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h)

lemma mem_ball2_of_adj_adj {h y b : V} (h1 : G.Adj h y) (h2 : G.Adj y b) :
    b ∈ ball2 G h := by
  by_cases hbh : b = h
  · subst hbh; exact Finset.mem_insert_self b _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    exact ⟨y, (SimpleGraph.mem_neighborFinset G h y).mpr h1,
      Finset.mem_erase.mpr ⟨hbh, (SimpleGraph.mem_neighborFinset G y b).mpr h2⟩⟩

lemma card_ball2_le {D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) (h : V) :
    (ball2 G h).card ≤ 1 + D ^ 2 := by
  by_cases hD0 : D = 0
  · subst hD0
    have hnh : G.neighborFinset h = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hD h))
    simp [ball2, hnh]
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have h1 : (ball2 G h).card ≤ 1 + (G.neighborFinset h).card +
        ((G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card := by
      calc (ball2 G h).card
          ≤ (G.neighborFinset h ∪
              (G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card + 1 :=
            Finset.card_insert_le _ _
        _ = 1 + (G.neighborFinset h ∪
              (G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card := by omega
        _ ≤ 1 + ((G.neighborFinset h).card +
              ((G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card) := by
            gcongr; exact Finset.card_union_le _ _
        _ = 1 + (G.neighborFinset h).card + _ := by omega
    have h2 : ((G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card ≤
        (G.neighborFinset h).card * (D - 1) := by
      calc ((G.neighborFinset h).biUnion fun y => (G.neighborFinset y).erase h).card
          ≤ ∑ y ∈ G.neighborFinset h, ((G.neighborFinset y).erase h).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ G.neighborFinset h, (D - 1) := by
            apply Finset.sum_le_sum
            intro y hy
            have hhmem : h ∈ G.neighborFinset y :=
              (SimpleGraph.mem_neighborFinset G y h).mpr
                ((SimpleGraph.mem_neighborFinset G h y).mp hy).symm
            rw [Finset.card_erase_of_mem hhmem]
            exact Nat.sub_le_sub_right (hD y) 1
        _ = (G.neighborFinset h).card * (D - 1) := by simp
    have hdeg := hD h
    have hmul : (G.neighborFinset h).card + (G.neighborFinset h).card * (D - 1) =
        (G.neighborFinset h).card * D := by
      calc (G.neighborFinset h).card + (G.neighborFinset h).card * (D - 1)
          = (G.neighborFinset h).card * (1 + (D - 1)) := by ring
        _ = (G.neighborFinset h).card * D := by rw [Nat.add_sub_cancel' hD1]
    calc (ball2 G h).card
        ≤ 1 + (G.neighborFinset h).card + (G.neighborFinset h).card * (D - 1) := by omega
      _ = 1 + ((G.neighborFinset h).card + (G.neighborFinset h).card * (D - 1)) := by omega
      _ = 1 + (G.neighborFinset h).card * D := by rw [hmul]
      _ ≤ 1 + D * D := by gcongr
      _ = 1 + D ^ 2 := by ring

/-- Vertices within distance 3 of `z`. -/
def ball3 (z : V) : Finset V :=
  let s1 := G.neighborFinset z
  let s2 := s1.biUnion fun u => G.neighborFinset u
  let s3 := s2.biUnion fun u => G.neighborFinset u
  insert z (s1 ∪ s2 ∪ s3)

lemma not_adj_of_not_mem_ball3_step1 {z h b : V} (hb : b ∉ ball3 G z) (hzh : G.Adj z h) :
    ¬ G.Adj b h := by
  intro hbh
  apply hb
  unfold ball3
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rw [Finset.mem_biUnion]
  exact ⟨h, (SimpleGraph.mem_neighborFinset G z h).mpr hzh,
    (SimpleGraph.mem_neighborFinset G h b).mpr hbh.symm⟩

lemma not_adj_of_not_mem_ball3_step2 {z h y b : V} (hb : b ∉ ball3 G z)
    (hzh : G.Adj z h) (hhy : G.Adj h y) : ¬ G.Adj b y := by
  intro hby
  apply hb
  unfold ball3
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  rw [Finset.mem_biUnion]
  refine ⟨y, ?_, (SimpleGraph.mem_neighborFinset G y b).mpr hby.symm⟩
  rw [Finset.mem_biUnion]
  exact ⟨h, (SimpleGraph.mem_neighborFinset G z h).mpr hzh,
    (SimpleGraph.mem_neighborFinset G h y).mpr hhy⟩

lemma card_ball3_le {D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) (z : V) :
    (ball3 G z).card ≤ 1 + D + D ^ 2 + D ^ 3 := by
  unfold ball3
  set s1 := G.neighborFinset z
  set s2 := s1.biUnion fun u => G.neighborFinset u
  set s3 := s2.biUnion fun u => G.neighborFinset u
  have hs1 : s1.card ≤ D := hD z
  have hs2 : s2.card ≤ D ^ 2 := by
    calc s2.card ≤ ∑ u ∈ s1, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ s1, D := Finset.sum_le_sum fun u _ => hD u
      _ = s1.card * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right D hs1
      _ = D ^ 2 := by ring
  have hs3 : s3.card ≤ D ^ 3 := by
    calc s3.card ≤ ∑ u ∈ s2, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ s2, D := Finset.sum_le_sum fun u _ => hD u
      _ = s2.card * D := by simp
      _ ≤ D ^ 2 * D := Nat.mul_le_mul_right D hs2
      _ = D ^ 3 := by ring
  calc (insert z (s1 ∪ s2 ∪ s3)).card
      ≤ (s1 ∪ s2 ∪ s3).card + 1 := Finset.card_insert_le _ _
    _ = 1 + (s1 ∪ s2 ∪ s3).card := by omega
    _ ≤ 1 + ((s1 ∪ s2).card + s3.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ 1 + (s1.card + s2.card + s3.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ 1 + D + D ^ 2 + D ^ 3 := by omega

/-- How `H_b` changes under a transfer from `y` to `h`: it can increase by at most 1,
and only if `G.Adj b y`. -/
lemma H_transfer_le {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {h y b : V}
    (hW : W ⊆ blankSet φ) (hhW : h ∉ W) (hd : IsDonor G φ h y) :
    H G (transfer φ h y) W b ≤ H G φ W b + (if G.Adj b y then 1 else 0) := by
  unfold H
  rw [freeSet_transfer G hW hhW hd]
  by_cases hby : G.Adj b y
  · simp only [hby, ↓reduceIte]
    have hsub : G.neighborFinset b ∩ insert y ((freeSet φ W).erase h) ⊆
        insert y (G.neighborFinset b ∩ freeSet φ W) := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hv ⊢
      rcases hv.2 with rfl | ⟨_, hvF⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv.1, hvF⟩
    calc (G.neighborFinset b ∩ insert y ((freeSet φ W).erase h)).card
        ≤ (insert y (G.neighborFinset b ∩ freeSet φ W)).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset b ∩ freeSet φ W).card + 1 := Finset.card_insert_le _ _
  · simp only [hby, ↓reduceIte, add_zero]
    have hsub : G.neighborFinset b ∩ insert y ((freeSet φ W).erase h) ⊆
        G.neighborFinset b ∩ freeSet φ W := by
      intro v hv
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_erase] at hv ⊢
      rcases hv.2 with rfl | ⟨_, hvF⟩
      · exact (hby hv.1).elim
      · exact ⟨hv.1, hvF⟩
    exact Finset.card_le_card hsub

/-- If `φ ∈ C(W, I)` and transferring from `y` to `h ∈ F` exits `C(W, I)`,
then some `b ∈ I ∩ ball2 h` has `H_b(φ, W) ≥ t - 1`. -/
lemma transfer_exit_cond {k t : ℕ} {W I : Finset V} {φ : V → Option (Fin k)}
    (hφ : φ ∈ condColorings G k t W I) {h y : V} (hhF : h ∈ freeSet φ W)
    (hd : IsDonor G φ h y) (hexit : transfer φ h y ∉ condColorings G k t W I) :
    ∃ b ∈ I, b ∈ ball2 G h ∧ t - 1 ≤ H G φ W b := by
  rw [mem_condColorings] at hφ hexit
  have hmax' := transfer_isMaxPartial G hφ.1 hd
  have hW' := subset_blankSet_transfer G hφ.2.1 (mem_freeSet.mp hhF).2 hd
  have hfail : ¬ ∀ b ∈ I, H G (transfer φ h y) W b < t := fun hall => hexit ⟨hmax', hW', hall⟩
  push Not at hfail
  obtain ⟨b, hbI, hbt⟩ := hfail
  have hle := H_transfer_le G hφ.2.1 (mem_freeSet.mp hhF).2 hd (b := b)
  have hlt := hφ.2.2 b hbI
  have hby : G.Adj b y := by
    by_contra hnot
    simp [hnot] at hle
    omega
  refine ⟨b, hbI, mem_ball2_of_adj_adj G hd.adj hby.symm, ?_⟩
  simp [hby] at hle
  omega

end GraphBasics

end ReedLogFree
